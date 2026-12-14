"""X3 experiment (G5.2-3), research note 30.

The class State: a derivation D (four polynomials over GF(p)) together with an arc that defines the valuation nu. The method blowup does one blowup along nu with a coordinate centre (the closed point by default): it finds the chart and the residues from the arc, applies the chart formula (2.1.1) of note 30, and divides by the largest power of the exceptional coordinate. That power is reported as division_exponent. The other methods give the order e of the saturated field, its linear part, and the values of the coordinates and of the coefficients.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poly import P, apply, apply_trunc, jordan_type, rank_mod_p
from hahn import S, gsign, glt, gle, gsub, gstr, gfloat, ZERO, evalpoly
from fractions import Fraction as Fr

def exact_div(a, b):
    """exact multivariate division a/b over GF(p) (lex order); returns None if not exact"""
    p = a.p; n = a.n
    if b.iszero(): return None
    lt_b = max(b.t)  # lex leading
    cb = b.t[lt_b]; icb = pow(cb, p-2, p)
    q = P(p, n); r = a.copy()
    steps = 0
    while not r.iszero():
        lt_r = max(r.t)
        if any(x < y for x, y in zip(lt_r, lt_b)):
            return None
        e = tuple(x-y for x, y in zip(lt_r, lt_b))
        m = P(p, n, {e: r.t[lt_r]*icb})
        q = q + m
        r = r - m*b
        steps += 1
        if steps > 200000: return None
    return q

class State:
    def __init__(self, p, D, ser, names=None):
        self.p = p; self.D = D; self.ser = ser; self.n = len(D)
        self.names = names or [f"z{i+1}" for i in range(self.n)]
        self.log = []

    def e(self):
        return min(b.ord() for b in self.D)

    def linear(self):
        return [b.linear_coeffs() for b in self.D]

    def nuvals(self):
        return [s.val() for s in self.ser]

    def c_poly(self):
        """c with D^p = c D, exact polynomial, or None"""
        best = None
        for k in range(self.n):
            if self.D[k].iszero(): continue
            f = P.var(self.p, self.n, k)
            for _ in range(self.p): f = apply(self.D, f)
            if f.iszero(): return P(self.p, self.n)
            q = exact_div(f, self.D[k])
            if q is not None: return q
        return None

    def c_ord(self, N=12):
        """ord of c via orders (ord is a valuation); truncated at degree N"""
        for k in sorted(range(self.n), key=lambda k: self.D[k].ord()):
            if self.D[k].iszero(): continue
            ok = self.D[k].ord()
            f = P.var(self.p, self.n, k)
            for _ in range(self.p): f = apply_trunc(self.D, f, N + ok)
            if f.iszero(): return (">=", N)
            return f.ord() - ok
        return None

    def nu_b(self):
        return [evalpoly(b, self.ser).val() if not b.iszero() else None for b in self.D]

    def invariants(self, N=10, want_c=True):
        e = self.e()
        out = {"e": e}
        if e == 0:
            out["type"] = "smooth"; return out
        L = self.linear()
        out["L"] = L
        if e == 1:
            jt = jordan_type(L, self.p)
            out["jordan"] = jt
        if want_c:
            out["c_ord"] = self.c_ord(N)
        return out

    def blowup(self, S_idx=None, choose=None):
        """blow up V(u_i : i in S_idx) (default: all = point), chart chosen by nu.
        returns description"""
        p, n = self.p, self.n
        if S_idx is None: S_idx = list(range(n))
        vals = {i: self.ser[i].val() for i in S_idx}
        i0 = None
        for i in S_idx:
            if vals[i] is None: raise ValueError("series zero to precision")
            if i0 is None or glt(vals[i], vals[i0]): i0 = i
        if choose is not None: i0 = choose
        a = {}
        newser = list(self.ser)
        for j in S_idx:
            if j == i0: continue
            r = self.ser[j] / self.ser[i0]
            v = r.val()
            if v is None: raise ValueError("ratio zero to precision")
            assert gsign(v) >= 0, "centre not in chart"
            a[j] = r.coeff(ZERO) if gsign(v) == 0 else 0
            newser[j] = r - S(p, {ZERO: a[j]}, r.prec)
        # substitution: old u_j = x (y_j + a_j) for j in S\{i0}, u_i0 = x, others fixed
        X = P.var(p, n, i0)
        imgs = []
        for j in range(n):
            if j == i0: imgs.append(X)
            elif j in S_idx: imgs.append(X*(P.var(p, n, j) + a[j]))
            else: imgs.append(P.var(p, n, j))
        Bs = [b.subs(imgs) for b in self.D]
        # x * D in new coordinates
        newD = []
        for j in range(n):
            if j == i0: newD.append(X*Bs[i0])
            elif j in S_idx: newD.append(Bs[j] - (P.var(p, n, j) + a[j])*Bs[i0])
            else: newD.append(X*Bs[j])
        sh = min(b.xval(i0) for b in newD if not b.iszero())
        newD = [b.divvar(i0, sh) for b in newD]
        self.D = newD; self.ser = newser
        desc = {"centre": [self.names[i] for i in S_idx], "chart": self.names[i0],
                "a": {self.names[j]: a[j] for j in a}, "division_exponent": sh - 1}
        return desc
