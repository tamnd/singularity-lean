"""X3 experiment (G5.2-3), research note 30.

Sparse polynomials over GF(p) in n variables, stored as a dict from exponent tuples to coefficients. A derivation is a list of n polynomials (the coefficients of d/dz_1, ..., d/dz_n). The file also has the rank of a matrix modulo p and jordan_type, which gives the Jordan type of a nilpotent matrix from the ranks of its powers.
"""
from fractions import Fraction

class P:
    __slots__ = ("p", "n", "t")
    def __init__(self, p, n, terms=None):
        self.p, self.n = p, n
        self.t = {}
        if terms:
            for e, c in terms.items():
                c %= p
                if c:
                    self.t[e] = c
    @staticmethod
    def var(p, n, i):
        e = [0]*n; e[i] = 1
        return P(p, n, {tuple(e): 1})
    @staticmethod
    def const(p, n, c):
        return P(p, n, {(0,)*n: c})
    def copy(self):
        q = P(self.p, self.n); q.t = dict(self.t); return q
    def iszero(self):
        return not self.t
    def __add__(self, o):
        if not isinstance(o, P): o = P.const(self.p, self.n, o)
        r = dict(self.t)
        for e, c in o.t.items():
            v = (r.get(e, 0) + c) % self.p
            if v: r[e] = v
            else: r.pop(e, None)
        q = P(self.p, self.n); q.t = r; return q
    __radd__ = __add__
    def __neg__(self):
        return P(self.p, self.n, {e: -c for e, c in self.t.items()})
    def __sub__(self, o):
        if not isinstance(o, P): o = P.const(self.p, self.n, o)
        return self + (-o)
    def __rsub__(self, o):
        return (-self) + o
    def __mul__(self, o):
        p = self.p
        if not isinstance(o, P):
            o %= p
            if o == 0: return P(p, self.n)
            q = P(p, self.n); q.t = {e: (c*o) % p for e, c in self.t.items()}; return q
        r = {}
        for e1, c1 in self.t.items():
            for e2, c2 in o.t.items():
                e = tuple(a+b for a, b in zip(e1, e2))
                r[e] = (r.get(e, 0) + c1*c2) % p
        q = P(p, self.n); q.t = {e: c for e, c in r.items() if c}; return q
    __rmul__ = __mul__
    def __pow__(self, k):
        r = P.const(self.p, self.n, 1); b = self
        while k:
            if k & 1: r = r*b
            b = b*b; k >>= 1
        return r
    def deriv(self, i):
        r = {}
        for e, c in self.t.items():
            if e[i]:
                v = (c*e[i]) % self.p
                if v:
                    f = list(e); f[i] -= 1
                    r[tuple(f)] = v
        q = P(self.p, self.n); q.t = r; return q
    def ord(self):
        return min(sum(e) for e in self.t) if self.t else float('inf')
    def deg(self):
        return max(sum(e) for e in self.t) if self.t else -1
    def trunc(self, N):
        q = P(self.p, self.n); q.t = {e: c for e, c in self.t.items() if sum(e) < N}; return q
    def xval(self, i):
        """largest a with u_i^a dividing self"""
        return min(e[i] for e in self.t) if self.t else float('inf')
    def divvar(self, i, a):
        r = {}
        for e, c in self.t.items():
            assert e[i] >= a, "not divisible"
            f = list(e); f[i] -= a; r[tuple(f)] = c
        q = P(self.p, self.n); q.t = r; return q
    def subs(self, imgs):
        """compose: replace variable i by polynomial imgs[i] (all in same ring)"""
        p = self.p; m = imgs[0].n
        res = P(p, m)
        # cache powers
        cache = [dict() for _ in range(self.n)]
        def pw(i, k):
            if k not in cache[i]:
                cache[i][k] = imgs[i]**k
            return cache[i][k]
        for e, c in self.t.items():
            term = P.const(p, m, c)
            for i, k in enumerate(e):
                if k: term = term*pw(i, k)
            res = res + term
        return res
    def value_at0(self):
        return self.t.get((0,)*self.n, 0)
    def linear_coeffs(self):
        out = [0]*self.n
        for i in range(self.n):
            e = [0]*self.n; e[i] = 1
            out[i] = self.t.get(tuple(e), 0)
        return out
    def homog(self, d):
        q = P(self.p, self.n); q.t = {e: c for e, c in self.t.items() if sum(e) == d}; return q
    def __repr__(self):
        if not self.t: return "0"
        names = "xyzwabcdefgh"
        parts = []
        for e in sorted(self.t, key=lambda e: (sum(e), e)):
            c = self.t[e]
            if c > self.p//2: c -= self.p
            mon = "*".join((f"u{i}" if k == 1 else f"u{i}^{k}") for i, k in enumerate(e) if k)
            parts.append(f"{c}" if not mon else (mon if c == 1 else (f"-{mon}" if c == -1 else f"{c}*{mon}")))
        return " + ".join(parts)

def apply(D, f):
    """D = list of coefficient polys b_i, f a poly: D(f) = sum b_i df/du_i"""
    r = P(f.p, f.n)
    for i, b in enumerate(D):
        if not b.iszero():
            r = r + b*f.deriv(i)
    return r

def apply_trunc(D, f, N):
    r = P(f.p, f.n)
    for i, b in enumerate(D):
        if not b.iszero():
            r = r + (b.trunc(N)*f.deriv(i).trunc(N)).trunc(N)
    return r

def rank_mod_p(M, p):
    M = [list(r) for r in M]; n = len(M); m = len(M[0]) if M else 0
    rk = 0; col = 0
    for col in range(m):
        piv = None
        for r in range(rk, n):
            if M[r][col] % p: piv = r; break
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][col], p-2, p)
        M[rk] = [(v*inv) % p for v in M[rk]]
        for r in range(n):
            if r != rk and M[r][col] % p:
                f = M[r][col]
                M[r] = [(a - f*b) % p for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk

def matmul(A, B, p):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) % p for j in range(len(B[0]))] for i in range(len(A))]

def jordan_type(L, p):
    """partition of nilpotent L (list of rows); returns None if not nilpotent"""
    n = len(L)
    ranks = [n]
    Pw = [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(1, n+1):
        Pw = matmul(Pw, L, p)
        ranks.append(rank_mod_p(Pw, p))
    if ranks[-1] != 0:
        return None
    # number of blocks of size >= k is r_{k-1} - r_k
    ge = [ranks[k-1] - ranks[k] for k in range(1, n+1)]
    parts = []
    for k in range(n, 0, -1):
        cnt = ge[k-1] - (ge[k] if k < n else 0)
        parts += [k]*cnt
    return tuple(parts)
