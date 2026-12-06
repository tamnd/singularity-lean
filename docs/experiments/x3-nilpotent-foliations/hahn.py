"""X3 experiment (G5.2-3), research note 30.

Truncated generalized power series sum c_g t^g with exponents g in Q + Q sqrt 2 (stored as pairs of fractions) and coefficients in GF(p). The sign test on exponents is exact. Each series records its precision, so a value that the known terms do not decide is reported as unknown. An arc of four such series gives the valuation nu(f) = ord_t f(arc).
"""
from fractions import Fraction as Fr

def gsign(g):
    a, b = g
    # sign of a + b*sqrt2
    if a >= 0 and b >= 0: return 0 if (a == 0 and b == 0) else 1
    if a <= 0 and b <= 0: return -1
    # opposite signs: compare a^2 and 2 b^2
    if a > 0:  # b < 0
        return 1 if a*a > 2*b*b else -1
    else:      # a < 0 < b
        return 1 if 2*b*b > a*a else -1

def gadd(g, h): return (g[0]+h[0], g[1]+h[1])
def gneg(g): return (-g[0], -g[1])
def gsub(g, h): return (g[0]-h[0], g[1]-h[1])
def glt(g, h): return gsign(gsub(g, h)) < 0
def gle(g, h): return gsign(gsub(g, h)) <= 0
def gfloat(g): return float(g[0]) + float(g[1])*2**0.5
def gstr(g):
    a, b = g
    if b == 0: return str(a)
    if a == 0: return f"{b}r2"
    return f"{a}+{b}r2"

ZERO = (Fr(0), Fr(0))

class S:
    __slots__ = ("p", "c", "prec")
    def __init__(self, p, terms, prec):
        self.p = p; self.prec = prec
        self.c = {g: v % p for g, v in terms.items() if v % p and glt(g, prec)}
    def val(self):
        if not self.c: return None
        m = None
        for g in self.c:
            if m is None or glt(g, m): m = g
        return m
    def lead(self):
        g = self.val(); return g, self.c[g]
    def __add__(self, o):
        prec = self.prec if glt(self.prec, o.prec) else o.prec
        r = dict(self.c)
        for g, v in o.c.items(): r[g] = (r.get(g, 0) + v) % self.p
        return S(self.p, r, prec)
    def __neg__(self): return S(self.p, {g: -v for g, v in self.c.items()}, self.prec)
    def __sub__(self, o): return self + (-o)
    def scale(self, a): return S(self.p, {g: v*a for g, v in self.c.items()}, self.prec)
    def __mul__(self, o):
        p = self.p
        va = self.val(); vb = o.val()
        if va is None or vb is None:
            # zero up to precision
            pa = gadd(self.prec, vb) if vb is not None else self.prec
            return S(p, {}, pa)
        prec1 = gadd(self.prec, vb); prec2 = gadd(o.prec, va)
        prec = prec1 if glt(prec1, prec2) else prec2
        r = {}
        for g1, v1 in self.c.items():
            for g2, v2 in o.c.items():
                g = gadd(g1, g2)
                if glt(g, prec):
                    r[g] = (r.get(g, 0) + v1*v2) % p
        return S(p, r, prec)
    def inv(self):
        p = self.p
        g0, c0 = self.lead()
        ci = pow(c0, p-2, p)
        # self = c0 t^g0 (1 + r), r has positive support
        r = S(p, {gsub(g, g0): v*ci for g, v in self.c.items() if g != g0}, gsub(self.prec, g0))
        relprec = r.prec
        # sum (-r)^k up to relprec
        out = S(p, {ZERO: 1}, relprec)
        term = S(p, {ZERO: 1}, relprec)
        mr = -r
        for _ in range(400):
            term = term * mr
            term = S(p, term.c, relprec)
            if not term.c: break
            out = out + term
        return S(p, {gsub(g, g0): v*ci for g, v in out.c.items()}, gsub(relprec, g0))
    def __truediv__(self, o): return self * o.inv()
    def coeff(self, g): return self.c.get(g, 0)
    def __repr__(self):
        items = sorted(self.c.items(), key=lambda kv: gfloat(kv[0]))
        s = " + ".join(f"{v}t^{gstr(g)}" for g, v in items[:6])
        return s + (" + ..." if len(items) > 6 else "") + f" [prec {gstr(self.prec)}]"

def mono(p, g, c=1, prec=None):
    return S(p, {g: c}, prec)

def evalpoly(P, ser):
    """value of polynomial P at series ser (list); returns series"""
    p = P.p
    prec = min((s.prec for s in ser), key=gfloat)
    res = S(p, {}, (Fr(10**6), Fr(0)))
    cache = {}
    def pw(i, k):
        if (i, k) not in cache:
            j = max([kk for (ii, kk) in cache if ii == i and kk < k] or [0])
            cur = cache[(i, j)] if j else None
            for kk in range(j+1, k+1):
                cur = ser[i] if cur is None else cur * ser[i]
                cache[(i, kk)] = cur
        return cache[(i, k)]
    first = True
    for e, c in P.t.items():
        term = None
        for i, k in enumerate(e):
            if k:
                term = pw(i, k) if term is None else term * pw(i, k)
        if term is None:
            term = S(p, {ZERO: c}, (Fr(10**6), Fr(0)))
        else:
            term = term.scale(c)
        res = res + term
    return res
