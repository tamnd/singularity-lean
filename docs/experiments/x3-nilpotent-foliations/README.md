# X3: the invariant of a p-closed derivation on cell 5 valuations (nilpotent linear part)

This folder holds experiment X3 of the general dimension programme (issue G5.2-3, milestone "G5. The degree p step", target G5.2). It is pure Python. It needs no Lean, no Sage and no package outside the Python standard library.

## What X3 computes

Let k be an algebraically closed field of characteristic p, M a function field of dimension 4 over k, and nu a rank one valuation of M/k with residue field k. A purely inseparable step of degree p below M is the kernel of a p-closed derivation D of M (D^p = cD). On a regular local ring R with parameters z_1, ..., z_4 we write D = g D_R with D_R = sum b_j d/dz_j saturated (the b_j have no common factor). Then D_R^p = c_R D_R with c_R in R.

- e = ord(b) is the order of the saturated field. e = 0 means that D_R is smooth.
- For e >= 1 the field induces a linear part L on m/m^2. The field is multiplicative when e = 1 and c_R(0) is not 0. It has nilpotent linear part when e = 1 and L is nilpotent.
- gamma = sup over units u of ord(c_{uD_R}). The naive entry ord(c_R) of the first plan depends on the choice of D_R (see `iota_dep.py`), so we use gamma. The invariant is iota = (e, gamma), and iota = (0, 0) in the smooth case. gamma = 0 exactly in the multiplicative case.

The scripts blow up along nu (at a point, or along a coordinate centre), compute the transform of D, saturate it, and print iota, the Jordan type of L, nu(m), nu(D m) and the chart data at each step. The valuations are arc valuations nu(f) = ord_t f(arc(t)) for arcs of generalized power series with exponents in Q + Q sqrt 2.

The results and their proofs are in research note 30 of the programme ("G5.2 at m = 4: the nilpotent linear part") and in the handbook section on valuative foliations in dimension 4 (Volume 10, Chapter 5, issue G5.2-2 in tamnd/singularity-handbook). The names Theorem A, Proposition C and Proposition D below follow note 30. In short:

- Theorem A (proved): a point blowup along nu of a nilpotent D_R with e = 1 does not change the saturated field, never gives a multiplicative field, gives a smooth field exactly when nu(D_R(m)) = nu(m), and otherwise iota does not drop. So the lemma of the plan that "one blowup makes iota drop" (Lemma G6'.b of note 02) is false.
- Proposition C (proved): for J_4 = z_2 d_1 + z_3 d_2 + z_4 d_3 (p >= 5) and every nu with nu(z_1) < nu(z_2) < 2 nu(z_1) rationally independent, nu(z_3) = nu(z_1 z_2) and nu(z_4) = nu(z_1^2 z_2), no ring of the quadratic sequence is smooth or multiplicative.
- Proposition D (proved, with a hypothesis on ties): for the same data, the blowup of the invariant surface V(c, d) of a Jordan chain c to d of L, then point blowups, reach a multiplicative ring in finitely many steps.

## How to run

From the root of the repository:

```
python3 -I docs/experiments/x3-nilpotent-foliations/exB.py
```

Each script puts its own folder on `sys.path`, so the command works from any directory and with `-I`. The library files `poly.py`, `hahn.py`, `blow.py`, `gamma.py`, `pclosed.py`, `vals.py` and `run2.py` print nothing when run alone. The raw output of each script that prints is in `results/<script>.txt`. The run times below are for one core of an Apple laptop with Python 3.

| Script | What it prints | Time |
|---|---|---|
| `hoch.py` | the check of (uD)^(p-1)(u) = -u D^(p-1)(u^(p-1)) for p = 2, 3, 5, 7, 11 | under 1 s |
| `hoch2.py` | the check of Hochschild's formula (uD)^p = u^p D^p + (uD)^(p-1)(u) D for p = 2, 3, 5, 7 | under 1 s |
| `iota_dep.py` | c_{uD} for D = J_4, p = 5, u = 1 + z_1 | under 1 s |
| `exA.py` | J_4 along the older arcs nuA and nuB | 1 s |
| `exB.py` | J_4 and D_2 = z_2 d_1 + z_3^2 d_2 along nuA2, nuB2, nuC2, 12 point blowups each | 67 s |
| `exC.py` | the examples E5a, E5b, E6a, E6b, E7, E8 (see below) | 14 s |
| `exD.py` | long point blowup runs of J_4 with a short line per ring | 231 s |
| `exE.py` | J_4 along nuB2 with the Jordan chain surface at R_2 | under 1 s |
| `exF.py` | J_4 along nuP: points only (12 steps), then with the Jordan chain surface at R_2 | under 1 s |
| `exG.py` | J_4 along nuC2, full output, 9 point blowups | 1 s |
| `exH.py` | J_4 along nuC2 and nuA2 with the Jordan chain surface at R_2 | 2 s |
| `deltatest.py` | the random test of the gap delta = nu(D m) - nu(m) | 235 s |

How to read the output. `R<k>` is the k-th ring. `iota=(e, g)`: g is gamma; `('>=', N)` means that the linear system for gamma >= N is solvable, so gamma >= N (the script stops at N). `jordan` is the Jordan type of L when e = 1. In the printed fields, `u0, u1, u2, u3` are the coordinates z_1, ..., z_4 of the current ring. In values, `1r2` is sqrt 2, so `3+-2r2` is 3 - 2 sqrt 2. After each ring, the line `blowup` gives the centre, the chart (the coordinate x with the least value), the residues of the ratios z_j/x, and the division exponent a (the transform of D is divided by x^a; a = 0 means that the saturated field does not change, a = 1 is a dicritical step, a = -1 means that the centre is not invariant).

## Precision and exactness

All arithmetic is exact over GF(p) and in Q + Q sqrt 2 (the sign test is exact). The arcs are truncated: each series knows its terms up to a stated precision, and a run stops ("precision exhausted") when a value is not decided by the known terms. So every row below holds for every arc that agrees with the given one up to that precision. Among those arcs there are arcs whose four series are algebraically independent over k, and for such an arc nu is a valuation of k(z_1, ..., z_4) of rank one with residue field k (note 30, Section 6.1). The arcs as written have periodic coefficients and can be algebraic; this does not matter, by the same remark.

The intended cells of the valuations (`nuA2` in N(1,3), `nuB` in Z(2,2), `nuC2` and `nuP` in N(2,2)) are not proved. `nuB2` lies in the complete part. Theorem A and Propositions C and D depend only on finitely many values and residues, so they do not depend on the cell.

## Data tables

All rows are exact computations over GF(p) for the truncated arcs, by the scripts named.

### Point blowup runs, p = 5 (`exB.py`, `exD.py`, `exA.py`, `exG.py`)

| Field | Valuation | Result |
|---|---|---|
| J_4 | nuA2 | Jordan types (4), (3,1), then (2,1,1) for R_2 to R_8, (2,2) at R_9, smooth at R_10. iota = (1, >= 6) up to R_9 (in fact gamma is infinite, since c = 0 for J_4). delta = 4/5 at R_0 to R_5, then 3/5, 2/5, 1/5, 0 at R_6 to R_9. All a = 0. |
| D_2 | nuA2 | iota = (1, >= 6), (2, >= 6), then (1, 0) (multiplicative) at R_2 after a dicritical step, smooth at R_6. |
| J_4 | nuB | (4), (3,1), (2,1,1); e = 2 at R_3; the dicritical point blowup (a = 1) gives iota = (1, 0) at R_4; it stays multiplicative. |
| J_4 | nuB2 | (4), (3,1), then (2,1,1) at every computed ring: iota = (1, >= 6) for 12 rings in `exB.py`, e = 1 and type (2,1,1) for 20 rings in `exD.py`, with delta = sqrt 2 - 1 constant. This is Proposition C. |
| J_4 | nuP | (4), (3,1), then (2,1,1) for 12 rings, iota = (1, >= 4), all residues 0 (`exF.py`). This is Proposition C. |
| J_4 | nuC2 | (4), (3,1), (2,1,1), then e = 2 from R_3 on, gamma alternates between 4 and >= 6. All point blowups from R_3 on are dicritical (a = 1). After 30 steps (`exD.py`) e is still 2; the chart is z_2 for R_3 to R_9 and z_1 from R_10 on; delta decreases from 0.386 to 0.167. Termination is open. |
| D_2 | nuB2, nuC2 | multiplicative at R_2. |
| J_4 | arcZ (seed 3, values (1,2,3,4)) | smooth at R_3, after two steps with a nonzero residue (`exD.py`). |

### The defect example of note 02 and J_4 on a defect arc with value group Z (`exC.py`, E5a and E5b)

E5a: the derivation d/dz_1 along the arc z_1 = t, z_2 = t + ..., with z_3, z_4 of value 2 (value group Z, the step has defect). iota = (0, 0) at R_0: the field is smooth, so there is nothing to resolve.

E5b: J_4, p = 5, value group Z, nu(z) = (1, 2, 2, 2). The step M / ker J_4 has defect.

| Ring | iota | Jordan type | nu(z) | delta | Blowup |
|---|---|---|---|---|---|
| R_0 | (1, >= 6) | (4) | (1, 2, 2, 2) | 1 | chart z_1, residues 0, 0, 0, a = 0 |
| R_1 | (1, >= 6) | (3, 1) | (1, 1, 1, 1) | 0 | chart z_1, residues 3, 3, 2, a = 0 |
| R_2 | (0, 0), smooth | | | | |

### Other centres (`exC.py`, E6 and E7)

| Example | Centre | Result |
|---|---|---|
| E6a: D_6 = z_3 (z_1 d_1 + z_2 d_2) + z_1 d_4, nu(z_1) < nu(z_2) | V(z_1, z_2), in Sing(D_6), radial normal part | iota = (1, 4) at R_0, a = 1, smooth after the blowup (field z_3 d_1 + d_4) |
| E6b: the same field, nu(z_2) < nu(z_1) | V(z_1, z_2) | iota = (1, 4), a = 1, then iota = (1, >= 6) with Jordan type (2,2) (field z_3 d_2 + z_1 d_4 in the new coordinates) |
| E7: J_4 along nuA2 | the curve V(z_1, z_2, z_3), not invariant | a = -1, iota goes from (1, >= 6) to (1, 5) exactly, Jordan type (2,1,1); the next point blowup gives (1, >= 6) again |

### The cusp field (`exC.py`, E8)

D = 2 z_2 d_1 + 3 z_1^2 d_2 in dimension 4, along nuA2.

| p | R_0 | R_1 | R_2 | R_3 | R_4 to R_6 |
|---|---|---|---|---|---|
| 5 | (1, >= 6), (2,1,1), a = 0 | (1, >= 6), (2,1,1), a = 0 | (2, >= 6), a = 1 | (1, 0), multiplicative | (1, 0) |
| 7 | (1, 2), (2,1,1), a = 0 | (1, 3), (2,1,1), a = 0 | (2, >= 6), a = 1 | (1, 0), multiplicative | (1, 0) |

At p = 7, iota goes up twice ((1, 2) < (1, 3) < (2, >= 6)) before it falls to (1, 0). This is one of the counterexamples to Lemma G6'.b.

### The Jordan chain surface (`exE.py`, `exF.py`, `exH.py`), Proposition D

In all runs the field at R_2 is the field F_2 of note 30 Section 6.5, and the centre at R_2 is the surface V(z_3, z_4) spanned by the Jordan chain z_3 to z_4.

| Valuation | Result |
|---|---|
| nuB2 | iota = (1, >= 5) at R_0 to R_2, (2, >= 5) at R_3 after the surface blowup (a = 0), then a dicritical point blowup (a = 1) gives (1, 0) at R_4; multiplicative up to R_9. |
| nuP | the same pattern: (2, >= 4) at R_3, (1, 0) at R_4 and R_5. Points only (first run of `exF.py`) never end in 12 steps. |
| nuC2 | (2, >= 4) at R_3, chart z_3 with residues 0 and a = 1, multiplicative (1, 0) at R_4, smooth at R_5. The pure point run did not end in 30 steps. |
| nuA2 | (2, >= 4) at R_3 to R_6, three steps in the same chart with a = 1, then a step with a nonzero residue (2) and R_7 is smooth. This is the tie case that the hypothesis of Proposition D (iii) does not cover. |

### Single computations

- `iota_dep.py`, p = 5, D = J_4: D^5(z_j) = 0 for all j, so c_D = 0. For u = 1 + z_1, c_{uD} = -z_3^2 + 2 z_2 z_4 + z_2^2 z_3 - 2 z_1 z_3^2 - z_1 z_2 z_4 + z_2^4 + z_1 z_2^2 z_3 - z_1^2 z_3^2 + 2 z_1^2 z_2 z_4, of order 2. So ord(c_R) depends on the saturation.
- `hoch.py`, `hoch2.py`: both identities hold for the listed primes (exact checks in the universal differential polynomial ring).
- `deltatest.py`, p = 5, 400 random fields (strictly triangular random linear part plus random quadratic terms) and random arcs: 433 point blowup transitions from a nilpotent ring with e = 1 to a singular ring, and delta goes up in 2 of them. So delta is not monotone. The random fields are not checked to be p-closed; the gap delta does not use p-closedness. The two cases were not checked by hand.
