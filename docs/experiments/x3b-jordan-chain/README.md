# X3b: the Jordan chain centre lemma for nilpotent p-closed derivations in dimension 4

This folder holds experiment X3b of the general dimension programme (issue G5.2-8, milestone "G5. The degree p step", target G5.2). It continues experiment X3 in `../x3-nilpotent-foliations/`. It is pure Python. It needs no Lean, no Sage and no package outside the Python standard library.

## What X3b computes

The setting is the setting of X3: k is an algebraically closed field of characteristic p, D is a p-closed derivation of a function field of dimension 4 over k, and on a regular local ring R with parameters z_1, ..., z_4 the field D_R is the saturation of D. We study the case where D_R has order e = 1 and a nilpotent linear part L.

- D_R is flag adapted if, for a lift z_{c,1}, ..., z_{c,r} of each Jordan chain of L (with L(z_{c,i}) = z_{c,i+1}), D_R maps each ideal (z_{c,j}, ..., z_{c,r}) into itself.
- The chain sequence of a chain blows up V(z_{r-1}, z_r), then V(z_{r-2}, z_{r-1}), and so on to V(z_1, z_2). If each step has the chart of the smaller index with residue 0, the last ring has parameters u_1, ..., u_r with z_i = u_1 ... u_i.
- A logarithmic field is G = sum f_v u_v d/du_v. Its ideal is F = (f_1, ..., f_n), its linear part matrix m is the matrix of the linear parts of the f_v, and S is the set of zero columns of m. G is nondegenerate if the kernel of m is spanned by the e_s with s in S.

The scripts blow up coordinate centres with a given chart and given residues in F_p, compute the transform of D, saturate it, and classify the result as smooth, e = 1 with a linear part that is not nilpotent (multiplicative, because the transform is p-closed), e = 1 nilpotent with its Jordan type, or e >= 2. A branch is bad if it is in one of the last two classes. All arithmetic is exact over F_p.

The results and their proofs are in research note 37 of the programme ("G5.2 at m = 4: the Jordan chain centre lemma"), with the corrections of its referee report (note 37a), and in Volume 10, Section 5.3 of the handbook (tamnd/singularity-handbook, issue #1369). The comments in the scripts name the results of note 37. The handbook numbers are:

| Note 37 | Handbook Section 5.3 | Content |
|---|---|---|
| Theorem 2.2 | Theorem 5.3.7 | the Jordan chain centre lemma: chain blowups keep D_R, ties are smooth, the end is a logarithmic field |
| Lemmas 3.1, 3.2 | Lemma 5.3.9 | the tie lemma: a tie branch is bad only if m tau = 0 and B(tau) is nilpotent |
| Corollary 3.3, Proposition 3.5 | Corollary 5.3.10, Proposition 5.3.11 | nondegenerate logarithmic fields end |
| Theorem 2.5 | Theorem 5.3.12 | linear fields of types (4), (3,1), (2,2) end in at most 4, 3, 3 blowups |
| Corollary 2.6 | Corollary 5.3.13 | the ties of Proposition 5.2.27 (note 30, Proposition D) |
| Proposition 3.4 | Example 5.3.14 | point blowups alone do not end the J_{3,1} logarithmic field |
| Theorem 4.2 | Theorem 5.3.16 | flag adapted fields of type (4) end, except for three residue patterns |
| Proposition 4.3 | Example 5.3.17 | a dicritical blowup makes a nilpotent field multiplicative |
| Examples 3.6, 3.7 | Examples 5.3.18, 5.3.19 | degenerate cases and a point that is not flag adapted |

## How to run

From the root of the repository:

```
python3 -I docs/experiments/x3b-jordan-chain/t4.py
```

Each script puts its own folder and `../x3-nilpotent-foliations/` on `sys.path`, so the command works from any directory and with `-I`. The scripts use the libraries `poly.py` and `pclosed.py` of X3. Scripts that take arguments read them from the command line, and the table gives the arguments of the recorded runs. The library files `jc.py`, `linch.py`, `resolver.py`, `resolver2.py` and `resolver3.py` print nothing when run alone. `t3.py` and `t23.py` are helpers. The raw output of each recorded run is in `results/<script>.txt`; its first line is the command and its last line is the run time. The times are for one core of a small Linux server with Python 3, with other jobs on the machine.

| Script | Arguments | What it prints | Time |
|---|---|---|---|
| `t1.py` | | the chain sequence of J_4 with zero residues, and the ties of the first step | under 1 s |
| `t2.py` | | which quadratic logarithmic fields in dimension 2 and 3 are p-closed, p = 5 | 1 s |
| `t3.py` | | random degenerate quadratic logarithmic fields in dimension 3 and their kernels (helper) | 2 s |
| `t4.py` | | Theorem 5.3.12: the chain sequences of the three linear types and all branches of the blowup of V(u_A), p = 5 | under 1 s |
| `t5.py` | | Theorem 5.3.12: J_4 along the test valuations of X3, chain centres then V(u2, u3, u4) | 3 s |
| `t6.py` | | the p-closed members of J_4 + z_1 diag(a, b, c, d), p = 5, 7 | 5 s |
| `t7.py` | `5` | the chain sequence of these members, with the ties and the bad branches of the last point blowup | 4 s |
| `t8.py` | `5`, `7` | the chain sequence of these members and all branches of the last centre | 12 s, 76 s |
| `t9.py` | | two p-closed quadratic logarithmic fields in dimension 3 | under 1 s |
| `t10.py` | | degenerate p-closed quadratic logarithmic fields in dimension 3 and 4, and their bad branches after a point blowup | 17 s |
| `t11.py` | | the same fields in dimension 3: the blowup along the kernel line | 11 s |
| `t12.py` | | three degenerate fields in dimension 3: the nilpotent branches of a point blowup | under 1 s |
| `t13.py` | | the chain centre blowup of these nilpotent points, with ties | under 1 s |
| `t14.py` | `5`, `7` | dimension 3: classification of the bad branches of degenerate fields | 9 s, 17 s |
| `t15.py` | | dimension 3: examples of bad branches | 9 s |
| `t16.py` | | dimension 3: the bad branches are flag adapted, with smooth ties and a logarithmic end | 11 s |
| `t17.py` | `2000 5` | the same classification in dimension 4 | 14 s |
| `t18.py` | | the branch search on J_4, J_{3,1}, J_{2,2} and J_4 + z_1 E | 1 s |
| `t19.py` | `3 3000 7 6` | branch search on degenerate fields in dimension 3 (arguments: n, trials, seed, depth) | 20 s |
| `t19b.py` | `20000 3 6 3000` | branch search with `resolver2.py` in dimension 4 (arguments: trials, seed, depth, node budget) | 258 s |
| `t19c.py` | `20000 3 6 3000` | branch search with `resolver3.py` in dimension 4 (same arguments) | 302 s |
| `t20.py` | | Example 5.3.17, p = 3, 5, 7 | under 1 s |
| `t21.py` | | Corollary 5.3.13: all branches of the point blowup of the field Q of note 30, and the blowup of V(b, c, d), p = 5, 7 | 1 s |
| `t22.py` | | Example 5.3.14: the bad branches of one point blowup of the J_{3,1} logarithmic field, p = 5 | 1 s |
| `t24.py` | M37 | the branch search on the field with linear part matrix M37, to the first point that is not flag adapted | 17 s |
| `t25.py` | | Example 5.3.18: coordinate centres after small linear changes | 90 s |
| `t26.py` | | Theorem 5.3.16: the pairs (K, t) with diag(t) C_K nilpotent, p <= 23 | 18 s |
| `t27.py` | M37 | Example 5.3.19: the point that is not flag adapted, and its p-closedness | under 1 s |
| `t28.py` | | Theorem 5.3.16: the closed form (cases i to iii) against the brute force, p <= 31 | 74 s |
| `t29.py` | `p K` | p-closed members of D(z_i) = z_{i+1} + c_i z_1^K z_i with c_4 = 0, and their patterns | 1 s each |
| `t30.py` | | Theorem 5.3.16, case ii traced: p = 5, D = (z_2 + z_1^3, z_3 + 2 z_1^2 z_2, z_4, 0) | 1 s |
| `t31.py` | `p K` | as `t29.py`, with c_4 free | 6 s at most |
| `ref32.py` | `5 300 11`, `7 100 12` | Lemma 5.3.9 against the actual blowups of random logarithmic fields (arguments: p, trials, seed) | 38 s, 18 s |
| `ref42.py` | `5 2 30 1`, `7 2 20 2`, `7 3 20 3`, `5 4 10 4` | Theorem 5.3.16, part 2, against the actual blowups (arguments: p, K, trials, seed) | 75, 252, 409, 81 s |

Here M37 is the argument `'[[4,0,0,0],[2,1,1,4],[3,1,1,0],[2,0,0,2]]'`, and `t29.py` and `t31.py` were run for (p, K) = (5, 1), (7, 1), (5, 2), (5, 3), (5, 4), (7, 3), (7, 4). `t23.py m depth` prints the branch search tree for one field; it has no recorded run.

How to read the output. In the printed fields, `u0, u1, u2, u3` are the coordinates of the current ring, and a field is the list (D(u0), ..., D(u3)). A logarithmic field with coefficients f_v is printed as the list (u_v f_v). `chart` is the index of the coordinate x of the chart, `res` or `residues` gives the residues of the ratios u_j/x, and `a` is the division exponent (the transform is divided by x^a; a = 1 is a dicritical step). `e=1 nilpotent J=(2, 1, 1)` gives the Jordan type, `e=1 non-nilpotent` is a multiplicative point, `e=2` is a point of order 2. In `t26.py` the first entry of a pair is K - 1.

## Precision and exactness

All arithmetic is exact over F_p, and the p-closed test computes D^p exactly. Residues run over F_p only, so a run checks all branches with residues in F_p. The proofs in the handbook hold over every algebraically closed field of characteristic p. The random runs (`t10.py`, `t17.py`, `t19*.py`, `ref32.py`, `ref42.py`) use the seed given on the command line or in the script, so they repeat exactly.

Note 37 reports the counts 421 of 421 (dimension 3) and 99, then 115 of 122 (dimension 4) for the branch search. These were runs with arguments that were not recorded. The runs recorded here use the arguments in the table, so their counts differ.

## Data tables

All rows are exact computations over F_p by the scripts named.

### The chain sequence and linear fields (`t1.py`, `t4.py`, `t5.py`, `t18.py`)

| Field | Chain steps | Logarithmic field | Last centre | Branches | Bad |
|---|---|---|---|---|---|
| J_4, p = 5 | a = 0 at each step; types (3,1), (2,1,1), then e = 2 | f = (u2, u3 - u2, u4 - u3, -u4) | V(u2, u3, u4) | 75 | 0 |
| J_{3,1}, p = 5 | a = 0; type (2,1,1), then e = 2 | f = (u2, u3 - u2, -u3, 0) | V(u2, u3) | 10 | 0 |
| J_{2,2}, p = 5 | a = 0; type (2,1,1), then e = 2 | f = (u2, -u2, u4, -u4) | V(u2, u4) | 10 | 0 |

The ties of the first chain step of J_4 are smooth (`t1.py`). Along `nuA2`, `nuB`, `nuB2`, `nuC2` and `nuP`, the sequence for J_4 reaches a multiplicative ring at R_4; along `arcZ` and `nuG` the first chain step is smooth (`t5.py`). The branch search ends J_4, J_{3,1}, J_{2,2} and J_4 + z_1 E with 3, 2, 2 and 3 chain centres and one logarithmic centre (`t18.py`).

### The tie lemma (`ref32.py`)

Random logarithmic fields, point blowup, each branch compared with the prediction of Lemma 5.3.9 (bad if and only if m(tau) = 0 and B(tau) is nilpotent):

| p | Trials | Seed | Branches | Bad | Bad but not predicted | Predicted but not bad |
|---|---|---|---|---|---|---|
| 5 | 300 | 11 | 62810 | 38 | 0 | 0 |
| 7 | 100 | 12 | 28980 | 9 | 0 | 0 |

### The ties of Proposition 5.2.27 (`t21.py`)

| p | Tie branches | Smooth | Multiplicative | Toric charts | Blowup of V(b, c, d) |
|---|---|---|---|---|---|
| 5 | 496 | 463 | 33 | a: e = 2 (same shape); b, c, d: multiplicative | 0 bad |
| 7 | 1368 | 1347 | 21 | a: e = 2 (same shape); b, c, d: multiplicative | 0 bad |

### Point blowups of the J_{3,1} logarithmic field (`t22.py`, p = 5)

The point blowup of G = (u2, u3 - u2, -u3, 0) has 10 bad branches: the toric charts u1 and u4 (e = 2), and 4 tie points with residue c in {1, 2, 3, 4} of u4/u1, each seen in the chart u1 and in the chart u4 (nilpotent of type (2,1,1)).

### Flag adapted fields of type (4) (`t26.py`, `t28.py`, `ref42.py`, `t29.py`, `t31.py`, `t30.py`)

The pairs (K mod p, t) with t in F_p^3, t not 0, and diag(t) C_K nilpotent:

| p | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 |
|---|---|---|---|---|---|---|---|---|---|
| pairs | 8 | 18 | 40 | 24 | 32 | 36 | 88 | 112 | 60 |
| mismatches with cases i to iii | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

`ref42.py` runs random flag adapted fields of type (4) through the chain sequence, K - 1 toric point blowups (all other branches checked) and all branches of the K-th point blowup, with the vectors of the three patterns forced:

| (p, K) | Trials | Seed | Fields | Pattern fields | Case | Bad points per pattern field | Fields with no bad point | Mismatches |
|---|---|---|---|---|---|---|---|---|
| (5, 2) | 30 | 1 | 54 | 8 | ii | 1 | 46 | 0 |
| (7, 2) | 20 | 2 | 68 | 6 | iii | 1 | 62 | 0 |
| (7, 3) | 20 | 3 | 68 | 12 | ii | 1 | 56 | 0 |
| (5, 4) | 10 | 4 | 34 | 4 | i | 1 | 30 | 0 |

p-closed members of D(z_i) = z_{i+1} + c_i z_1^K z_i:

| (p, K) | c_4 = 0 (`t29.py`) | c_4 free (`t31.py`) | Patterns |
|---|---|---|---|
| (5, 1) | 8 | 40 | none |
| (7, 1) | 12 | 84 | none |
| (5, 2) | 4 | 4 | all case ii: c = (a, -a/2, 0, 0) |
| (5, 3) | 0 | 0 | |
| (5, 4) | 4 | 4 | all case i: c = (a, 0, 0, 0) |
| (7, 3) | 6 | 6 | all case ii: c = (a, -a/2, 0, 0) |
| (7, 4) | 0 | 0 | |

`t30.py` traces D = (z_2 + z_1^3, z_3 + 2 z_1^2 z_2, z_4, 0) at p = 5 (K = 2, case ii): the chain sequence gives a logarithmic field with e = 2, the toric point blowup keeps e = 2, and the second point blowup has one bad point, tau = (1, 4, 3, 0), seen in three charts, nilpotent of type (3,1) and p-closed. The branch search ends it with 2 chain centres and 1 logarithmic centre.

### Example 5.3.17 (`t20.py`)

For D = z_1 z_2 d_2 + (2 z_1 z_3 + z_2) d_3 and p = 3, 5, 7: the chart z_1 with residue 0 has a = 1 and a linear part with eigenvalues 1, 2 (multiplicative); the chart z_1 with each nonzero residue and the chart z_2 are smooth.

### Degenerate logarithmic fields (`t10.py`, `t11.py`, `t14.py`, `t16.py`, `t17.py`, `t19.py`, `t19b.py`, `t19c.py`)

| Run | Fields | Result |
|---|---|---|
| `t10.py`, dimension 3 | 183 degenerate p-closed | 65 with a bad branch after one point blowup |
| `t10.py`, dimension 4 | 1 | no bad branch |
| `t16.py`, dimension 3 | 140 bad branches | 115 nilpotent and flag adapted, with good ties and a nondegenerate logarithmic end that V(u_A) ends; 25 logarithmic with e = 2 (24 nondegenerate, 1 degenerate) that V(u_A) ends |
| `t17.py`, dimension 4 | 6 fields, 9 bad branches | 7 flag adapted with a nondegenerate logarithmic end that V(u_A) ends; 2 not flag adapted (the chain centre gives e = 2, not logarithmic) |
| `t19.py`, dimension 3 | 413 | all ended, depth at most 6, no point blowup |
| `t19b.py`, dimension 4 | 63 | 55 ended, 8 at the node budget |
| `t19c.py`, dimension 4 | 63 | 60 ended, 3 at the node budget; 618 points with e = 1 whose chain centre is not invariant |

No run found a field that the search could not end. The fields at the node budget are undecided.
