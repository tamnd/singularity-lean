/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdjoinRoot
import Singularity.Control.CrossingFibreCover

/-!
# Every branch `B_q` is nonempty and has `w_a` in its closure

This file completes Example 7.5.6(6) of Volume 10 for the closed points `q` of `𝔾_m` of any
degree. Let `a = i/(i + j)` with `i, j ≥ 1` coprime, and let `q` be given by a monic irreducible
`g ∈ k[v]` with `g ≠ v`. The branch `B_q` of the fibre `F_a` (`Singularity.fibreBranch`) is
nonempty and `w_a` lies in its closure. For `q` of degree one this is
`Singularity.segmentPoint_mem_closure_fibreBranchSet`.

The proof passes to the residue field `L = k[v]/(g)` of `q`, where `g` has the root `θ ≠ 0`. Over
`L` the branch points `w_{θ, s}` of `Singularity.fibreBranchPoint` are defined, and their
restrictions to `k[x, y]` (`Singularity.fibreCoverPoint`) are points of the link. At `s = 0` the
restriction is `w_a`. For `s > 0`, write `g = (v - θ) h` over `L`. Then `G_g = G_{v - θ} G_h`, the
first factor has value `e^{-i j/(i + j) - s}` and the second at most `e^{-i j (n - 1)/(i + j)}`, so
`|G_g| < e^{-i j n/(i + j)}` and the point lies on `B_q`. As `s → 0` the points tend to `w_a`.

## Main definitions

* `Singularity.fibreCoverSeminorm`: the seminorm of `w_{θ, s}` over `L`, restricted to `k[x, y]`.
* `Singularity.fibreCoverPoint`: the corresponding point of the link of `(𝔸², (xy))`.

## Main results

* `Singularity.segmentSeminorm_map`: `w_a` is unchanged by extension of the field of coefficients.
* `Singularity.fibreCoverPoint_zero`, `Singularity.fibreCoverPoint_mem_fibreBranch`: the points
  start at `w_a` and lie on the branch `B_q` for `s > 0`.
* `Singularity.fibreBranch_nonempty`, `Singularity.segmentPoint_mem_closure_fibreBranch`:
  Example 7.5.6(6), each branch `B_q` is nonempty and `w_a` lies in its closure.
-/

open AlgebraicGeometry MvPolynomial Filter Topology

universe u

namespace Singularity

variable {k : Type u} [Field k] {L : Type*} [Field L] [Algebra k L] {i j : ℕ}

variable (L) in
/-- The point `w_a` is unchanged by extension of the field of coefficients: the value of
`w_a` on `q` depends only on the support of `q`. -/
theorem segmentSeminorm_map (a : ℝ) (q : MvPolynomial (Fin 2) k) :
    segmentSeminorm L a (MvPolynomial.map (algebraMap k L) q) = segmentSeminorm k a q := by
  have hs := support_map_of_injective q (algebraMap k L).injective
  rcases q.support.eq_empty_or_nonempty with hq | hq
  · rw [support_eq_empty.mp hq, map_zero, map_zero, map_zero]
  have hq' : (MvPolynomial.map (algebraMap k L) q).support.Nonempty := by
    rw [hs]
    exact hq
  rw [segmentSeminorm_eq_sup' a hq, segmentSeminorm_eq_sup' a hq']
  exact Finset.sup'_congr hq' hs fun _ _ => rfl

variable (L) in
/-- The forms `G_h` commute with extension of the field of coefficients. -/
theorem map_fibreForm (h : Polynomial k) (N : ℕ) :
    MvPolynomial.map (algebraMap k L) (fibreForm k i j h N) =
      fibreForm L i j (h.map (algebraMap k L)) N := by
  have e : (MvPolynomial.map (algebraMap k L)).comp
      (MvPolynomial.aeval (R := k) ![(X 1 : MvPolynomial (Fin 2) k) ^ i, X 0 ^ j]).toRingHom =
      (MvPolynomial.aeval (R := L) ![(X 1 : MvPolynomial (Fin 2) L) ^ i, X 0 ^ j]).toRingHom.comp
        (MvPolynomial.map (algebraMap k L)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun t => ?_)
    · simp
    · fin_cases t <;> simp
  rw [fibreForm, fibreForm, Polynomial.homogenize_map]
  exact RingHom.congr_fun e _

variable (k i j) in
/-- The seminorm `f ↦ |f(u^i (θ + w)^b, u^j (θ + w)^d)|` of the branch point `w_{θ, s}` over
`L`, restricted to `k[x, y]`. -/
noncomputable def fibreCoverSeminorm (d b : ℕ) (c : L) (s : ℝ) :
    MulRingSeminorm (MvPolynomial (Fin 2) k) :=
  comapSeminorm (fibreSeminorm L i j d b c s) (MvPolynomial.map (algebraMap k L))

theorem fibreCoverSeminorm_apply (d b : ℕ) (c : L) (s : ℝ) (f : MvPolynomial (Fin 2) k) :
    fibreCoverSeminorm k i j d b c s f =
      fibreSeminorm L i j d b c s (MvPolynomial.map (algebraMap k L) f) :=
  rfl

theorem fibreCoverSeminorm_le_one (d b : ℕ) (c : L) {s : ℝ} (hs : 0 ≤ s)
    (f : MvPolynomial (Fin 2) k) : fibreCoverSeminorm k i j d b c s f ≤ 1 :=
  fibreSeminorm_le_one d b c hs _

theorem fibreCoverSeminorm_X_zero (d b : ℕ) {c : L} (hc : c ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    fibreCoverSeminorm k i j d b c s (X 0) = Real.exp (-fibreParam i j) := by
  rw [fibreCoverSeminorm_apply, map_X, fibreSeminorm_X_zero d b hc hs]

theorem fibreCoverSeminorm_X_mul_X {d b : ℕ} (hdet : i * d = j * b + 1) {c : L} (hc : c ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) : fibreCoverSeminorm k i j d b c s (X 0 * X 1) = Real.exp (-1) := by
  rw [fibreCoverSeminorm_apply, map_mul, map_X, map_X, fibreSeminorm_X_mul_X hdet hc hs]

/-- At `s = 0` the restricted seminorm is `w_a`. -/
theorem fibreCoverSeminorm_zero {d b : ℕ} (hdet : i * d = j * b + 1) {c : L} (hc : c ≠ 0) :
    fibreCoverSeminorm k i j d b c 0 = segmentSeminorm k (fibreParam i j) := by
  ext f
  rw [fibreCoverSeminorm_apply, fibreSeminorm_zero hdet hc, segmentSeminorm_map]

/-- If `θ ≠ 0` is a root of `g ≠ 0` in `L` and `s > 0`, then `|G_g| < e^{-i j n/(i + j)}` for
the restricted seminorm, `n` the degree of `g`. -/
theorem fibreCoverSeminorm_fibreForm_lt {d b : ℕ} (hdet : i * d = j * b + 1) {c : L}
    (hc : c ≠ 0) {s : ℝ} (hs : 0 < s) {g : Polynomial k} (hg0 : g ≠ 0)
    (hroot : (g.map (algebraMap k L)).IsRoot c) :
    fibreCoverSeminorm k i j d b c s (fibreForm k i j g g.natDegree) <
      fibreScale i j g.natDegree := by
  have hij : (i : ℝ) + j ≠ 0 := (cast_add_pos_of_det hdet).ne'
  obtain ⟨h, hgL⟩ : ∃ h, (Polynomial.X - Polynomial.C c) * h = g.map (algebraMap k L) :=
    ⟨_, Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot⟩
  have hh0 : h ≠ 0 := fun h0 => Polynomial.map_ne_zero hg0 (by rw [← hgL, h0, mul_zero])
  have hdeg : g.natDegree = 1 + h.natDegree := by
    rw [← Polynomial.natDegree_map (algebraMap k L), ← hgL,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hh0, Polynomial.natDegree_X_sub_C]
  set v := fibreSeminorm L i j d b c s
  have hB : v (fibreForm L i j h h.natDegree) ≤ fibreScale i j h.natDegree :=
    apply_fibreForm_le v (isNonarchimedean_fibreSeminorm d b c s) (fibreSeminorm_le_one d b c hs.le)
      hij (fibreSeminorm_X_zero d b hc hs.le).le (fibreSeminorm_X_one hdet hc hs.le).le h _
  have hA : v (X 1 ^ i - C c * X 0 ^ j) < fibreScale i j 1 := by
    rw [fibreSeminorm_branch hdet hc hs.le, fibreScale, Nat.cast_one, mul_one]
    exact mul_lt_of_lt_one_right (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith))
  rw [fibreCoverSeminorm_apply, map_fibreForm, ← hgL, hdeg,
    fibreForm_mul (Polynomial.natDegree_X_sub_C c).le le_rfl, fibreForm_X_sub_C, map_mul,
    fibreScale_add]
  calc v (X 1 ^ i - C c * X 0 ^ j) * v (fibreForm L i j h h.natDegree)
      ≤ v (X 1 ^ i - C c * X 0 ^ j) * fibreScale i j h.natDegree :=
        mul_le_mul_of_nonneg_left hB (apply_nonneg _ _)
    _ < fibreScale i j 1 * fibreScale i j h.natDegree :=
        mul_lt_mul_of_pos_right hA (fibreScale_pos _)

variable (k) in
/-- The restriction to `k[x, y]` of the branch point `w_{θ, s}` over `L` (`s` clamped to
`[0, ∞)`), as a point of the link of `(𝔸², (xy))`. -/
noncomputable def fibreCoverPoint {d b : ℕ} (hdet : i * d = j * b + 1) {c : L} (hc : c ≠ 0)
    (s : ℝ) : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) :=
  planeSeminormPoint k (fibreCoverSeminorm k i j d b c (max s 0))
    (fibreCoverSeminorm_le_one d b c (le_max_right _ _))
    (fibreCoverSeminorm_X_mul_X hdet hc (le_max_right _ _))

theorem planeValue_fibreCoverPoint {d b : ℕ} (hdet : i * d = j * b + 1) {c : L} (hc : c ≠ 0)
    (s : ℝ) (q : MvPolynomial (Fin 2) k) :
    planeValue (fibreCoverPoint k hdet hc s) q = fibreCoverSeminorm k i j d b c (max s 0) q :=
  planeValue_planeSeminormPoint _ _ _ q

/-- The points `fibreCoverPoint` depend continuously on `s`. -/
theorem continuous_fibreCoverPoint {d b : ℕ} (hdet : i * d = j * b + 1) {c : L} (hc : c ≠ 0) :
    Continuous (fibreCoverPoint k hdet hc) :=
  continuous_planeSeminormPoint (fun s => fibreCoverSeminorm k i j d b c (max s 0)) _ _
    fun _ => (continuous_fibreSeminorm d b c _).comp (continuous_id.max continuous_const)

/-- At `s = 0` the point is `w_a`. -/
theorem fibreCoverPoint_zero {d b : ℕ} (hdet : i * d = j * b + 1) {c : L} (hc : c ≠ 0) :
    fibreCoverPoint k hdet hc 0 = segmentPoint k (fibreParam i j) := by
  refine eq_of_planeValue_eq fun q => ?_
  rw [planeValue_fibreCoverPoint, planeValue_segmentPoint,
    segmentClamp_of_mem fibreParam_nonneg fibreParam_le_one, max_self,
    fibreCoverSeminorm_zero hdet hc]

/-- For `s > 0` the point lies on the branch `B_q` of every `g ≠ 0` with the root `θ`. -/
theorem fibreCoverPoint_mem_fibreBranch {d b : ℕ} (hdet : i * d = j * b + 1) {c : L}
    (hc : c ≠ 0) {s : ℝ} (hs : 0 < s) {g : Polynomial k} (hg0 : g ≠ 0)
    (hroot : (g.map (algebraMap k L)).IsRoot c) :
    fibreCoverPoint k hdet hc s ∈ fibreBranch i j g := by
  refine ⟨?_, ?_⟩
  · rw [planeValue_fibreCoverPoint, fibreCoverSeminorm_X_zero d b hc (le_max_right _ _)]
  · rw [planeValue_fibreCoverPoint, max_eq_left hs.le]
    exact fibreCoverSeminorm_fibreForm_lt hdet hc hs hg0 hroot

theorem segmentPoint_mem_closure_fibreBranch_of_root {d b : ℕ} (hdet : i * d = j * b + 1)
    {c : L} (hc : c ≠ 0) {g : Polynomial k} (hg0 : g ≠ 0)
    (hroot : (g.map (algebraMap k L)).IsRoot c) :
    segmentPoint k (fibreParam i j) ∈ closure (fibreBranch i j g) := by
  rw [← fibreCoverPoint_zero hdet hc]
  have ht : Tendsto (fibreCoverPoint k hdet hc) (𝓝[>] 0) (𝓝 (fibreCoverPoint k hdet hc 0)) :=
    ((continuous_fibreCoverPoint hdet hc).tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun s hs =>
    fibreCoverPoint_mem_fibreBranch hdet hc hs hg0 hroot)

/-- The root `θ` of a monic irreducible `g ≠ v` in `k[v]/(g)` is not zero. -/
theorem root_ne_zero_of_ne_X {g : Polynomial k} (hgm : g.Monic) (hgi : Irreducible g)
    (hgX : g ≠ Polynomial.X) : AdjoinRoot.root g ≠ 0 := fun h0 => hgX <| by
  have h1 : AdjoinRoot.mk g Polynomial.X = 0 := by
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_X]
    exact h0
  exact Polynomial.eq_of_monic_of_associated hgm Polynomial.monic_X
    (hgi.associated_of_dvd Polynomial.irreducible_X (AdjoinRoot.mk_eq_zero.1 h1))

/-- **Example 7.5.6(6)** of Volume 10: for `a = i/(i + j)` with `i ≥ 1` coprime to `j`, the
point `w_a` lies in the closure of the branch `B_q` at every closed point `q` of `𝔾_m`, given by a
monic irreducible `g ∈ k[v]` with `g ≠ v`. -/
theorem segmentPoint_mem_closure_fibreBranch {i j : ℕ} (hi : 0 < i) (hcop : Nat.Coprime i j)
    {g : Polynomial k} (hgm : g.Monic) (hgi : Irreducible g) (hgX : g ≠ Polynomial.X) :
    segmentPoint k (fibreParam i j) ∈ closure (fibreBranch i j g) := by
  obtain ⟨d, b, hdet⟩ := exists_nat_det hi hcop
  have : Fact (Irreducible g) := ⟨hgi⟩
  refine segmentPoint_mem_closure_fibreBranch_of_root hdet (root_ne_zero_of_ne_X hgm hgi hgX)
    hgi.ne_zero ?_
  rw [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.isRoot_root g

/-- **Example 7.5.6(6)** of Volume 10: for `a = i/(i + j)` with `i ≥ 1` coprime to `j`, the
branch `B_q` at every closed point `q` of `𝔾_m` is nonempty. -/
theorem fibreBranch_nonempty {i j : ℕ} (hi : 0 < i) (hcop : Nat.Coprime i j) {g : Polynomial k}
    (hgm : g.Monic) (hgi : Irreducible g) (hgX : g ≠ Polynomial.X) :
    (fibreBranch i j g).Nonempty :=
  closure_nonempty_iff.1 ⟨_, segmentPoint_mem_closure_fibreBranch hi hcop hgm hgi hgX⟩

end Singularity
