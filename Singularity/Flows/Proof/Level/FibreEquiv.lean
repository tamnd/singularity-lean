/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.FibreInvariant
import Singularity.Flows.Proof.Level.AffineChange
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective
import Singularity.Flows.Proof.Large.Graded
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# Homogeneity of the fibre hull expansion

This file is item F20b of the plan for Statement F (issue #1434), part 5b. Let `S` be a power
series model at level `j` over a state frame, and let `D` be fibre hull data of `S` for `π ≠ 0`
(`Singularity.Model.PowerSeriesModel.FibreHullData`) with expansion `ex`. It proves the field
`exists_equiv` of a polydisc hull for `ex`: for every big extension `E` of `P` and every point `z`
of the closed unit polydisc of `E` there is an automorphism `g` of `E`, trivial on the graded ring,
with `g(η(h)) = ex(h)(z)` for all `h`, which keeps the sup norms of the combinations
`∑_s c_s ex(h_s)` when it is applied to the coefficients `c_s`.

## The argument

The series `ex(h)` are bounded on the polydisc of radius `ρ > 1` of the fibre hull data, so they
lie in the wide bounded subring of radius `c` for every `c` with `1 < |c| ≤ ρ`, where the
translation `T(f)(Y) = f(z + Y)` is a ring map (`Singularity.Hull.affineChange`).

* The automorphism. The values `φ(h) = ex(h)(z)` form a `k`-algebra map with
  `|φ(h) - η(h)| ≤ κ |η(h)| < |η(h)|`, so it extends to an automorphism `g` of `E` that is trivial
  on the graded ring (`Singularity.LargeField.exists_algEquiv_comp_eq`).
* The substitution. The translates `T(ex(h))` have the constant terms `g(η(h))`, and their
  nonconstant coefficients are at most `|π| |η(h)|`. By the uniqueness of virtual coordinates
  (`Singularity.Model.PowerSeriesModel.FibreHullData.exists_subst_eq_of_constantCoeff`) they are
  `g(ex(h))(γ)` for an integral family `γ` without constant terms.
* The determinant. Let `Λ` be the linear part of `γ` and `a_h` that of `ex(h)`. Then
  `a_h + δ_h = g(a_h) Λ`, with the linear parts as rows and `|δ_h| ≤ κ |π| |η(h)|`. Pick `c > 1`
  with `κ c^m < 1`, where `m` is the number of variables. The variables are, up to order `2`,
  combinations `∑_s b_s ex(h_s)` with `|b_s| |π| |η(h_s)| ≤ c`, so `1 = ∑_f ∏_l b_(l, f l) det A_f`
  by the multilinearity of the determinant, where `A_f` has the rows `a_(h_(f l))`. Hence some `A_f`
  has `|det A_f| > κ ∏_l |π| |η(h_(f l))|`. For that `f` the perturbation `δ` does not change the
  absolute value of the determinant, so `|det Λ| = 1` and `γ` is a unit polydisc automorphism.
* The sup norms. A unit polydisc automorphism fixing the origin keeps sup norms, and so does the
  translation, so `|∑_s c_s g(ex(h_s))| = |∑_s c_s T(ex(h_s))| = |∑_s c_s ex(h_s)|`.

## Main results

* `Singularity.Model.det_mul_eq_sum`: the determinant of a product `B G` of rectangular matrices
  as a sum over the maps `f` of the products `∏_l B_(l, f l)` times the minors of `G`.
* `Singularity.Model.valuation_det_add_sub_det_le`: a perturbation of the rows of a matrix that is
  small relative to bounds of the rows changes the determinant by little.
* `Singularity.Model.PowerSeriesModel.FibreHullData.map_mem_wideBoundedSubring`: the images of the
  expansion lie in the wide bounded subring of every radius at most `ρ`.
* `Singularity.Model.valuation_coeff_single_affineChange_sub_le`: the linear coefficients of a
  translate `f(z + Y)` differ from those of `f` by at most the bound of the coefficients of `f` of
  degree at least `2`.
* `Singularity.Model.PowerSeriesModel.FibreHullData.valuation_det_eq_one_of_subst`: a substitution
  `γ` carrying the image of the expansion to series with nearly the same linear coefficients has
  a linear part of determinant of absolute value `1`.
* `Singularity.Model.PowerSeriesModel.FibreHullData.exists_subst_map_eq_translateEx`: the
  translates of the expansion are the images under `g` of the expansion composed with a unit
  polydisc automorphism.
* `Singularity.Model.PowerSeriesModel.FibreHullData.unitNorm_sum_map_comp_eq`: `g` keeps the sup
  norms of the combinations of the expansion.
* `Singularity.Model.PowerSeriesModel.FibreHullData.isHomogeneousExpansion`: the expansion of
  fibre hull data satisfies the field `exists_equiv` of a polydisc hull.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

open Polydisc Hull

section Det

variable {R : Type*} [CommRing R] {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]

/-- **The determinant of a product of rectangular matrices.** The determinant of `B G` is the sum
over all maps `f` of `∏_l B_(l, f l)` times the determinant of the rows `f` of `G`. -/
theorem det_mul_eq_sum (B : Matrix m ι R) (G : Matrix ι m R) :
    (B * G).det = ∑ f : m → ι, (∏ l, B l (f l)) * (G.submatrix f id).det := by
  have hrow : B * G = fun l => ∑ s, B l s • G s := by
    ext l a
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hrow]
  refine ((Matrix.detRowAlternating (R := R) (n := m)).toMultilinearMap.map_sum
    fun l s => B l s • G s).trans (Finset.sum_congr rfl fun f _ => ?_)
  exact ((Matrix.detRowAlternating (R := R) (n := m)).toMultilinearMap.map_smul_univ
    (fun l => B l (f l)) fun l => G (f l)).trans (smul_eq_mul _ _)

end Det

section DetBound

variable {Q : Type*} [Field Q] {w : Valuation Q ℝ≥0}

/-- A product of perturbed factors, each perturbation at most `κ ≤ 1` times the bound of its
factor, differs from the product by at most `κ` times the product of the bounds. -/
theorem valuation_prod_add_sub_prod_le {ι : Type*} (s : Finset ι) (x d : ι → Q) (r : ι → ℝ≥0)
    {κ : ℝ≥0} (hκ : κ ≤ 1) (hx : ∀ i, w (x i) ≤ r i) (hd : ∀ i, w (d i) ≤ κ * r i) :
    w (∏ i ∈ s, (x i + d i) - ∏ i ∈ s, x i) ≤ κ * ∏ i ∈ s, r i := by
  classical
  have hxd : ∀ i, w (x i + d i) ≤ r i := fun i =>
    (w.map_add _ _).trans (max_le (hx i) ((hd i).trans (mul_le_of_le_one_left zero_le hκ)))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hP : w (∏ i ∈ s, (x i + d i)) ≤ ∏ i ∈ s, r i := by
      rw [map_prod]
      exact Finset.prod_le_prod fun i _ => hxd i
    have e : (x a + d a) * ∏ i ∈ s, (x i + d i) - x a * ∏ i ∈ s, x i =
        x a * (∏ i ∈ s, (x i + d i) - ∏ i ∈ s, x i) + d a * ∏ i ∈ s, (x i + d i) := by ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc w (x a) * w (∏ i ∈ s, (x i + d i) - ∏ i ∈ s, x i) ≤ r a * (κ * ∏ i ∈ s, r i) :=
            mul_le_mul (hx a) ih zero_le zero_le
        _ = κ * (r a * ∏ i ∈ s, r i) := by ring
    · rw [map_mul]
      calc w (d a) * w (∏ i ∈ s, (x i + d i)) ≤ κ * r a * ∏ i ∈ s, r i :=
            mul_le_mul (hd a) hP zero_le zero_le
        _ = κ * (r a * ∏ i ∈ s, r i) := by ring

/-- **Perturbation of a determinant.** If the rows of `A` are bounded by `r` and those of `Δ` by
`κ r` with `κ ≤ 1`, then `det(A + Δ)` and `det A` differ by at most `κ ∏_a r_a`. -/
theorem valuation_det_add_sub_det_le {m : Type*} [Fintype m] [DecidableEq m] (A Δ : Matrix m m Q)
    (r : m → ℝ≥0) {κ : ℝ≥0} (hκ : κ ≤ 1) (hA : ∀ a b, w (A a b) ≤ r a)
    (hΔ : ∀ a b, w (Δ a b) ≤ κ * r a) :
    w ((A + Δ).det - A.det) ≤ κ * ∏ a, r a := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine w.map_sum_le fun σ _ => ?_
  rw [← smul_sub]
  have h := valuation_prod_add_sub_prod_le (w := w) Finset.univ (fun i => A (σ i) i)
    (fun i => Δ (σ i) i) (fun i => r (σ i)) hκ (fun i => hA _ _) (fun i => hΔ _ _)
  rw [Equiv.prod_comp σ r] at h
  simp only [Matrix.add_apply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]
    exact h
  · rw [hs, Units.neg_smul, one_smul, Valuation.map_neg]
    exact h

end DetBound

section Linear

variable {σ Q : Type*} [Fintype σ] [DecidableEq σ] [Field Q] {w : Valuation Q ℝ≥0}
  (hsc : IsSphericallyComplete w) {c : Q} (hc : 1 < w c) (z : σ → Q) (hz : ∀ i, w (z i) ≤ 1)

/-- **Linear coefficients of a translate.** If the coefficients of degree at least `2` of a series
`f` bounded on the polydisc of radius `|c|` are at most `B`, then the linear coefficients of the
translate `f(z + Y)` differ from those of `f` by at most `B`. -/
theorem valuation_coeff_single_affineChange_sub_le (f : wideBoundedSubring σ w c) {B : ℝ≥0}
    (hB : ∀ μ : σ →₀ ℕ, 2 ≤ μ.degree → w (coeff μ f.1) ≤ B) (m : σ) :
    w (coeff (Finsupp.single m 1) (affineChange hsc hc z 1 hz (fun _ => (map_one w).le) f).1 -
      coeff (Finsupp.single m 1) f.1) ≤ B := by
  -- The linear part `L` of `f` and the rest `f - L`, of order at least `2`.
  let L : wideBoundedSubring σ w c := ⟨C (constantCoeff f.1), isWideBounded_C c _⟩ +
    ∑ k, ⟨C (coeff (Finsupp.single k 1) f.1), isWideBounded_C c _⟩ * ⟨X k, isWideBounded_X c k⟩
  have hL : ((f - L : wideBoundedSubring σ w c) : MvPowerSeries σ Q) =
      f.1 - C (constantCoeff f.1) - ∑ k, coeff (Finsupp.single k 1) f.1 • X k := by
    simp only [L, AddSubgroupClass.coe_sub, MulMemClass.coe_mul,
      AddSubmonoidClass.coe_finsetSum, smul_eq_C_mul, sub_add_eq_sub_sub]
  have hs : ∀ k : σ, Finsupp.single m 1 = Finsupp.single k 1 ↔ m = k := fun k =>
    Finsupp.single_left_inj one_ne_zero
  have hTL : coeff (Finsupp.single m 1)
      (affineChange hsc hc z 1 hz (fun _ => (map_one w).le) L : MvPowerSeries σ Q) =
        coeff (Finsupp.single m 1) f.1 := by
    simp only [L, map_add, map_sum, map_mul, AddMemClass.coe_add, MulMemClass.coe_mul,
      AddSubmonoidClass.coe_finsetSum, affineChange_C, affineChange_X]
    simp [coeff_C, coeff_C_mul, coeff_X, hs]
  have hR : ∀ μ, μ ≠ 0 → w (coeff μ (f - L).1) ≤ B := fun μ hμ => by
    change w (coeff μ ((f - L : wideBoundedSubring σ w c) : MvPowerSeries σ Q)) ≤ B
    rw [hL]
    by_cases h2 : 2 ≤ μ.degree
    · rw [map_sub (coeff μ), map_sub (coeff μ), coeff_C, ite_eq_right hμ, sub_zero,
        map_sum (coeff μ), Finset.sum_eq_zero fun k _ => ?_, sub_zero]
      · exact hB μ h2
      · rw [coeff_smul, coeff_X, ite_eq_right, mul_zero]
        rintro rfl
        simp at h2
    · rw [coeff_of_lt_order ((show (μ.degree : ℕ∞) < 2 by exact_mod_cast not_le.1 h2).trans_le
        (two_le_order_sub_linear f.1)), map_zero]
      exact zero_le
  have e : (affineChange hsc hc z 1 hz (fun _ => (map_one w).le) f : MvPowerSeries σ Q) =
      affineChange hsc hc z 1 hz (fun _ => (map_one w).le) L +
        affineChange hsc hc z 1 hz (fun _ => (map_one w).le) (f - L) := by
    rw [← Subring.coe_add, ← map_add, add_sub_cancel]
  rw [e, map_add, hTL, add_sub_cancel_left]
  exact valuation_coeff_affineChange_le hsc hc z 1 hz (fun _ => (map_one w).le) (f - L) hR _
    (Finsupp.single_ne_zero.2 one_ne_zero)

end Linear

section Equiv

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j s : ℕ} {t : Fin n → K}

namespace PowerSeriesModel

namespace FibreHullData

variable {S : PowerSeriesModel p w η t j} {π : P} (D : S.FibreHullData π)

/-- The images of the expansion in a big extension `E` are bounded on the polydisc of radius `|c|`
for every `c` with `|c| ≤ ρ`. -/
theorem map_mem_wideBoundedSubring (E : BigIsometricExtension k w) {c : E.Q}
    (hcρ : E.val c ≤ D.ρ) (h : S.M) :
    MvPowerSeries.map (E.i : P →+* E.Q) (D.ex h) ∈ wideBoundedSubring (Fin (n - j)) E.val c := by
  rw [mem_wideBoundedSubring, isWideBounded_iff]
  refine ⟨w (η h), fun u => ?_⟩
  rw [coeff_map]
  change E.val c ^ u.degree * E.val (E.i _) ≤ _
  rw [E.val_i, mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hcρ _) zero_le).trans
    (D.valuation_coeff_mul_le h u)

/-- The images of the expansion in `E` as a ring map to the wide bounded subring of radius `|c|`. -/
def wideEx (E : BigIsometricExtension k w) {c : E.Q} (hcρ : E.val c ≤ D.ρ) :
    S.M →+* wideBoundedSubring (Fin (n - j)) E.val c :=
  (((mapAlgHom E.i).comp D.ex).toRingHom).codRestrict _ fun h =>
    D.map_mem_wideBoundedSubring E hcρ h

theorem coe_wideEx (E : BigIsometricExtension k w) {c : E.Q} (hcρ : E.val c ≤ D.ρ) (h : S.M) :
    (D.wideEx E hcρ h : MvPowerSeries (Fin (n - j)) E.Q) =
      MvPowerSeries.map (E.i : P →+* E.Q) (D.ex h) :=
  rfl

/-- The translates `ex(h)(z + Y)` of the expansion, a `k`-algebra map. -/
def translateEx (E : BigIsometricExtension k w) {c : E.Q} (hc : 1 < E.val c)
    (hcρ : E.val c ≤ D.ρ) (z : Fin (n - j) → E.Q) (hz : ∀ l, E.val (z l) ≤ 1) :
    S.M →ₐ[k] MvPowerSeries (Fin (n - j)) E.Q where
  toRingHom := (wideBoundedSubring (Fin (n - j)) E.val c).subtype.comp
    ((affineChange E.isLarge.isSphericallyComplete hc z 1 hz fun _ => (map_one E.val).le).comp
      (D.wideEx E hcρ))
  commutes' x := by
    have e : D.wideEx E hcρ (algebraMap k S.M x) =
        ⟨C (algebraMap k E.Q x), isWideBounded_C c _⟩ := by
      refine Subtype.ext ?_
      rw [coe_wideEx, AlgHom.commutes, MvPowerSeries.algebraMap_apply, map_C]
      exact congrArg C (E.i.commutes x)
    change ((affineChange E.isLarge.isSphericallyComplete hc z 1 hz
        (fun _ => (map_one E.val).le)) (D.wideEx E hcρ (algebraMap k S.M x)) :
      MvPowerSeries (Fin (n - j)) E.Q) = _
    rw [e, affineChange_C, MvPowerSeries.algebraMap_apply]

theorem translateEx_apply (E : BigIsometricExtension k w) {c : E.Q} (hc : 1 < E.val c)
    (hcρ : E.val c ≤ D.ρ) (z : Fin (n - j) → E.Q) (hz : ∀ l, E.val (z l) ≤ 1) (h : S.M) :
    D.translateEx E hc hcρ z hz h = (affineChange E.isLarge.isSphericallyComplete hc z 1 hz
      (fun _ => (map_one E.val).le) (D.wideEx E hcρ h) : MvPowerSeries (Fin (n - j)) E.Q) :=
  rfl

/-- **The linear part of a substitution is invertible.** Let `ι, φ : P → Q` be isometric
embeddings, and let `γ` be a family without constant terms such that the linear coefficients of
`Ψ'(h) = φ(ex(h))(γ)` differ from those of `ι(ex(h))` by at most `κ |π| |η(h)|`. Then the linear
part of `γ` has determinant of absolute value `1`. -/
theorem valuation_det_eq_one_of_subst {Q : Type u} [Field Q] {w' : Valuation Q ℝ≥0}
    (ι φ : P →+* Q) (hι : ∀ x, w' (ι x) = w x) (hφ : ∀ x, w' (φ x) = w x)
    {γ : Fin (n - j) → MvPowerSeries (Fin (n - j)) Q} (hγ0 : ∀ l, constantCoeff (γ l) = 0)
    (Ψ' : S.M → MvPowerSeries (Fin (n - j)) Q)
    (hγ : ∀ h, subst γ (MvPowerSeries.map φ (D.ex h)) = Ψ' h)
    (hΨ : ∀ h m, w' (coeff (Finsupp.single m 1) (Ψ' h) - ι (coeff (Finsupp.single m 1) (D.ex h))) ≤
      D.κ * (w π * w (η h))) :
    w' (Matrix.of fun a b => coeff (Finsupp.single b 1) (γ a)).det = 1 := by
  classical
  -- A radius `c > 1` with `κ c^N < 1`.
  obtain ⟨c, hc1, hcκ⟩ : ∃ c : ℝ≥0, 1 < c ∧ D.κ * c ^ (n - j) < 1 := by
    have hs : {x : ℝ≥0 | D.κ * x ^ (n - j) < 1} ∈ nhds (1 : ℝ≥0) :=
      (continuous_const.mul (continuous_pow (n - j))).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simpa using D.κ_lt_one))
    obtain ⟨u, hu1, hu⟩ := exists_Ico_subset_of_mem_nhds hs ⟨2, one_lt_two⟩
    obtain ⟨c, hc1, hcu⟩ := exists_between hu1
    exact ⟨c, hc1, hu ⟨hc1.le, hcu⟩⟩
  -- The variables as combinations of the expansion up to order `2`.
  choose r b hh hb hord using fun l => D.exists_sum_ex c hc1 l
  let A : Matrix (Σ l, Fin (r l)) (Fin (n - j)) P := fun i m =>
    coeff (Finsupp.single m 1) (D.ex (hh i.1 i.2))
  let Bm : Matrix (Fin (n - j)) (Σ l, Fin (r l)) P := fun l i => if i.1 = l then b i.1 i.2 else 0
  have hBA : Bm * A = 1 := by
    ext l m
    have h0 : coeff (Finsupp.single m 1) (∑ s, b l s • D.ex (hh l s) - X l) = 0 :=
      coeff_of_lt_order ((show ((Finsupp.single m (1 : ℕ)).degree : ℕ∞) < 2 by simp).trans_le
        (hord l))
    rw [map_sub, map_sum, sub_eq_zero, coeff_X] at h0
    simp only [coeff_smul] at h0
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single l
      (fun l' _ hl' => Finset.sum_eq_zero fun s _ => by simp [Bm, hl']) (by simp)]
    simp only [Bm, A, ite_true]
    rw [h0, Matrix.one_apply]
    simp [Finsupp.single_left_inj one_ne_zero, eq_comm]
  have hsum := det_mul_eq_sum Bm A
  rw [hBA, Matrix.det_one] at hsum
  -- Some minor `A_f` has a large determinant.
  let rr : (Σ l, Fin (r l)) → ℝ≥0 := fun i => w π * w (η (hh i.1 i.2))
  obtain ⟨f, hf⟩ : ∃ f : Fin (n - j) → Σ l, Fin (r l),
      D.κ * ∏ l, rr (f l) < w (A.submatrix f id).det := by
    by_contra hcon
    push Not at hcon
    have hle : ∀ f : Fin (n - j) → Σ l, Fin (r l),
        w ((∏ l, Bm l (f l)) * (A.submatrix f id).det) ≤ D.κ * c ^ (n - j) := fun f => by
      have hB : ∀ l, w (Bm l (f l)) * rr (f l) ≤ c := fun l => by
        by_cases hfl : (f l).1 = l
        · simp only [Bm, ite_eq_left hfl]
          exact hb _ _
        · simp only [Bm, ite_eq_right hfl, map_zero, zero_mul]
          exact zero_le
      rw [map_mul, map_prod]
      calc (∏ l, w (Bm l (f l))) * w (A.submatrix f id).det
          ≤ (∏ l, w (Bm l (f l))) * (D.κ * ∏ l, rr (f l)) :=
            mul_le_mul_of_nonneg_left (hcon f) zero_le
        _ = D.κ * ∏ l, (w (Bm l (f l)) * rr (f l)) := by
            rw [mul_left_comm, ← Finset.prod_mul_distrib]
        _ ≤ D.κ * ∏ _l : Fin (n - j), c :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun l _ => hB l) zero_le
        _ = D.κ * c ^ (n - j) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 := w.map_sum_le (s := Finset.univ) fun f _ => hle f
    rw [← hsum, map_one] at h1
    exact lt_irrefl _ (h1.trans_lt hcκ)
  -- The linear part of `Ψ'` on the rows `f` is `φ(A_f) Λ` and is close to `ι(A_f)`.
  let G : Matrix (Fin (n - j)) (Fin (n - j)) Q := fun l m =>
    coeff (Finsupp.single m 1) (Ψ' (hh (f l).1 (f l).2))
  have hG : G = φ.mapMatrix (A.submatrix f id) *
      Matrix.of fun a b => coeff (Finsupp.single b 1) (γ a) := by
    ext l m
    simp only [G, ← hγ, coeff_single_subst hγ0, Matrix.mul_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, A, coeff_map, Matrix.of_apply]
    rfl
  have hGA : w' (G.det - (ι.mapMatrix (A.submatrix f id)).det) ≤ D.κ * ∏ l, rr (f l) := by
    have h := valuation_det_add_sub_det_le (w := w') (ι.mapMatrix (A.submatrix f id))
      (G - ι.mapMatrix (A.submatrix f id)) (fun l => rr (f l)) D.κ_lt_one.le (fun a b => ?_)
      (fun a b => ?_)
    · rwa [add_sub_cancel] at h
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, hι]
      exact D.valuation_coeff_le_pi _ _ (Finsupp.single_ne_zero.2 one_ne_zero)
    · exact hΨ _ _
  have hdet : ∀ ψ : P →+* Q, (∀ x, w' (ψ x) = w x) →
      w' (ψ.mapMatrix (A.submatrix f id)).det = w (A.submatrix f id).det := fun ψ hψ => by
    rw [← RingHom.map_det, hψ]
  have hGdet : w' G.det = w (A.submatrix f id).det := by
    rw [← hdet ι hι]
    exact Valuation.map_eq_of_sub_lt _ (hGA.trans_lt (by rw [hdet ι hι]; exact hf))
  rw [hG, Matrix.det_mul, map_mul, hdet φ hφ] at hGdet
  exact mul_left_cancel₀ (lt_of_le_of_lt zero_le hf).ne' (hGdet.trans (mul_one _).symm)

variable [Fact p.Prime] [CharP K p]

/-- **Translates of the expansion are substitutions into its image.** Let `E` be a big extension,
`1 < |c| ≤ ρ`, `z` a point of the closed unit polydisc of `E`, and `g` an automorphism of `E`
trivial on the graded ring with `g(η(h)) = ex(h)(z)`. Then the translates `ex(h)(z + Y)` are the
series `g(ex(h))(γ)` for a unit polydisc automorphism `γ` fixing the origin. -/
theorem exists_subst_map_eq_translateEx [CharP P p] (hS : StateFrame k p v t s) (hπ : π ≠ 0)
    (E : BigIsometricExtension k w) {c : E.Q} (hc : 1 < E.val c) (hcρ : E.val c ≤ D.ρ)
    (z : Fin (n - j) → E.Q) (hz : ∀ l, E.val (z l) ≤ 1) (g : E.Q ≃ₐ[k] E.Q)
    (hg : IsTrivialOnGraded E.val g)
    (hgz : ∀ h : S.M,
      HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (D.ex h)) (g (E.i (η h)))) :
    ∃ γ : Fin (n - j) → MvPowerSeries (Fin (n - j)) E.Q, IsUnitPolydiscAutomorphism E.val γ ∧
      (∀ l, constantCoeff (γ l) = 0) ∧ ∀ h,
        subst γ (MvPowerSeries.map ((g.toAlgHom.comp E.i : P →ₐ[k] E.Q) : P →+* E.Q) (D.ex h)) =
          D.translateEx E hc hcρ z hz h := by
  have : CharP E.Q p := charP_of_injective_ringHom (E.i : P →+* E.Q).injective p
  have hsc := E.isLarge.isSphericallyComplete
  have hgi : ∀ x, E.val ((g.toAlgHom.comp E.i) x) = w x := fun x => by
    change E.val (g (E.i x)) = w x
    rw [hg.valuation_eq, E.val_i]
  have hT0 : ∀ h, constantCoeff (D.translateEx E hc hcρ z hz h) = (g.toAlgHom.comp E.i) (η h) :=
    fun h => (hasValueAt_constantCoeff_affineChange hsc hc z 1 hz (fun _ => (map_one E.val).le)
      (D.wideEx E hcρ h)).unique
      (hgz h)
  have hcoeff : ∀ (h : S.M) μ, E.val (coeff μ (D.wideEx E hcρ h).1) = w (coeff μ (D.ex h)) :=
    fun h μ => by
      rw [coe_wideEx, coeff_map]
      exact E.val_i _
  have hTρ : ∀ h u, u ≠ 0 → E.val (coeff u (D.translateEx E hc hcρ z hz h)) ≤ w π * w (η h) :=
    fun h u hu => valuation_coeff_affineChange_le hsc hc z 1 hz (fun _ => (map_one E.val).le)
      (D.wideEx E hcρ h)
      (fun μ hμ => by rw [hcoeff]; exact D.valuation_coeff_le_pi h μ hμ) u hu
  have hTb : ∀ h : S.M, (h : K) ∈ baseField k t j →
      D.translateEx E hc hcρ z hz h = C ((g.toAlgHom.comp E.i) (η h)) := fun h hh => by
    have e : D.wideEx E hcρ h = ⟨C (E.i (η h)), isWideBounded_C c _⟩ :=
      Subtype.ext (by rw [coe_wideEx, D.ex_of_mem h hh, map_C]; rfl)
    have h1 : D.translateEx E hc hcρ z hz h = C (E.i (η h)) := by
      rw [translateEx_apply, e, affineChange_C]
    rw [h1, ← hT0 h, h1, constantCoeff_C]
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := D.exists_subst_eq_of_constantCoeff hS hπ (g.toAlgHom.comp E.i) hgi
    (D.translateEx E hc hcρ z hz) hT0 hTρ hTb
  refine ⟨γ, ⟨hγ1, fun l => by rw [hγ0, map_zero]; exact zero_lt_one, ?_⟩, hγ0, hγ⟩
  refine D.valuation_det_eq_one_of_subst (E.i : P →+* E.Q) _ E.val_i hgi hγ0 _ hγ fun h m => ?_
  have h1 := valuation_coeff_single_affineChange_sub_le hsc hc z hz (D.wideEx E hcρ h)
    (B := D.κ * w π * w (η h)) (fun μ hμ => by
      rw [hcoeff]; exact D.valuation_coeff_le_of_two_le h μ hμ) m
  rw [mul_assoc] at h1
  exact h1

/-- **The automorphism keeps sup norms.** Under the hypotheses of
`Singularity.Model.PowerSeriesModel.FibreHullData.exists_subst_map_eq_translateEx`, the sup norm of
a combination `∑_s c_s g(ex(h_s))` on the closed unit polydisc is that of `∑_s c_s ex(h_s)`. -/
theorem unitNorm_sum_map_comp_eq [CharP P p] (hS : StateFrame k p v t s) (hπ : π ≠ 0)
    (E : BigIsometricExtension k w) (z : Fin (n - j) → E.Q) (hz : ∀ l, E.val (z l) ≤ 1)
    (g : E.Q ≃ₐ[k] E.Q) (hg : IsTrivialOnGraded E.val g)
    (hgz : ∀ h : S.M,
      HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (D.ex h)) (g (E.i (η h))))
    {r : ℕ} (c : Fin r → E.Q) (h : Fin r → S.M) :
    unitNorm E.val (∑ s, c s •
        MvPowerSeries.map ((g.toAlgHom.comp E.i : P →ₐ[k] E.Q) : P →+* E.Q) (D.ex (h s))) =
      unitNorm E.val (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (D.ex (h s))) := by
  have hsc := E.isLarge.isSphericallyComplete
  obtain ⟨c₀, hc₀⟩ := E.isLarge.surjective D.ρ
  have hc : 1 < E.val c₀ := hc₀ ▸ D.one_lt_ρ
  have hcρ : E.val c₀ ≤ D.ρ := hc₀.le
  obtain ⟨γ, hγ, hγ0, hγs⟩ := D.exists_subst_map_eq_translateEx hS hπ E hc hcρ z hz g hg hgz
  let W : wideBoundedSubring (Fin (n - j)) E.val c₀ :=
    ∑ s, ⟨C (c s), isWideBounded_C c₀ (c s)⟩ * D.wideEx E hcρ (h s)
  have hW : (W : MvPowerSeries (Fin (n - j)) E.Q) =
      ∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (D.ex (h s)) := by
    simp only [W, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, coe_wideEx, smul_eq_C_mul]
  have hTW : (affineChange hsc hc z 1 hz (fun _ => (map_one E.val).le) W :
      MvPowerSeries (Fin (n - j)) E.Q) = ∑ s, c s • D.translateEx E hc hcρ z hz (h s) := by
    simp only [W, map_sum, map_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
      affineChange_C, translateEx_apply, smul_eq_C_mul]
  have hsub : ∑ s, c s • D.translateEx E hc hcρ z hz (h s) = subst γ (∑ s, c s •
      MvPowerSeries.map ((g.toAlgHom.comp E.i : P →ₐ[k] E.Q) : P →+* E.Q) (D.ex (h s))) := by
    rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero hγ0), map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, substAlgHom_apply, hγs]
  have hb : IsUnitBounded E.val (∑ s, c s •
      MvPowerSeries.map ((g.toAlgHom.comp E.i : P →ₐ[k] E.Q) : P →+* E.Q) (D.ex (h s))) := by
    refine isUnitBounded_of_le (C := ∑ s, E.val (c s) * w (η (h s))) fun u => ?_
    rw [map_sum]
    refine E.val.map_sum_le fun s _ => ?_
    rw [coeff_smul, coeff_map, map_mul]
    change E.val (c s) * E.val (g (E.i _)) ≤ _
    rw [hg.valuation_eq, E.val_i]
    exact (mul_le_mul_of_nonneg_left (D.valuation_coeff_ex_le _ u) zero_le).trans
      (Finset.single_le_sum (f := fun s => E.val (c s) * w (η (h s))) (fun _ _ => zero_le)
        (Finset.mem_univ s))
  rw [← unitNorm_subst_of_isOpenSurjective E.isLarge (hγ.isOpenSurjective hsc hγ0) hγ.1 hγ0 hb,
    ← hsub, ← hTW, unitNorm_affineChange hsc hc z 1 hz (fun _ => (map_one E.val).le) E.isLarge
      (fun _ => map_one _) W, hW]

/-- **Homogeneity of the fibre hull expansion** (item F20b, part 5b). Over a state frame, the
expansion of fibre hull data for `π ≠ 0` satisfies the field `exists_equiv` of a polydisc hull:
for every point `z` of the closed unit polydisc of a big extension there is an automorphism `g`
trivial on the graded ring with `g(η(h)) = ex(h)(z)`, which keeps the sup norms of the
combinations of the series `ex(h)`. -/
theorem isHomogeneousExpansion [CharP P p] (hS : StateFrame k p v t s) (hπ : π ≠ 0) :
    IsHomogeneousExpansion w η D.ex := by
  intro E z hz
  have : CharP E.Q p := charP_of_injective_ringHom (E.i : P →+* E.Q).injective p
  have hsc := E.isLarge.isSphericallyComplete
  obtain ⟨c₀, hc₀⟩ := E.isLarge.surjective D.ρ
  have hc : 1 < E.val c₀ := hc₀ ▸ D.one_lt_ρ
  have hcρ : E.val c₀ ≤ D.ρ := hc₀.le
  -- The values `φ(h) = ex(h)(z)`, a `k`-algebra map.
  let φ : S.M →ₐ[k] E.Q :=
    { toRingHom := (constantCoeff (σ := Fin (n - j)) (R := E.Q)).comp
        (D.translateEx E hc hcρ z hz : S.M →+* MvPowerSeries (Fin (n - j)) E.Q)
      commutes' := fun x => by
        change constantCoeff (D.translateEx E hc hcρ z hz (algebraMap k S.M x)) = _
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, constantCoeff_C] }
  have hφz : ∀ h : S.M,
      HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (D.ex h)) (φ h) := fun h =>
    hasValueAt_constantCoeff_affineChange hsc hc z 1 hz (fun _ => (map_one E.val).le)
      (D.wideEx E hcρ h)
  -- `|φ(h) - η(h)| ≤ κ |η(h)|`.
  have hφη : ∀ h : S.M, E.val (φ h - E.i (η h)) ≤ D.κ * w (η h) := fun h => by
    let F : wideBoundedSubring (Fin (n - j)) E.val c₀ :=
      D.wideEx E hcρ h - ⟨C (E.i (η h)), isWideBounded_C c₀ _⟩
    have hF := hasValueAt_constantCoeff_affineChange hsc hc z 1 hz
      (fun _ => (map_one E.val).le) F
    have e : constantCoeff (affineChange hsc hc z 1 hz (fun _ => (map_one E.val).le) F).1 =
        φ h - E.i (η h) := by
      simp only [F, map_sub, AddSubgroupClass.coe_sub, affineChange_C, constantCoeff_C]
      rfl
    rw [e] at hF
    refine valuation_le_of_hasValueAt hz hF fun J => ?_
    simp only [F, AddSubgroupClass.coe_sub, coe_wideEx, map_sub, coeff_map, coeff_C]
    split_ifs with hJ
    · subst hJ
      rw [coeff_zero_eq_constantCoeff_apply, D.constantCoeff_ex]
      exact le_of_eq_of_le ((congrArg E.val (sub_eq_zero.2 rfl)).trans (map_zero E.val)) zero_le
    · rw [sub_zero]
      change E.val (E.i _) ≤ _
      rw [E.val_i]
      exact D.valuation_coeff_le h J hJ
  obtain ⟨g, hg, hgφ⟩ := LargeField.exists_algEquiv_comp_eq E.isLarge
    ((E.i.comp η).comp S.M.val) φ fun x hx => by
      have hη : w (η x) ≠ 0 := (Valuation.ne_zero_iff w).2 ((map_ne_zero η).2 fun h0 =>
        hx (Subtype.ext h0))
      change E.val (φ x - E.i (η x)) < E.val (E.i (η x))
      rw [E.val_i]
      calc E.val (φ x - E.i (η x)) ≤ D.κ * w (η x) := hφη x
        _ < 1 * w (η x) := mul_lt_mul_of_pos_right D.κ_lt_one (pos_iff_ne_zero.2 hη)
        _ = w (η x) := one_mul _
  have hg' : IsTrivialOnGraded E.val g := hg
  have hgz : ∀ h : S.M,
      HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (D.ex h)) (g (E.i (η h))) :=
    fun h => (hgφ h).symm ▸ hφz h
  refine ⟨g, hg', hgz, fun r c h => ?_⟩
  rw [← D.unitNorm_sum_map_comp_eq hS hπ E z hz g hg' hgz (fun s => g (c s)) h]
  exact unitNorm_sum_map_comp g hg'.valuation_eq _ _ (fun _ => rfl) c _

end FibreHullData

end PowerSeriesModel

end Equiv

end Model

end Singularity
