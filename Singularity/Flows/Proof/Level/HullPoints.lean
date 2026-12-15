/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Hull
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Large.Graded

/-!
# Points of the closed unit polydisc for a strict expansion

This file is part of item F20b of the plan for Statement F (issue #1434). Let
`ex : M → P[[X_0, ..., X_{m-1}]]` be a strict expansion of `η` (`Singularity.Hull.IsStrictExpansion`):
every `ex(h)` is restricted on the closed unit polydisc, its constant term is `η(h)`, and for
`h ≠ 0` every other coefficient is smaller than `|η(h)|`. Every polydisc hull gives one
(`Singularity.Hull.PolydiscHull.isStrictExpansion`). For a big extension `E` of `P` and a point `z`
of the closed unit polydisc of `E`, the values `ex(h)(z)` are `g(η(h))` for a `k`-automorphism `g`
of `E` that is trivial on the graded ring. These are the first two parts of the field
`exists_equiv` of a polydisc hull.

## Main results

* `Singularity.Polydisc.exists_hasValueAt_of_tendsToZero`: a series whose coefficients tend to `0`
  has a value at every point of the closed unit polydisc of a spherically complete field.
* `Singularity.Polydisc.HasValueAt.mul_of_tendsToZero`: for such series the value of a product at
  a point of the closed unit polydisc is the product of the values.
* `Singularity.Polydisc.TendsToZero.exists_lt_forall_le`: a family tending to `0` whose terms off
  one index are below `c > 0` is bounded off that index by some `c' < c`.
* `Singularity.Hull.IsStrictExpansion.valueHom`: the evaluation `h ↦ ex(h)(z)`, a `k`-algebra map.
* `Singularity.Hull.IsStrictExpansion.valuation_valueHom_sub_lt`: `|ex(h)(z) - η(h)| < |η(h)|` for
  `h ≠ 0`.
* `Singularity.Hull.IsStrictExpansion.exists_algEquiv_hasValueAt`: the automorphism `g`.

## The argument

The coefficients of `ex(h)` tend to `0` and `|z^u| ≤ 1`, so the terms `a_u z^u` tend to `0` and
have a sum in the spherically complete field `E`. For products, the double family
`(a_u z^u)(b_v z^v)` tends to `0` as well, since both coefficient families are bounded, and
summing it first over `v` and then along the antidiagonals `u + v = const` gives the product
rule. So `h ↦ ex(h)(z)` is a `k`-algebra map `φ`. For `h ≠ 0` only finitely many coefficients of
`ex(h)` are at least `|η(h)| / 2`, and the nonconstant ones among them are below `|η(h)|`, so a
single `c' < |η(h)|` bounds every nonconstant coefficient. Then `|φ(h) - η(h)| ≤ c'`. The
extension theorem for embeddings close to `η` in a large valued field
(`Singularity.LargeField.exists_algEquiv_comp_eq`) gives `g` with `g ∘ η = φ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

section Closed

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- The coefficients of a series that is restricted on the closed unit polydisc tend to `0`. -/
theorem IsUnitRestricted.tendsToZero_coeff {f : MvPowerSeries σ P} (hf : IsUnitRestricted w f) :
    TendsToZero w fun u => coeff u f := fun ε hε =>
  (hf ε (by exact_mod_cast hε)).subset fun u hu => by
    have hu : ε ≤ w (coeff u f) := hu
    show (ε : ℝ) ≤ gaussTerm _ 1 f u
    rw [gaussTerm_one]
    exact_mod_cast hu

/-- Coefficients tending to `0` still tend to `0` after an isometric embedding of the field. -/
theorem TendsToZero.coeff_map {Q : Type*} [Field Q] {w' : Valuation Q ℝ≥0} (φ : P →+* Q)
    (hφ : ∀ x, w' (φ x) = w x) {f : MvPowerSeries σ P} (hf : TendsToZero w fun u => coeff u f) :
    TendsToZero w' fun u => coeff u (MvPowerSeries.map φ f) := fun ε hε =>
  (hf ε hε).subset fun u hu => by
    have hu : ε ≤ w' (coeff u (MvPowerSeries.map φ f)) := hu
    rw [MvPowerSeries.coeff_map, hφ] at hu
    exact hu

/-- A family tending to `0` is bounded by a positive constant. -/
theorem TendsToZero.exists_le {ι : Type*} {g : ι → P} (hg : TendsToZero w g) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ i, w (g i) ≤ C := by
  classical
  let S := (hg 1 one_pos).toFinset
  refine ⟨max 1 (S.sup fun i => w (g i)), lt_of_lt_of_le one_pos (le_max_left _ _), fun i => ?_⟩
  by_cases hi : i ∈ S
  · exact le_max_of_le_right (Finset.le_sup (f := fun i => w (g i)) hi)
  · refine le_max_of_le_left ?_
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hi
    exact hi.le

/-- A family tending to `0` whose terms off the index `i₀` are all below `c > 0` is bounded off
`i₀` by a single `c' < c`: only finitely many terms reach `c / 2`. -/
theorem TendsToZero.exists_lt_forall_le {ι : Type*} {g : ι → P} (hg : TendsToZero w g) (i₀ : ι)
    {c : ℝ≥0} (hc : 0 < c) (h : ∀ i, i ≠ i₀ → w (g i) < c) :
    ∃ c' < c, ∀ i, i ≠ i₀ → w (g i) ≤ c' := by
  classical
  let S := (hg (c / 2) (half_pos hc)).toFinset.erase i₀
  refine ⟨max (c / 2) (S.sup fun i => w (g i)), max_lt (half_lt_self hc) ?_, fun i hi => ?_⟩
  · exact (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hc)).2 fun i hiS =>
      h i (Finset.ne_of_mem_erase hiS)
  · by_cases hiS : i ∈ S
    · exact le_max_of_le_right (Finset.le_sup (f := fun i => w (g i)) hiS)
    · refine le_max_of_le_left ?_
      simp only [S, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and,
        not_le] at hiS
      exact (hiS hi).le

/-- At a point of the closed unit polydisc the terms `a_u z^u` of a series whose coefficients
tend to `0` tend to `0`. -/
theorem TendsToZero.terms_of_le_one {f : MvPowerSeries σ P}
    (hf : TendsToZero w fun u => coeff u f) {z : σ → P} (hz : ∀ i, w (z i) ≤ 1) :
    TendsToZero w fun u => coeff u f * pointMonomial z u :=
  hf.mono fun u => by
    show w (coeff u f * pointMonomial z u) ≤ w (coeff u f)
    rw [map_mul]
    exact mul_le_of_le_one_right' ((valuation_pointMonomial_le hz u).trans_eq (one_pow _))

/-- **Values on the closed polydisc.** Over a spherically complete field a series whose
coefficients tend to `0` has a value at every point of the closed unit polydisc. -/
theorem exists_hasValueAt_of_tendsToZero (hsc : IsSphericallyComplete w) {f : MvPowerSeries σ P}
    (hf : TendsToZero w fun u => coeff u f) {z : σ → P} (hz : ∀ i, w (z i) ≤ 1) :
    ∃ y, HasValueAt w z f y := by
  obtain ⟨y, hy⟩ := (hf.terms_of_le_one hz).exists_hasValuedSum hsc
  exact ⟨y, hasValueAt_iff_hasValuedSum.2 hy⟩

/-- **Products on the closed polydisc.** For series whose coefficients tend to `0`, the value of
a product at a point of the closed unit polydisc of a spherically complete field is the product of
the values. -/
theorem HasValueAt.mul_of_tendsToZero (hsc : IsSphericallyComplete w) {f g : MvPowerSeries σ P}
    (hf : TendsToZero w fun u => coeff u f) (hg : TendsToZero w fun u => coeff u g) {z : σ → P}
    (hz : ∀ i, w (z i) ≤ 1) {y y' : P} (hfy : HasValueAt w z f y) (hgy : HasValueAt w z g y') :
    HasValueAt w z (f * g) (y * y') := by
  classical
  obtain ⟨C, hC0, hC⟩ := hf.exists_le
  obtain ⟨C', hC'0, hC'⟩ := hg.exists_le
  have hm : ∀ u, w (pointMonomial z u) ≤ 1 := fun u =>
    (valuation_pointMonomial_le hz u).trans_eq (one_pow _)
  -- The products of a term of `f` with a term of `g`.
  let t : (σ →₀ ℕ) × (σ →₀ ℕ) → P := fun x =>
    (coeff x.1 f * pointMonomial z x.1) * (coeff x.2 g * pointMonomial z x.2)
  have ht : TendsToZero w t := by
    intro ε hε
    refine ((hf (ε / C') (div_pos hε hC'0)).prod (hg (ε / C) (div_pos hε hC0))).subset
      fun x hx => ?_
    have hx : ε ≤ w (coeff x.1 f) * w (coeff x.2 g) := by
      refine (show ε ≤ w (t x) from hx).trans ?_
      simp only [t, map_mul]
      calc w (coeff x.1 f) * w (pointMonomial z x.1) * (w (coeff x.2 g) * w (pointMonomial z x.2))
          ≤ w (coeff x.1 f) * 1 * (w (coeff x.2 g) * 1) := by gcongr <;> exact hm _
        _ = w (coeff x.1 f) * w (coeff x.2 g) := by ring
    refine Set.mem_prod.2 ⟨?_, ?_⟩
    · show ε / C' ≤ w (coeff x.1 f)
      by_contra hlt
      refine not_lt.2 hx ?_
      calc w (coeff x.1 f) * w (coeff x.2 g) ≤ C' * w (coeff x.1 f) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hC' x.2) zero_le
        _ < C' * (ε / C') := mul_lt_mul_of_pos_left (not_le.1 hlt) hC'0
        _ = ε := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hC'0.ne']
    · show ε / C ≤ w (coeff x.2 g)
      by_contra hlt
      refine not_lt.2 hx ?_
      calc w (coeff x.1 f) * w (coeff x.2 g) ≤ C * w (coeff x.2 g) :=
            mul_le_mul_of_nonneg_right (hC x.1) zero_le
        _ < C * (ε / C) := mul_lt_mul_of_pos_left (not_le.1 hlt) hC0
        _ = ε := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hC0.ne']
  obtain ⟨Y, hY⟩ := ht.exists_hasValuedSum hsc
  -- Summing over the second index first gives `y * y'`.
  have hrow : HasValuedSum w (fun u => coeff u f * pointMonomial z u * y') Y :=
    hY.prod_fst ht fun u => (hasValueAt_iff_hasValuedSum.1 hgy).mul_left _
  obtain rfl : Y = y * y' := hrow.unique ((hasValueAt_iff_hasValuedSum.1 hfy).mul_right y')
  -- Summing along the antidiagonals gives the value of `f * g`.
  refine hasValueAt_iff_hasValuedSum.2 (hY.fibres ht (fun x => x.1 + x.2) fun u => ?_)
  have hsupp : ∀ x ∉ Finset.HasAntidiagonal.antidiagonal u,
      (if x.1 + x.2 = u then t x else 0) = 0 :=
    fun x hx => ite_eq_right (by rwa [Finset.HasAntidiagonal.mem_antidiagonal] at hx)
  have e : coeff u (f * g) * pointMonomial z u =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal u, (if x.1 + x.2 = u then t x else 0) := by
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [ite_eq_left hx, ← hx, pointMonomial_add]
    simp only [t]
    ring
  rw [e]
  exact hasValuedSum_of_support_subset _ hsupp

end Closed

end Polydisc

namespace Hull

open Polydisc

section Strict

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]

/-- The map `ex : M → P[[X_0, ..., X_{m-1}]]` is a strict expansion of `η` for the absolute value
`w`: every `ex(h)` is restricted on the closed unit polydisc, its constant term is `η(h)`, and for
`h ≠ 0` every other coefficient of `ex(h)` has absolute value less than `|η(h)|`. -/
structure IsStrictExpansion (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) {M : IntermediateField k K}
    {m : ℕ} (ex : M →ₐ[k] MvPowerSeries (Fin m) P) : Prop where
  /-- Every `ex(h)` is restricted on the closed unit polydisc. -/
  isUnitRestricted : ∀ h, IsUnitRestricted w (ex h)
  /-- The constant term of `ex(h)` is `η(h)`. -/
  constantCoeff_eq : ∀ h, constantCoeff (ex h) = η h
  /-- For `h ≠ 0` the nonconstant coefficients of `ex(h)` are smaller than `|η(h)|`. -/
  valuation_coeff_lt : ∀ h : M, h ≠ 0 → ∀ u, u ≠ 0 → w (coeff u (ex h)) < w (η h)

variable {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}

/-- The expansion of a polydisc hull is strict. -/
theorem PolydiscHull.isStrictExpansion {B₀ : IntermediateField k K}
    (H : PolydiscHull w η M B₀ m) : IsStrictExpansion w η H.ex :=
  ⟨H.isUnitRestricted, H.constantCoeff_ex, H.valuation_coeff_lt⟩

namespace IsStrictExpansion

variable {ex : M →ₐ[k] MvPowerSeries (Fin m) P} (hE : IsStrictExpansion w η ex)
  (E : BigIsometricExtension k w) {z : Fin m → E.Q} (hz : ∀ l, E.val (z l) ≤ 1)

include hE

/-- The coefficients of the image of `ex(h)` in a big extension tend to `0`. -/
theorem tendsToZero_coeff_map (h : M) :
    TendsToZero E.val fun u => coeff u (MvPowerSeries.map (E.i : P →+* E.Q) (ex h)) :=
  (hE.isUnitRestricted h).tendsToZero_coeff.coeff_map _ fun x => E.val_i x

include hz

/-- The image of `ex(h)` in a big extension has a value at every point `z` of the closed unit
polydisc. -/
theorem hasValueAt_valueAt (h : M) :
    HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (ex h))
      (valueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (ex h))) := by
  obtain ⟨y, hy⟩ := exists_hasValueAt_of_tendsToZero E.isLarge.isSphericallyComplete
    (hE.tendsToZero_coeff_map E h) hz
  rwa [hy.valueAt_eq]

/-- The evaluation `h ↦ ex(h)(z)` at a point `z` of the closed unit polydisc of a big extension,
a `k`-algebra map `M → E`. -/
def valueHom : M →ₐ[k] E.Q where
  toFun h := valueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (ex h))
  map_one' := by simpa using (hasValueAt_C (w := E.val) z (1 : E.Q)).valueAt_eq
  map_mul' x y := by
    simp only [map_mul]
    exact (HasValueAt.mul_of_tendsToZero E.isLarge.isSphericallyComplete
      (hE.tendsToZero_coeff_map E x) (hE.tendsToZero_coeff_map E y) hz
      (hE.hasValueAt_valueAt E hz x) (hE.hasValueAt_valueAt E hz y)).valueAt_eq
  map_zero' := by simpa using (hasValueAt_C (w := E.val) z (0 : E.Q)).valueAt_eq
  map_add' x y := by
    simp only [map_add]
    exact ((hE.hasValueAt_valueAt E hz x).add (hE.hasValueAt_valueAt E hz y)).valueAt_eq
  commutes' c := by
    simp only [AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C,
      AlgHom.coe_toRingHom, valueAt_C]

/-- `ex(h)` has the value `φ(h)` at `z`, for the evaluation `φ`. -/
theorem hasValueAt_valueHom (h : M) :
    HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (ex h)) (hE.valueHom E hz h) :=
  hE.hasValueAt_valueAt E hz h

/-- **Strict closeness.** For `h ≠ 0` the value `ex(h)(z)` is within less than `|η(h)|` of
`η(h)`. -/
theorem valuation_valueHom_sub_lt {h : M} (h0 : h ≠ 0) :
    E.val (hE.valueHom E hz h - E.i (η h)) < E.val (E.i (η h)) := by
  have hη : 0 < w (η h) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2
    ((map_ne_zero η).2 fun e => h0 (Subtype.ext e)))
  -- One bound `c' < |η(h)|` for all nonconstant coefficients.
  obtain ⟨c', hc', hle⟩ := (hE.tendsToZero_coeff_map E h).exists_lt_forall_le 0 hη
    fun u hu => by
      show E.val (coeff u (MvPowerSeries.map (E.i : P →+* E.Q) (ex h))) < w (η h)
      rw [MvPowerSeries.coeff_map]
      exact (E.val_i _).trans_lt (hE.valuation_coeff_lt h h0 u hu)
  -- Remove the constant term.
  set a : E.Q := (E.i : P →+* E.Q) (η h)
  have hv := (hE.hasValueAt_valueHom E hz h).add (hasValueAt_C z (-a))
  have hc : constantCoeff (MvPowerSeries.map (E.i : P →+* E.Q) (ex h)) = a := by
    rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply,
      hE.constantCoeff_eq]
  have hb : ∀ u, E.val (coeff u (MvPowerSeries.map (E.i : P →+* E.Q) (ex h) + C (-a))) ≤ c' := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [map_add, coeff_zero_eq_constantCoeff_apply, hc, coeff_zero_C, add_neg_cancel, map_zero]
      exact zero_le
    · rw [map_add, coeff_C, ite_eq_right hu, add_zero]
      exact hle u hu
  have hsub := HasValueAt.valuation_sub_constantCoeff_le hb le_rfl hz hv
  rw [map_add, hc, constantCoeff_C, add_neg_cancel, sub_zero, mul_one, ← sub_eq_add_neg] at hsub
  calc E.val (hE.valueHom E hz h - E.i (η h)) ≤ c' := hsub
    _ < w (η h) := hc'
    _ = E.val (E.i (η h)) := (E.val_i _).symm

/-- **Points of the closed unit polydisc.** Let `ex` be a strict expansion of `η` over a field
`P` of characteristic `p`. For every big extension `E` of `P` and every point `z` of the closed
unit polydisc of `E` there is a `k`-automorphism `g` of `E`, trivial on the graded ring, with
`ex(h)(z) = g(η(h))` for every `h`. -/
theorem exists_algEquiv_hasValueAt {p : ℕ} [Fact p.Prime] [CharP P p] :
    ∃ g : E.Q ≃ₐ[k] E.Q, IsTrivialOnGraded E.val g ∧
      ∀ h : M, HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (ex h)) (g (E.i (η h))) := by
  have : CharP E.Q p := charP_of_injective_ringHom (E.i : P →+* E.Q).injective p
  obtain ⟨g, hg, hgφ⟩ := LargeField.exists_algEquiv_comp_eq E.isLarge
    ((E.i.comp η).comp M.val) (hE.valueHom E hz) fun x hx => hE.valuation_valueHom_sub_lt E hz hx
  refine ⟨g, hg, fun h => ?_⟩
  rw [show g (E.i (η h)) = hE.valueHom E hz h from hgφ h]
  exact hE.hasValueAt_valueHom E hz h

end IsStrictExpansion

/-- **Points of a polydisc hull.** For every point `z` of the closed unit polydisc of a big
extension there is a `k`-automorphism `g`, trivial on the graded ring, with `ex(h)(z) = g(η(h))`
for every `h`; this uses only the strictness of the expansion of the hull. -/
theorem PolydiscHull.exists_algEquiv_hasValueAt {p : ℕ} [Fact p.Prime] [CharP P p]
    {B₀ : IntermediateField k K} (H : PolydiscHull w η M B₀ m) (E : BigIsometricExtension k w)
    {z : Fin m → E.Q} (hz : ∀ l, E.val (z l) ≤ 1) :
    ∃ g : E.Q ≃ₐ[k] E.Q, IsTrivialOnGraded E.val g ∧
      ∀ h : M, HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (H.ex h)) (g (E.i (η h))) :=
  H.isStrictExpansion.exists_algEquiv_hasValueAt (p := p) E hz

end Strict

end Hull

end Singularity
