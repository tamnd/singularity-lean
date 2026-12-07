/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.PerronZariski
import Singularity.Monomialization.Chart.Monomial

/-!
# Bookkeeping for toric charts

Lemma 13.2.1 of Volume 10 of the handbook, for the charts `Singularity.Charts.Chart` of `Singularity/Statements/StableChart.lean`.

(a) Transitivity of monomial denominators: if `C` has monomial denominators over `D`, and every `d ∈ D` has a monomial `b ∈ A` of `C` with `d b ∈ A`, then `C` has monomial denominators over `A`.

(b) Domination: if `R_C ⊆ R_{C'}` and every monomial coordinate of `C` is `x_i = u_i x'^{α_i}` with `u_i` a unit of `R_{C'}` and `α_i` positive, then monomials, multiples of the full monomial and adapted monomials of `C` are those of `C'`, and monomial denominators over `A` pass from `C` to `C'` when `C'` has monomial denominators over `R_C`.

(c) Subcharts: if `R_S ⊆ R_C` and the monomial coordinates of `S` are monomials of `C`, then every monomial of `S` is a monomial of `C`.

Proposition 13.2.2(a), the lattice part of toric refinement: for an injective homomorphism `ω : Λ → ℝ` on a free abelian group of finite rank and a finite set `S⁺` with `ω > 0`, there is a basis `b` of `Λ` with `ω(b_j) > 0` in which every element of `S⁺` has all coordinates at least `1`. It follows from Theorem 6.5.5 (`Singularity.perronZariskiBases`): the injectivity of `ω` forces the kernel part of the basis given there to be empty.

## Main results

* `hasMonomialDenominators_trans`: Lemma 13.2.1(a).
* `isMonomial_of_subchart`: Lemma 13.2.1(c).
* `isMonomial_of_dominates`, `div_prod_mem_of_dominates`, `isAdapted_of_dominates`, `hasMonomialDenominators_of_dominates`: Lemma 13.2.1(b).
* `exists_basis_one_le_repr`: Proposition 13.2.2(a).

## Choices

The lemmas state the parts of a monomial chart that they use: `|b| ≤ 1` on the models, which every affine model satisfies, non-zero monomial coordinates, and for (b) that the monomial coordinates lie in the rings. Every monomial chart (`IsMonomialChart`) has these properties. "Positive" in (b) means that every entry of `α_i` is at least `1`, as in Proposition 13.2.2(a). The monomial denominators of Definition 13.1.6 are `HasMonomialDenominators`, with `f b ∈ A`. Proposition 13.2.2(a) does not need the rank `r ≥ 1` of the book: for `r = 0` the empty basis will do.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Finite products of elements of `R_B` lie in `R_B`. -/
theorem prod_mem_localRing {A : Subalgebra k (HahnSeries ℝ κ)} {ι : Type*} (s : Finset ι)
    {f : ι → HahnSeries ℝ κ} (hf : ∀ i ∈ s, f i ∈ localRing A) : ∏ i ∈ s, f i ∈ localRing A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_localRing
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_localRing (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Lemma 13.2.1(a), transitivity of monomial denominators: let `A` be a subring and `D` a set with `A ⊆ R_C`. If `C` has monomial denominators over `D`, and every `d ∈ D` has a monomial `b ∈ A` of `C` with `d b ∈ A`, then `C` has monomial denominators over `A`. -/
theorem hasMonomialDenominators_trans {C : Chart k κ} (hz : ∀ i, C.z i ≠ 0)
    {A : Subring (HahnSeries ℝ κ)} {D : Set (HahnSeries ℝ κ)} (hA : (A : Set _) ⊆ C.ring)
    (hD : HasMonomialDenominators C D)
    (hDA : ∀ d ∈ D, ∃ b ∈ A, IsMonomial C b ∧ d * b ∈ A) : HasMonomialDenominators C A := by
  refine ⟨hA, fun f hf => ?_⟩
  obtain ⟨b₁, hb₁D, hb₁, hfb₁⟩ := hD.2 f hf
  obtain ⟨b₂, hb₂A, hb₂, hb₁b₂⟩ := hDA b₁ hb₁D
  obtain ⟨b₃, hb₃A, hb₃, hfb₃⟩ := hDA (f * b₁) hfb₁
  refine ⟨b₁ * b₂ * b₃, A.mul_mem hb₁b₂ hb₃A,
    isMonomial_mul hz (isMonomial_mul hz hb₁ hb₂) hb₃, ?_⟩
  have : f * (b₁ * b₂ * b₃) = f * b₁ * b₃ * b₂ := by ring
  rw [this]
  exact A.mul_mem hfb₃ hb₂A

/-- A unit of `R_S` that lies in `R_C` is a unit of `R_C` (proof of Lemma 13.2.1(b) and (c)), by Lemma 13.1.8(b) for both. -/
theorem isUnitIn_of_ring_subset {S C : Chart k κ} (hS : ∀ a ∈ S.model, absVal a ≤ 1)
    (hC : ∀ a ∈ C.model, absVal a ≤ 1) (hR : S.ring ⊆ C.ring) {e : HahnSeries ℝ κ}
    (he : IsUnitIn S.ring e) : IsUnitIn C.ring e :=
  (isUnitIn_localRing_iff hC).2 ⟨hR ((isUnitIn_localRing_iff hS).1 he).1,
    ((isUnitIn_localRing_iff hS).1 he).2⟩

/-- Lemma 13.2.1(c), subcharts: if `R_S ⊆ R_C` and the monomial coordinates of `S` are monomials of `C`, then every monomial of `S` is a monomial of `C`. -/
theorem isMonomial_of_subchart {S C : Chart k κ} (hS : ∀ a ∈ S.model, absVal a ≤ 1)
    (hC : ∀ a ∈ C.model, absVal a ≤ 1) (hz : ∀ i, C.z i ≠ 0) (hR : S.ring ⊆ C.ring)
    (hSz : ∀ i, IsMonomial C (S.z i)) {f : HahnSeries ℝ κ} (hf : IsMonomial S f) :
    IsMonomial C f := by
  obtain ⟨e, he, m, rfl⟩ := hf
  exact isMonomial_mul hz (isMonomial_of_isUnitIn (isUnitIn_of_ring_subset hS hC hR he))
    (isMonomial_prod hz _ fun i _ => isMonomial_zpow hz (hSz i) (m i))

section Dominates

variable {C C' : Chart k κ} (hC : ∀ a ∈ C.model, absVal a ≤ 1)
  (hC' : ∀ a ∈ C'.model, absVal a ≤ 1) (hz' : ∀ j, C'.z j ≠ 0) (hR : C.ring ⊆ C'.ring)
  {u : Fin C.r → HahnSeries ℝ κ} (hu : ∀ i, IsUnitIn C'.ring (u i))
  {α : Fin C.r → Fin C'.r → ℤ} (hx : ∀ i, C.z i = u i * ∏ j, C'.z j ^ α i j)
include hC hC' hz' hR hu hx

/-- Lemma 13.2.1(b), every monomial of `C` is a monomial of `C'`, when `R_C ⊆ R_{C'}` and `x_i = u_i x'^{α_i}` with `u_i ∈ R_{C'}^×`. -/
theorem isMonomial_of_dominates {f : HahnSeries ℝ κ} (hf : IsMonomial C f) : IsMonomial C' f :=
  isMonomial_of_subchart hC hC' hz' hR (fun i => by
    rw [hx i]
    exact isMonomial_mul hz' (isMonomial_of_isUnitIn (hu i))
      (isMonomial_prod hz' _ fun j _ => isMonomial_zpow hz' (isMonomial_z j) _)) hf

omit hC hC' hR in
/-- The quotient `x_i / (x'_1 ⋯ x'_{r'})` lies in `R_{C'}` when all entries of `α_i` are at least `1` (proof of Lemma 13.2.1(b)). -/
theorem z_div_prod_mem (hz'mem : ∀ j, C'.z j ∈ C'.ring) {i : Fin C.r} (hα : ∀ j, 1 ≤ α i j) :
    C.z i / ∏ j, C'.z j ∈ C'.ring := by
  have : C.z i / ∏ j, C'.z j = u i * ∏ j, C'.z j ^ (α i j - 1).toNat := by
    rw [hx i, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [hα j]), zpow_sub_one₀ (hz' j),
      div_eq_mul_inv]
  rw [this]
  exact mul_mem_localRing (hu i).1
    (prod_mem_localRing _ fun j _ => pow_mem_localRing (hz'mem j) _)

omit hC hC' hR in
/-- Lemma 13.2.1(b), a multiple of the full monomial of `C` is a multiple of the full monomial of `C'` when `r ≥ 1` and all entries of the `α_i` are at least `1`: if `f / (x_1 ⋯ x_r) ∈ R_C` then `f / (x'_1 ⋯ x'_{r'}) ∈ R_{C'}`. -/
theorem div_prod_mem_of_dominates (hR : C.ring ⊆ C'.ring) (hz : ∀ i, C.z i ≠ 0)
    (hzmem : ∀ i, C.z i ∈ C.ring) (hz'mem : ∀ j, C'.z j ∈ C'.ring) (hα : ∀ i j, 1 ≤ α i j)
    (hr : 1 ≤ C.r) {f : HahnSeries ℝ κ} (hf : f / ∏ i, C.z i ∈ C.ring) :
    f / ∏ j, C'.z j ∈ C'.ring := by
  classical
  let i₀ : Fin C.r := ⟨0, hr⟩
  have hP : ∏ i ∈ Finset.univ.erase i₀, C.z i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hz i
  have hP' : ∏ j, C'.z j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hz' j
  have h : f / ∏ j, C'.z j = (f / ∏ i, C.z i) * (C.z i₀ / ∏ j, C'.z j) *
      ∏ i ∈ Finset.univ.erase i₀, C.z i := by
    rw [← Finset.mul_prod_erase Finset.univ C.z (Finset.mem_univ i₀)]
    field_simp [hz i₀, hP, hP']
  rw [h]
  exact mul_mem_localRing (mul_mem_localRing (hR hf)
    (z_div_prod_mem hz' hu hx hz'mem fun j => hα i₀ j))
    (prod_mem_localRing _ fun i _ => hR (hzmem i))

/-- Lemma 13.2.1(b), every adapted monomial of `C` is an adapted monomial of `C'`, when `R_C ⊆ R_{C'}`, `x_i = u_i x'^{α_i}` with `u_i ∈ R_{C'}^×` and all entries of the `α_i` at least `1`. -/
theorem isAdapted_of_dominates (hz : ∀ i, C.z i ≠ 0) (hzmem : ∀ i, C.z i ∈ C.ring)
    (hz'mem : ∀ j, C'.z j ∈ C'.ring) (hα : ∀ i j, 1 ≤ α i j) {f : HahnSeries ℝ κ}
    (hf : IsAdapted C f) : IsAdapted C' f := by
  refine ⟨isMonomial_of_dominates hC hC' hz' hR hu hx hf.1, fun h => hR (hf.2.1 h), fun h => ?_⟩
  rcases Nat.eq_zero_or_pos C.r with hr | hr
  · exfalso
    obtain ⟨e, he, m, rfl⟩ := hf.1
    have hprod : ∏ i, C.z i ^ m i = 1 := by
      apply Finset.prod_eq_one
      intro i _
      exact absurd i.2 (by omega)
    rw [hprod, mul_one] at h
    rw [((isUnitIn_localRing_iff hC).1 he).2] at h
    exact lt_irrefl _ h
  · exact div_prod_mem_of_dominates hz' hu hx hR hz hzmem hz'mem hα hr (hf.2.2 h)

/-- Lemma 13.2.1(b), monomial denominators pass from `C` to `C'`: if `C` has monomial denominators over the subring `A` and `C'` has monomial denominators over `R_C`, then `C'` has monomial denominators over `A`, when `R_C ⊆ R_{C'}` and `x_i = u_i x'^{α_i}` with `u_i ∈ R_{C'}^×`. -/
theorem hasMonomialDenominators_of_dominates {A : Subring (HahnSeries ℝ κ)}
    (hA : HasMonomialDenominators C A) (hC'R : HasMonomialDenominators C' C.ring) :
    HasMonomialDenominators C' A :=
  hasMonomialDenominators_trans hz' (hA.1.trans hR) hC'R fun d hd => by
    obtain ⟨b, hbA, hb, hdb⟩ := hA.2 d hd
    exact ⟨b, hbA, isMonomial_of_dominates hC hC' hz' hR hu hx hb, hdb⟩

end Dominates

/-- Proposition 13.2.2(a), toric refinement on the lattice: let `Λ` be a free abelian group of finite rank, `ω : Λ → ℝ` an injective homomorphism and `S⁺ ⊆ Λ` a finite set with `ω(a) > 0` for all `a ∈ S⁺`. Then there is a basis `b_1, …, b_r` of `Λ` with `ω(b_j) > 0` for all `j` such that every `a ∈ S⁺` has coordinates `α_j ≥ 1`. -/
theorem exists_basis_one_le_repr {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (ω : Λ →+ ℝ) (hω : Function.Injective ω) (S : Finset Λ)
    (hS : ∀ a ∈ S, 0 < ω a) :
    ∃ b : Module.Basis (Fin (Module.finrank ℤ Λ)) ℤ Λ,
      (∀ j, 0 < ω (b j)) ∧ ∀ a ∈ S, ∀ j, 1 ≤ b.repr a j := by
  classical
  let e : Λ ≃ₗ[ℤ] (Fin (Module.finrank ℤ Λ) → ℤ) := (Module.finBasis ℤ Λ).equivFun
  let ℓ : (Fin (Module.finrank ℤ Λ) → ℤ) →+ ℝ := ω.comp e.symm.toLinearMap.toAddMonoidHom
  have hℓ : ∀ x, ℓ x = ω (e.symm x) := fun x => rfl
  obtain ⟨r', b', -, hker, hpos, hS'⟩ := perronZariskiBases _ ℓ (S.image e) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    rw [hℓ, LinearEquiv.symm_apply_apply]
    exact hS a ha)
  have hr : ∀ j : Fin (Module.finrank ℤ Λ), j.val < r' := by
    intro j
    by_contra hj
    have h0 : ℓ (b' j) = 0 := (hker _).2 fun i hi => by
      rw [b'.repr_self, Finsupp.single_apply, ite_eq_right]
      rintro rfl
      exact hj hi
    rw [hℓ, ← map_zero ω] at h0
    exact b'.ne_zero j (e.symm.injective ((hω h0).trans e.symm.map_zero.symm))
  refine ⟨b'.map e.symm, fun j => ?_, fun a ha j => ?_⟩
  · rw [Module.Basis.map_apply, ← hℓ]
    exact hpos j (hr j)
  · rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
    exact hS' (e a) (Finset.mem_image_of_mem e ha) j (hr j)

end Singularity.Monomialization
