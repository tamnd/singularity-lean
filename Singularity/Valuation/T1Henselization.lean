/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Galois.Infinite
import Singularity.Valuation.T1HenselExtension

/-!
# The henselization

This file constructs the henselization of an intermediate field `F` of `Ω/K` inside an algebraically closed valued field `(Ω, w)`, and proves its universal property `Singularity.IsHenselizationIn`. This is the input I1 of Level 3 of the Lean plan for Target T1 of the milestone S10. With it, the swap theorems of `Singularity.Valuation.T1SwapHensel` and `Singularity.Valuation.T1HenselExtension` hold for the constructed henselizations, with no hypothesis on their existence.

## Main definitions

* `Singularity.henselizationOver W`: for a field `F`, a field `Ω` with an `F`-algebra structure and a valuation subring `W` of `Ω`, the fixed field of the decomposition group of `W` in the separable closure `S` of `F` in `Ω`.
* `Singularity.henselization w F`: the same field for an intermediate field `F` of `Ω/K`, as an intermediate field of `Ω/K`.

## Main results

* `Singularity.isClosed_decompositionSubgroup`: the decomposition group is closed in the Krull topology.
* `Singularity.henselianLocalRing_henselizationOver`: the henselization is henselian.
* `Singularity.henselizationOver_le`: the henselization is in each henselian intermediate field of `Ω/F`.
* `Singularity.isHenselizationIn_henselization`: `Singularity.henselization w F` is a henselization of `F`.
* `Singularity.henselization_sup_eq_of_dominantIndex_one` and `Singularity.henselization_sup_eq_of_artinSchreier`: `K(t)^h(θ) = K(θ)^h` if `P(θ) = f(t)`, under strict linear dominance.

## The proof

Let `S` be the separable closure of `F` in `Ω`, let `D` be the decomposition group of `w` in `Gal(S/F)` and let `H` be the fixed field of `D`.

`H` is henselian. We use the criterion `Singularity.henselianLocalRing_of_valuation_lt_one`. Let `z` be separable over `H`, let `z'` be a conjugate of `z` over `H` and let `c ∈ H` with `w(z - c) < 1`. Then `z, z' ∈ S`, and `S/H` is normal, so there is `τ ∈ Gal(S/H)` with `τ z = z'`. The group `D` is closed, so by infinite Galois theory `Gal(S/H) = D`. So `τ ∈ D`, and `τ` keeps the maximal ideal of `w`. So `w(z' - c) = w(τ (z - c)) < 1`.

`H` is minimal. Let `E` be a henselian intermediate field and let `E' = E ∩ S`. A simple root in `Ω` of a polynomial over `E'` is separable over `S`, so it is in `S`. So `E'` is henselian. Let `x ∈ H` and suppose that `x ∉ E'`. Then `x` has a conjugate `x' ≠ x` over `E'`, and there is `τ ∈ Gal(S/E')` with `τ x = x'`. Over the henselian field `E'`, conjugate elements have the same values (`Singularity.valuation_aeval_eq_of_isConjRoot`), so `τ` keeps `w` and `τ ∈ D`. But `D` fixes `x`. This is a contradiction. So `H ⊆ E' ⊆ E`.

## What is not proved

* Strict linear dominance (the theorem DI of the transcript) is a hypothesis of the swap theorems. Its proof is Level 2 of the Lean plan.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The transcript of Target T1, Section 11 (the henselian coordinate swap).
* A. J. Engler and A. Prestel, *Valued fields*, Section 5.2.
* O. Endler, *Valuation theory*, Section 17.
-/

namespace Singularity

open Polynomial IntermediateField IsLocalRing
open scoped Pointwise

section Decomposition

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- An automorphism `σ` is in the decomposition group of the valuation subring `V` if and only if `σ y ∈ V ↔ y ∈ V` for each `y`. -/
theorem mem_decompositionSubgroup_iff (V : ValuationSubring L) (σ : L ≃ₐ[F] L) :
    σ ∈ V.decompositionSubgroup F ↔ ∀ y, σ y ∈ V ↔ y ∈ V := by
  refine ⟨fun h => apply_mem_iff_of_mem_decompositionSubgroup h, fun h => ?_⟩
  refine MulAction.mem_stabilizer_iff.2 ?_
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h, AlgEquiv.smul_def,
    ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

/-- An automorphism that keeps the values of all elements is in the decomposition group. -/
theorem mem_decompositionSubgroup_of_valuation_eq (V : ValuationSubring L) (σ : L ≃ₐ[F] L)
    (h : ∀ y, V.valuation (σ y) = V.valuation y) : σ ∈ V.decompositionSubgroup F := by
  rw [mem_decompositionSubgroup_iff]
  intro y
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, h]

/-- The decomposition group of a valuation subring is closed in the Krull topology. -/
theorem isClosed_decompositionSubgroup [Algebra.IsIntegral F L] (V : ValuationSubring L) :
    IsClosed (V.decompositionSubgroup F : Set (L ≃ₐ[F] L)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  have hσ' : σ ∉ V.decompositionSubgroup F := hσ
  rw [mem_decompositionSubgroup_iff] at hσ'
  obtain ⟨y, hy⟩ := not_forall.1 hσ'
  refine ⟨(fun ρ => σ⁻¹ * ρ) ⁻¹' (MulAction.stabilizer (L ≃ₐ[F] L) y : Set (L ≃ₐ[F] L)),
    fun ρ hρ hρD => ?_,
    (stabilizer_isOpen_of_isIntegral y).preimage (continuous_const.mul continuous_id), ?_⟩
  · have h1 : (σ⁻¹ * ρ) • y = y := MulAction.mem_stabilizer_iff.1 hρ
    rw [mul_smul, inv_smul_eq_iff, AlgEquiv.smul_def, AlgEquiv.smul_def] at h1
    exact hy (by rw [← h1]; exact apply_mem_iff_of_mem_decompositionSubgroup hρD y)
  · change σ⁻¹ * σ ∈ MulAction.stabilizer (L ≃ₐ[F] L) y
    rw [inv_mul_cancel]
    exact one_mem _

end Decomposition

section Over

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- The decomposition group of the restriction of `W` to the separable closure `S` of `F` in `Ω`, as a subgroup of `Gal(S/F)`. -/
noncomputable def sepDecompositionSubgroup (W : ValuationSubring Ω) :
    Subgroup (separableClosure F Ω ≃ₐ[F] separableClosure F Ω) :=
  (W.comap (algebraMap (separableClosure F Ω) Ω)).decompositionSubgroup F

/-- The henselization of `F` in `Ω` for the valuation subring `W`: the fixed field of the decomposition group `Singularity.sepDecompositionSubgroup W` in the separable closure of `F` in `Ω`. -/
noncomputable def henselizationOver (W : ValuationSubring Ω) : IntermediateField F Ω :=
  (fixedField (sepDecompositionSubgroup (F := F) W)).map (separableClosure F Ω).val

/-- The henselization is in the separable closure. -/
theorem henselizationOver_le_separableClosure (W : ValuationSubring Ω) :
    henselizationOver (F := F) W ≤ separableClosure F Ω := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

/-- Let `G ∈ Ω[X]` have coefficients in `W`, and let `x, y ∈ W` with `w(x - y) < 1`. If `w(G'(y)) = 1`, then `w(G'(x)) = 1`. -/
theorem valuation_derivative_eval_eq_one (W : ValuationSubring Ω) (G : Polynomial Ω)
    (hG : ∀ i, G.coeff i ∈ W) {x y : Ω} (hx : x ∈ W) (hy : y ∈ W)
    (hxy : W.valuation (x - y) < 1) (hd : W.valuation ((derivative G).eval y) = 1) :
    W.valuation ((derivative G).eval x) = 1 := by
  have hdG : ∀ i, (derivative G).coeff i ∈ W := fun i => by
    rw [coeff_derivative]
    exact mul_mem (hG _) (add_mem (natCast_mem W i) (one_mem W))
  have hsmall : W.valuation ((derivative G).eval x - (derivative G).eval y) <
      W.valuation ((derivative G).eval y) := by
    rw [hd]
    exact (valuation_eval_sub_eval_le_of_coeff_mem W _ hdG hx hy).trans_lt hxy
  have e : (derivative G).eval x =
      (derivative G).eval y + ((derivative G).eval x - (derivative G).eval y) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ hsmall, hd]

variable [IsAlgClosed Ω]

/-- **The henselization is henselian.** Let `Ω` be algebraically closed. The valuation ring of `Singularity.henselizationOver W` is a henselian local ring. -/
theorem henselianLocalRing_henselizationOver (W : ValuationSubring Ω) :
    HenselianLocalRing (W.comap (algebraMap (henselizationOver (F := F) W) Ω)) := by
  classical
  set S := separableClosure F Ω with hS
  set H := henselizationOver (F := F) W with hH
  set D := sepDecompositionSubgroup (F := F) W with hD
  have hHS : H ≤ S := henselizationOver_le_separableClosure W
  let : Algebra H S := (inclusion hHS).toRingHom.toAlgebra
  have : IsScalarTower H S Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F H S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsSeparable F H :=
    ⟨fun h => IsSeparable.of_algHom (f := H.val) (h := mem_separableClosure_iff.1 (hHS h.2))⟩
  have : Normal H S := Normal.tower_top_of_normal F H S
  refine henselianLocalRing_of_valuation_lt_one W fun z z' hz hconj c hc => ?_
  have hzF : IsSeparable F z := IsSeparable.of_algebra_isSeparable_of_isSeparable F hz
  have hconjF : IsConjRoot F z z' := hconj.of_isScalarTower hzF.isIntegral
  have hz'F : IsSeparable F z' := by
    unfold IsSeparable
    rw [← hconjF]
    exact hzF
  set zS : S := ⟨z, mem_separableClosure_iff.2 hzF⟩
  set z'S : S := ⟨z', mem_separableClosure_iff.2 hz'F⟩
  have hconjS : IsConjRoot H zS z'S :=
    (isConjRoot_algHom_iff_of_injective (f := IsScalarTower.toAlgHom H S Ω)
      (algebraMap S Ω).injective).1 hconj
  obtain ⟨τ', hτ'⟩ := hconjS.symm.exists_algEquiv
  set τ := τ'.restrictScalars F with hτ
  have hτfix : τ ∈ (fixedField D).fixingSubgroup := by
    rintro ⟨y, hy⟩
    have hyH : (y : Ω) ∈ H := ⟨y, hy, rfl⟩
    have e : y = algebraMap H S ⟨y, hyH⟩ := rfl
    change τ' y = y
    rw [e, AlgEquiv.commutes]
  have hτD : τ ∈ D := by
    have hc : IsClosed (D : Set (S ≃ₐ[F] S)) := isClosed_decompositionSubgroup _
    rwa [InfiniteGalois.fixingSubgroup_fixedField ⟨D, hc⟩] at hτfix
  have key : τ (zS - algebraMap H S c) = z'S - algebraMap H S c := by
    rw [map_sub, hτ, AlgEquiv.restrictScalars_apply, AlgEquiv.restrictScalars_apply, hτ',
      AlgEquiv.commutes]
  have hV : ∀ s : S, (W.comap (algebraMap S Ω)).valuation s < 1 ↔ W.valuation (s : Ω) < 1 :=
    fun s => valuation_comap_lt_one_iff _ _ _
  have h1 := (valuation_apply_lt_one_iff (hσ := apply_mem_iff_of_mem_decompositionSubgroup hτD)
    (x := zS - algebraMap H S c)).2 ((hV _).2 hc)
  rw [key, hV] at h1
  exact h1

omit [IsAlgClosed Ω] in
/-- Let `S` be an intermediate field of `Ω/F` that contains each element of `Ω` that is separable over `S`, and let `E` be an intermediate field with a henselian valuation ring. Then the valuation ring of `E ∩ S` is henselian. -/
theorem henselianLocalRing_comap_comap (W : ValuationSubring Ω) (S : IntermediateField F Ω)
    (hS : ∀ x : Ω, IsSeparable S x → x ∈ S) (E : IntermediateField F Ω)
    [hE : HenselianLocalRing (W.comap (algebraMap E Ω))] :
    HenselianLocalRing ((W.comap (algebraMap S Ω)).comap (algebraMap (E.comap S.val) S)) :=
  { (inferInstance : IsLocalRing ((W.comap (algebraMap S Ω)).comap
      (algebraMap (E.comap S.val) S))) with
    is_henselian := by
      intro g hg a₀ h₁ h₂
      let f' : (W.comap (algebraMap S Ω)).comap (algebraMap (E.comap S.val) S) →+* Ω :=
        (algebraMap S Ω).comp ((algebraMap (E.comap S.val) S).comp (algebraMap _ _))
      have hmem : ∀ a, f' a ∈ W := fun a => a.2
      have hmemE : ∀ a, f' a ∈ E := fun a => (a : E.comap S.val).2
      let κ : (W.comap (algebraMap S Ω)).comap (algebraMap (E.comap S.val) S) →+*
          W.comap (algebraMap E Ω) :=
        { toFun := fun a => ⟨⟨f' a, hmemE a⟩, hmem a⟩
          map_one' := Subtype.ext (Subtype.ext (map_one f'))
          map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul f' a b))
          map_zero' := Subtype.ext (Subtype.ext (map_zero f'))
          map_add' := fun a b => Subtype.ext (Subtype.ext (map_add f' a b)) }
      let j : W.comap (algebraMap E Ω) →+* Ω := (algebraMap E Ω).comp (algebraMap _ E)
      have hjκ : j.comp κ = f' := RingHom.ext fun _ => rfl
      have hltA' : ∀ a, a ∈ maximalIdeal ((W.comap (algebraMap S Ω)).comap
          (algebraMap (E.comap S.val) S)) ↔ W.valuation (f' a) < 1 := fun a => by
        rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff,
          valuation_comap_lt_one_iff]
        rfl
      have hltE : ∀ a, a ∈ maximalIdeal (W.comap (algebraMap E Ω)) ↔
          W.valuation (j a) < 1 := fun a => by
        rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff]
        rfl
      have heqA' : ∀ a : (W.comap (algebraMap S Ω)).comap (algebraMap (E.comap S.val) S),
          IsUnit a ↔ W.valuation (f' a) = 1 := fun a => by
        rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff,
          valuation_comap_eq_one_iff]
        rfl
      have heqE : ∀ a : W.comap (algebraMap E Ω), IsUnit a ↔ W.valuation (j a) = 1 := fun a => by
        rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff]
        rfl
      have hjev : ∀ (P : Polynomial ((W.comap (algebraMap S Ω)).comap
          (algebraMap (E.comap S.val) S))) a, j ((P.map κ).eval (κ a)) = f' (P.eval a) := by
        intro P a
        rw [eval_map, eval₂_at_apply, ← RingHom.comp_apply, hjκ]
      obtain ⟨b, hb, hbm⟩ := hE.is_henselian (g.map κ) (hg.map κ) (κ a₀)
        (by rw [hltE, hjev]; exact (hltA' _).1 h₁)
        (by rw [heqE, derivative_map, hjev]; exact (heqA' _).1 h₂)
      have hβW : j b ∈ W := b.2
      have hβE : j b ∈ E := (b : E).2
      have hβlt : W.valuation (j b - f' a₀) < 1 := by
        have := (hltE _).1 hbm
        rwa [map_sub] at this
      have hGc : ∀ i, (g.map f').coeff i ∈ W := fun i => by rw [coeff_map]; exact hmem _
      have hGev : ∀ a, (g.map f').eval (f' a) = f' (g.eval a) := fun a => by
        rw [eval_map, eval₂_at_apply]
      have hGβ : (g.map f').eval (j b) = 0 := by
        have h0 : j ((g.map κ).eval b) = 0 := by rw [hb.eq_zero, map_zero]
        rw [eval_map, hom_eval₂, hjκ] at h0
        rw [eval_map]
        exact h0
      have hd₀ : W.valuation ((derivative (g.map f')).eval (f' a₀)) = 1 := by
        rw [derivative_map, eval_map, eval₂_at_apply, ← heqA']
        exact h₂
      have hdβ : W.valuation ((derivative (g.map f')).eval (j b)) = 1 :=
        valuation_derivative_eval_eq_one W _ hGc hβW (hmem a₀) hβlt hd₀
      -- The root `j b` is separable over `S`, so it is in `S`.
      have hgSv : ∀ x : Ω,
          aeval x (g.map ((algebraMap (E.comap S.val) S).comp (algebraMap _ _))) =
            (g.map f').eval x := fun x => by
        rw [aeval_def, eval₂_map, eval_map]
      have hgSd : ∀ x : Ω,
          aeval x (derivative (g.map ((algebraMap (E.comap S.val) S).comp (algebraMap _ _)))) =
            (derivative (g.map f')).eval x := fun x => by
        rw [aeval_def, derivative_map, eval₂_map, derivative_map, eval_map]
      have hsepS : IsSeparable S (j b) := by
        refine isSeparable_of_aeval_eq_algebraMap _ (c := 0) (by rw [hgSv, map_zero, hGβ]) ?_
        rw [hgSd]
        intro h0
        rw [h0, map_zero] at hdβ
        exact zero_ne_one hdβ
      have hβS : j b ∈ S := hS _ hsepS
      have hβE' : (⟨j b, hβS⟩ : S) ∈ E.comap S.val := hβE
      refine ⟨⟨⟨⟨j b, hβS⟩, hβE'⟩, hβW⟩, ?_, ?_⟩
      · have hinj : Function.Injective f' := (algebraMap S Ω).injective.comp
          ((algebraMap (E.comap S.val) S).injective.comp Subtype.val_injective)
        have h0 : f' (g.eval ⟨⟨⟨j b, hβS⟩, hβE'⟩, hβW⟩) = 0 := by
          rw [← hGev]
          exact hGβ
        exact (map_eq_zero_iff f' hinj).1 h0
      · rw [hltA', map_sub]
        exact hβlt }

/-- **The henselization is minimal.** Let `Ω` be algebraically closed. Each intermediate field `E` of `Ω/F` with a henselian valuation ring contains `Singularity.henselizationOver W`. -/
theorem henselizationOver_le (W : ValuationSubring Ω) (E : IntermediateField F Ω)
    [HenselianLocalRing (W.comap (algebraMap E Ω))] : henselizationOver (F := F) W ≤ E := by
  classical
  have : IsSepClosed (separableClosure F Ω) := IsSepClosure.sep_closed F
  set D := sepDecompositionSubgroup (F := F) W with hD
  set V := W.comap (algebraMap (separableClosure F Ω) Ω) with hV
  set E' : IntermediateField F (separableClosure F Ω) :=
    E.comap (separableClosure F Ω).val with hE'
  have hE'h : HenselianLocalRing (V.comap (algebraMap E' (separableClosure F Ω))) :=
    henselianLocalRing_comap_comap W (separableClosure F Ω) (fun x hx => mem_separableClosure_iff.2
      (IsSeparable.of_algebra_isSeparable_of_isSeparable F hx)) E
  have : HenselianLocalRing
      (V.valuation.valuationSubring.comap (algebraMap E' (separableClosure F Ω))) := by
    rw [ValuationSubring.valuationSubring_valuation]
    exact hE'h
  have : Normal E' (separableClosure F Ω) :=
    Normal.tower_top_of_normal F E' (separableClosure F Ω)
  rintro _ ⟨x, hx, rfl⟩
  by_contra hxE
  have hbot : x ∉ (⊥ : Subalgebra E' (separableClosure F Ω)) := by
    intro hmem
    obtain ⟨e, rfl⟩ := Algebra.mem_bot.1 hmem
    exact hxE e.2
  have hsep : IsSeparable E' x := (Algebra.IsSeparable.isSeparable F x).tower_top E'
  obtain ⟨x', hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hsep (IsSepClosed.splits_codomain _ hsep)).1 hbot
  obtain ⟨τ', hτ'⟩ := hconj.symm.exists_algEquiv
  have hτD : τ'.restrictScalars F ∈ D := by
    refine mem_decompositionSubgroup_of_valuation_eq V _ fun y => ?_
    have hy : IsSeparable E' y := (Algebra.IsSeparable.isSeparable F y).tower_top E'
    have h1 := valuation_aeval_eq_of_isConjRoot V.valuation hy
      (IsSepClosed.splits_codomain _ hy) (isConjRoot_of_algEquiv y τ') X
    rw [aeval_X, aeval_X] at h1
    exact h1
  have hfix := (mem_fixedField_iff _ _).1 hx _ hτD
  rw [AlgEquiv.restrictScalars_apply, hτ'] at hfix
  exact hne hfix.symm

end Over

section Henselization

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- The henselization of the intermediate field `F` of `Ω/K` for the valuation `w`, as an intermediate field of `Ω/K`. It is `Singularity.henselizationOver` for the valuation subring of `w`. -/
noncomputable def henselization (w : Valuation Ω Γ₀) (F : IntermediateField K Ω) :
    IntermediateField K Ω :=
  (henselizationOver (F := F) w.valuationSubring).restrictScalars K

variable [IsAlgClosed Ω]

/-- **The henselization exists.** Let `Ω` be algebraically closed. Then `Singularity.henselization w F` is a henselization of `F` in the sense of `Singularity.IsHenselizationIn`. -/
theorem isHenselizationIn_henselization (w : Valuation Ω Γ₀) (F : IntermediateField K Ω) :
    IsHenselizationIn w F (henselization w F) where
  le x hx := (henselizationOver (F := F) w.valuationSubring).algebraMap_mem ⟨x, hx⟩
  isHenselianIn := henselianLocalRing_henselizationOver (F := F) w.valuationSubring
  le_of_isHenselianIn E hE hFE := by
    have : HenselianLocalRing (w.valuationSubring.comap (algebraMap (extendScalars hFE) Ω)) :=
      hE
    exact fun x hx => henselizationOver_le (F := F) w.valuationSubring (extendScalars hFE) hx

/-- Each intermediate field of `Ω/K` has a henselization in `Ω`. -/
theorem exists_isHenselizationIn (w : Valuation Ω Γ₀) (F : IntermediateField K Ω) :
    ∃ H, IsHenselizationIn w F H :=
  ⟨_, isHenselizationIn_henselization w F⟩

/-- An intermediate field `H` is a henselization of `F` if and only if it is `Singularity.henselization w F`. -/
theorem henselization_eq_iff (w : Valuation Ω Γ₀) (F H : IntermediateField K Ω) :
    henselization w F = H ↔ IsHenselizationIn w F H :=
  ⟨fun h => h ▸ isHenselizationIn_henselization w F,
    fun h => (isHenselizationIn_henselization w F).unique h⟩

/-- **The swap for the constructed henselizations.** Let `P, f ∈ K[X]` with `P` not constant, and let `t, θ ∈ Ω` with `P(θ) = f(t)`, under strict linear dominance as in `Singularity.mem_of_isHenselianIn_of_dominantIndex_one`. Then `K(t)^h(θ) = K(θ)^h`. -/
theorem henselization_sup_eq_of_dominantIndex_one (w : Valuation Ω Γ₀) (f P : K[X])
    (hP : 0 < P.natDegree) {t θ : Ω} (hθ : aeval θ P = aeval t f)
    (hB : aeval t (hasseDeriv 1 f) ≠ 0) {ρ : Γ₀}
    (hdom : ∀ j ∈ Finset.Icc 2 f.natDegree,
      w (aeval t (hasseDeriv j f)) * ρ ^ (j - 1) < w (aeval t (hasseDeriv 1 f)))
    {a : K} (ha : w (t - algebraMap K Ω a) ≤ ρ) :
    henselization w K⟮t⟯ ⊔ K⟮θ⟯ = henselization w K⟮θ⟯ :=
  sup_eq_of_dominantIndex_one w f P hP hθ hB hdom ha (isHenselizationIn_henselization w _)
    (isHenselizationIn_henselization w _)

/-- **The Artin-Schreier swap for the constructed henselizations.** Let `p ≥ 2` and `θ^p - θ = f(t)`, under strict linear dominance as in `Singularity.mem_of_isHenselianIn_of_dominantIndex_one`. Then `K(t)^h(θ) = K(θ)^h`. -/
theorem henselization_sup_eq_of_artinSchreier (w : Valuation Ω Γ₀) (f : K[X]) {p : ℕ}
    (hp : 2 ≤ p) {t θ : Ω} (hθ : θ ^ p - θ = aeval t f) (hB : aeval t (hasseDeriv 1 f) ≠ 0)
    {ρ : Γ₀} (hdom : ∀ j ∈ Finset.Icc 2 f.natDegree,
      w (aeval t (hasseDeriv j f)) * ρ ^ (j - 1) < w (aeval t (hasseDeriv 1 f)))
    {a : K} (ha : w (t - algebraMap K Ω a) ≤ ρ) :
    henselization w K⟮t⟯ ⊔ K⟮θ⟯ = henselization w K⟮θ⟯ :=
  sup_eq_of_artinSchreier w f hp hθ hB hdom ha (isHenselizationIn_henselization w _)
    (isHenselizationIn_henselization w _)

end Henselization

end Singularity
