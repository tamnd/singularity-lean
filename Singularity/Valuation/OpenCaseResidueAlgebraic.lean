/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.OpenCaseDimFour
import Singularity.Valuation.LocalUniformizationCells

/-!
# The main reduction needs foliated log monomialization only for an algebraic residue field

The theorem `Singularity.resolutionDimFourCharP_of_problemW` of `Singularity/Valuation/OpenCaseDimFour.lean` has the hypothesis `FoliatedLogMonomializationOutsideOpenCase p 4 k`. It asks for foliated log monomialization along each valuation that is not in the class of Problem W. This class contains the valuations with a residue field that is not algebraic over `k`, for example the valuations of rank 1 with residue transcendence degree 1 and defect 2. For these valuations the hypothesis is open.

This file removes these valuations from the hypothesis. Let `V` be a valuation of a function field `K/k` with `trdeg_k K = 4`. If the residue field of `V` is not algebraic over `k`, then local uniformization of `V` follows from local uniformization in transcendence degree at most 3, by a change of the ground field (`Singularity.hasLocalUniformization_of_residueTrdeg_ne_zero`, Volume 5, Corollary 3.1.3 of the handbook). So the route through foliated log monomialization is necessary only for a residue field that is algebraic over `k`. In this route, each valuation is the restriction of `V` to a subfield of `K` or to `K`. Its residue field is a subfield of the residue field of `V`, so it is also algebraic over `k` (`Singularity.IsResidueAlgebraic.comap`). Thus foliated log monomialization and the toric step are necessary only for valuations with a residue field that is algebraic over `k`.

## Main definitions

* `Singularity.IsResidueAlgebraic`: the residue field of `V` is algebraic over `k`. The definition does not use an algebra structure on `V`.
* `Singularity.FoliatedLogMonomializationOutsideOpenCaseAlgebraic`: `FoliatedLogMonomializationOutsideOpenCase` for valuations with a residue field that is algebraic over `k` only. This is a hypothesis.
* `Singularity.FoliatedLogMonomializationResidueAlgebraic`: `FoliatedLogMonomialization` for valuations with a residue field that is algebraic over `k` only.
* `Singularity.MonomialInseparableStepResidueAlgebraic`: `MonomialInseparableStep` for valuations with a residue field that is algebraic over `k` only. This is a hypothesis.
* `Singularity.RegularCenterInseparableStepResidueAlgebraic`: `RegularCenterInseparableStep` for valuations with a residue field that is algebraic over `k` only.

## Main results

* `Singularity.isResidueAlgebraic_iff`: the definition agrees with `Algebra.IsAlgebraic k (ResidueField V)`.
* `Singularity.IsResidueAlgebraic.comap`: the property passes to the restriction of a valuation to a subfield.
* `Singularity.hasLocalUniformization_of_regularCenterInseparableStepResidueAlgebraic`: the theorem of Temkin and the step give local uniformization over a perfect field, for valuations with a residue field that is algebraic over `k`.
* `Singularity.localUniformizationPerfectInDim_four_of_problemW_residueAlgebraic`: local uniformization in transcendence degree 4 over perfect fields.
* `Singularity.resolutionDimFourCharP_of_problemW_residueAlgebraic`: the main reduction with the weaker hypotheses.

## What is not proved

The hypotheses of `Singularity.resolutionDimFourCharP_of_problemW_residueAlgebraic` are not proved. `FoliatedLogMonomializationOutsideOpenCaseAlgebraic p 4 k` is weaker than `FoliatedLogMonomializationOutsideOpenCase p 4 k` (`Singularity.foliatedLogMonomializationOutsideOpenCaseAlgebraic_of_outsideOpenCase`), and `MonomialInseparableStepResidueAlgebraic p 4 k` is weaker than `MonomialInseparableStep p 4 k`. The other hypotheses are not changed. This file does not prove resolution in dimension 4.

## References

* Volume 5, Corollary 3.1.3 and Section 4.3 of the handbook.
* Volume 9, Section 3.35 of the handbook (Problem W).
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013).
-/

open IntermediateField Module Polynomial IsLocalRing

universe u v

namespace Singularity

section Residue

variable (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]

/-- **The residue field of `V` is algebraic over `k`.** For each `x ∈ V` there is a nonzero polynomial `q` over `k` such that `q(x)` is not a unit of `V`. This is the statement that the residue class of `x` is a root of `q`. The definition does not use an algebra structure on `V`, so it applies to the restriction of `V` to each subfield. -/
def IsResidueAlgebraic (V : ValuationSubring K) : Prop :=
  ∀ x ∈ V, ∃ q : k[X], q ≠ 0 ∧ ∀ z ∈ V, aeval x q * z ≠ 1

variable {k}

/-- **The definition agrees with the algebraic residue field.** If `k ⊆ V`, then `IsResidueAlgebraic k V` holds if and only if the residue field of `V` is algebraic over `k`. An element of `V` is a unit of `V` if and only if its residue class is not zero. -/
theorem isResidueAlgebraic_iff (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] :
    IsResidueAlgebraic k V ↔ Algebra.IsAlgebraic k (ResidueField V) := by
  have hι : ∀ (y : V) (q : k[X]), ((aeval y q : V) : K) = aeval (y : K) q := fun y q =>
    (aeval_algHom_apply (IsScalarTower.toAlgHom k V K) y q).symm
  have hres : ∀ (y : V) (q : k[X]), aeval (residue V y) q = residue V (aeval y q) := fun y q =>
    aeval_algHom_apply (IsScalarTower.toAlgHom k V (ResidueField V)) y q
  have hunit : ∀ a : V, (∀ z ∈ V, (a : K) * z ≠ 1) ↔ residue V a = 0 := by
    intro a
    constructor
    · intro h
      by_contra hne
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 ((residue_ne_zero_iff_isUnit a).1 hne)
      exact h b b.2 (congrArg Subtype.val hb)
    · intro h z hz hza
      exact (residue_ne_zero_iff_isUnit a).2
        (isUnit_iff_exists_inv.2 ⟨⟨z, hz⟩, Subtype.ext hza⟩) h
  constructor
  · intro h
    refine ⟨fun ξ => ?_⟩
    obtain ⟨y, rfl⟩ := residue_surjective ξ
    obtain ⟨q, hq, hqy⟩ := h y y.2
    refine ⟨q, hq, ?_⟩
    rw [hres]
    exact (hunit _).1 fun z hz => by
      rw [hι]
      exact hqy z hz
  · intro h x hx
    obtain ⟨q, hq, hq0⟩ := h.isAlgebraic (residue V ⟨x, hx⟩)
    refine ⟨q, hq, fun z hz hxz => ?_⟩
    refine (hunit (aeval (⟨x, hx⟩ : V) q)).2 (by rw [← hres]; exact hq0) z hz ?_
    rw [hι]
    exact hxz

/-- **The property passes to a subfield.** Let `E → E'` be a map of extensions of `k`, and let `W` be a valuation subring of `E'` with a residue field that is algebraic over `k`. Then the restriction `W ∩ E` also has a residue field that is algebraic over `k`. -/
theorem IsResidueAlgebraic.comap {E E' : Type*} [Field E] [Field E'] [Algebra k E] [Algebra k E']
    [Algebra E E'] [IsScalarTower k E E'] {W : ValuationSubring E'} (h : IsResidueAlgebraic k W) :
    IsResidueAlgebraic k (W.comap (algebraMap E E')) := by
  intro x hx
  obtain ⟨q, hq, hqx⟩ := h (algebraMap E E' x) (ValuationSubring.mem_comap.1 hx)
  refine ⟨q, hq, fun z hz hxz => hqx (algebraMap E E' z) (ValuationSubring.mem_comap.1 hz) ?_⟩
  rw [aeval_algebraMap_apply, ← map_mul, hxz, map_one]

end Residue

section Hypothesis

variable (p n : ℕ) (k : Type v) [Field k]

/-- **Foliated log monomialization outside the class of Problem W, for an algebraic residue field.** Let `E` be an extension of `k` with `trdeg_k E = n`, and let `V` be a valuation of `E/k` with a residue field that is algebraic over `k`. If `V` is not a valuation of Statement 3 of `Singularity/Valuation/OpenCaseDimFour.lean`, then foliated log monomialization holds along `V`.

This is a hypothesis. The library does not prove it. It is weaker than `FoliatedLogMonomializationOutsideOpenCase p n k`. For `n ≥ 1` it does not contain the trivial valuation, and it does not contain the valuations with residue transcendence degree at least 1. It contains the valuations of rank at least 2 with an algebraic residue field, and the valuations of rank 1 with rational rank `n`. -/
def FoliatedLogMonomializationOutsideOpenCaseAlgebraic : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E], Algebra.trdeg k E = n →
    ∀ (V : ValuationSubring E) [Algebra k V] [IsScalarTower k V E],
      Algebra.IsAlgebraic k (ResidueField V) → ¬ IsOpenCaseValuation n k V →
        FoliatedLogMonomializationAlong p k V

/-- **Foliated log monomialization for an algebraic residue field.** This is `FoliatedLogMonomialization p n k` for the valuations with a residue field that is algebraic over `k` only. -/
def FoliatedLogMonomializationResidueAlgebraic : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E], Algebra.trdeg k E = n →
    ∀ V : ValuationSubring E, IsResidueAlgebraic k V → FoliatedLogMonomializationAlong p k V

/-- **The monomial step for an algebraic residue field.** This is `MonomialInseparableStep p n k` for the valuations `W` with a residue field that is algebraic over `k` only.

It is weaker than `MonomialInseparableStep p n k`. The library proves it for each prime `p` and each field `k` of characteristic `p` in `Singularity.monomialInseparableStepResidueAlgebraic_of_prime` (`Singularity/Valuation/ToricChartRegularProof.lean`). -/
def MonomialInseparableStepResidueAlgebraic : Prop :=
  ∀ (E E' : Type u) [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
    [IsScalarTower k E E'], Algebra.trdeg k E = n → finrank E E' = p → IsPurelyInseparable E E' →
      ∀ (W : ValuationSubring E'), IsResidueAlgebraic k W → ∀ (A : Subalgebra k E),
        (∀ a ∈ A, a ∈ W.comap (algebraMap E E')) → IsAffineModel A →
          ∀ _ : IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring),
            ∀ θ : E', θ ∉ Set.range (algebraMap E E') →
              ∀ f : centerSubring (W.comap (algebraMap E E')) A.toSubring,
                algebraMap E E' (f : E) = θ ^ p → IsMonomialModPow p f →
                  HasRegularCenter k W (algebraMap E E' '' (A : Set E))

/-- **The step of degree `p` for an algebraic residue field.** This is `RegularCenterInseparableStep p n k` for the valuations `W` with a residue field that is algebraic over `k` only. -/
def RegularCenterInseparableStepResidueAlgebraic [CharP k p] : Prop :=
  ∀ (E E' : Type u) [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
    [IsScalarTower k E E'], Algebra.trdeg k E = n → finrank E E' = p → IsPurelyInseparable E E' →
      ∀ (W : ValuationSubring E'), IsResidueAlgebraic k W → ∀ s : Finset E,
        HasRegularCenter k (W.comap (algebraMap E E')) (s : Set E) →
          HasRegularCenter k W (algebraMap E E' '' (s : Set E))

end Hypothesis

section Weaker

variable {p n : ℕ} {k : Type v} [Field k]

/-- **The new hypothesis is weaker.** `FoliatedLogMonomializationOutsideOpenCase p n k` gives `FoliatedLogMonomializationOutsideOpenCaseAlgebraic p n k`. -/
theorem foliatedLogMonomializationOutsideOpenCaseAlgebraic_of_outsideOpenCase
    (h : FoliatedLogMonomializationOutsideOpenCase.{u} p n k) :
    FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p n k :=
  fun E _ _ htr V _ _ _ hV => h E htr V hV

/-- **The new monomial step is weaker.** `MonomialInseparableStep p n k` gives `MonomialInseparableStepResidueAlgebraic p n k`. -/
theorem monomialInseparableStepResidueAlgebraic_of_monomialInseparableStep
    (h : MonomialInseparableStep.{u} p n k) : MonomialInseparableStepResidueAlgebraic.{u} p n k :=
  fun E E' _ _ _ _ _ _ htr hfin hpi W _ => h E E' htr hfin hpi W

/-- **Problem W and the new hypothesis give foliated log monomialization for an algebraic residue field.** Let `V` be a valuation of `E/k` with an affine model `A ⊆ V`. Then `k ⊆ V`. If `V` is a valuation of Statement 3, then Problem W gives the new model. If not, then `FoliatedLogMonomializationOutsideOpenCaseAlgebraic` gives it. -/
theorem foliatedLogMonomializationResidueAlgebraic_of_problemW (hW : ProblemW.{u} p n k)
    (hout : FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p n k) :
    FoliatedLogMonomializationResidueAlgebraic.{u} p n k := by
  intro E _ _ htr V hV A hAV
  let : Algebra k V :=
    ((algebraMap k E).codRestrict V fun c => hAV _ (A.algebraMap_mem c)).toAlgebra
  have : IsScalarTower k V E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  by_cases hO : IsOpenCaseValuation n k V
  · exact hW E htr V hO A hAV
  · exact hout E htr V ((isResidueAlgebraic_iff V).1 hV) hO A hAV

end Weaker

section Step

/-- **Foliated log monomialization gives the step of degree `p`, for an algebraic residue field.** This is `regularCenterInseparableStep_of_foliatedLogMonomialization` with the restriction to valuations with a residue field that is algebraic over `k`. The valuation `W ∩ E` has this property because `W` has it. -/
theorem regularCenterInseparableStepResidueAlgebraic_of_foliated (p n : ℕ)
    [hp : Fact p.Prime] {k : Type v} [Field k] [CharP k p]
    (hfol : FoliatedLogMonomializationResidueAlgebraic.{u} p n k)
    (hmono : MonomialInseparableStepResidueAlgebraic.{u} p n k) :
    RegularCenterInseparableStepResidueAlgebraic.{u} p n k := by
  intro E E' _ _ _ _ _ _ htr hfin hpi W hW s h
  obtain ⟨A, hAV, hA, hsA, hreg⟩ := (hasRegularCenter_iff_centerSubring _ _).1 h
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  have : CharP E' p := charP_of_injective_algebraMap (algebraMap k E').injective p
  have : ExpChar E' p := ExpChar.prime hp.out
  obtain ⟨θ₀, hθ₀⟩ := exists_not_mem_range_of_finrank_eq_prime hp.out hfin
  obtain ⟨y, hy⟩ := pow_mem_range_of_finrank_eq hfin θ₀
  have : IsFractionRing A E := hA.2
  obtain ⟨θ, hθ, f, hfA, hf⟩ := exists_pow_eq_mem_subalgebra hp.out.ne_zero A hθ₀ hy
  have hnot := not_exists_pow_eq_of_pow_eq hθ hf
  obtain ⟨A', hAA', hA'V, hA', hreg', f', rfl, t, ht, c, hc⟩ :=
    hfol E htr (W.comap (algebraMap E E')) (hW.comap (E := E)) A hAV hA hreg f hfA hnot
  have hc' : (f' : E) = ∑ i, c i ^ p * (t : E) ^ (i : ℕ) := hc
  obtain ⟨θ', hθ', -⟩ := exists_pow_eq_of_eq_sum hc' hnot hf.symm
  have hθ'E : θ' ∉ Set.range (algebraMap E E') := by
    rintro ⟨z, rfl⟩
    refine not_exists_pow_eq_of_eq_sum hc' hnot ⟨z, (algebraMap E E').injective ?_⟩
    rw [map_pow, hθ']
  refine (hmono E E' htr hfin hpi W hW A' hA'V hA' hreg' θ' hθ'E t hθ'.symm
    (ht.isMonomialModPow hp.out.ne_zero)).mono ?_
  exact Set.image_mono fun x hx => hAA' (hsA hx)

end Step

section Towers

variable (p n : ℕ) [hp : Fact p.Prime] {k : Type v} [Field k] [CharP k p]

attribute [local instance] isScalarTower_intermediateField

/-- **Regular centres along a purely inseparable tower, for an algebraic residue field.** This is `hasRegularCenter_of_isPurelyInseparable` with the step `RegularCenterInseparableStepResidueAlgebraic p n k` and a valuation `W` of `L` with a residue field that is algebraic over `k`. Each step of the tower uses the restriction of `W` to an intermediate field, and this restriction has the same property. -/
theorem hasRegularCenter_of_isPurelyInseparable_residueAlgebraic
    (hstep : RegularCenterInseparableStepResidueAlgebraic.{u} p n k)
    {K L : Type u} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsPurelyInseparable K L]
    (hK : Algebra.trdeg k K = n) (W : ValuationSubring L) (hW : IsResidueAlgebraic k W)
    (s : Finset K) (h : HasRegularCenter k (W.comap (algebraMap K L)) (s : Set K)) :
    HasRegularCenter k W (algebraMap K L '' (s : Set K)) := by
  classical
  suffices H : ∀ d : ℕ, ∀ (K : Type u) [Field K] [Algebra k K] [Algebra K L]
      [IsScalarTower k K L] [FiniteDimensional K L] [IsPurelyInseparable K L], finrank K L = d →
        Algebra.trdeg k K = n → ∀ s : Finset K,
          HasRegularCenter k (W.comap (algebraMap K L)) (s : Set K) →
            HasRegularCenter k W (algebraMap K L '' (s : Set K)) from H _ K rfl hK s h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ _ _ _ _ hd hK s h
  by_cases hbot : (⊥ : IntermediateField K L) = ⊤
  · exact hasRegularCenter_of_bot_eq_top hbot W h
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨r, E, θ, hE0, hEr, hstepE⟩ := exists_purelyInseparable_tower_from (K := K) p W ⊥
  have hr : r ≠ 0 := by
    rintro rfl
    exact hbot (hE0.symm.trans hEr)
  set M := E 1
  have hM : finrank K M = p := by
    obtain ⟨-, -, -, hrel, -⟩ := hstepE 0 (by omega)
    rwa [hE0, relfinrank_bot_left] at hrel
  have hmul : finrank K M * finrank M L = finrank K L := Module.finrank_mul_finrank K M L
  have hpos : 0 < finrank M L := Module.finrank_pos
  have hlt : finrank M L < d := by
    rw [← hd, ← hmul, hM]
    exact lt_mul_of_one_lt_left hpos hp.out.one_lt
  have hMtr : Algebra.trdeg k M = n := by rw [trdeg_eq_of_finiteDimensional (K := K), hK]
  have hWM : HasRegularCenter k (W.comap (algebraMap M L)) (algebraMap K M '' (s : Set K)) := by
    refine hstep K M hK hM inferInstance _ (hW.comap (E := M)) s ?_
    rwa [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  rw [← Finset.coe_image] at hWM
  have h' := ih _ hlt M rfl hMtr _ hWM
  have hcomp : (fun x => algebraMap M L (algebraMap K M x)) = algebraMap K L :=
    funext fun x => (IsScalarTower.algebraMap_apply K M L x).symm
  rwa [Finset.coe_image, Set.image_image, hcomp] at h'

end Towers

section Reduction

/-- **Local uniformization over a perfect field, for an algebraic residue field.** Let `k` be a perfect field of characteristic `p`, let `K` be a function field over `k` with `trdeg_k K = n`, and let `V` be a valuation of `K/k` with a residue field that is algebraic over `k`. Assume the theorem of Temkin (`localUniformization_inseparable`) and `RegularCenterInseparableStepResidueAlgebraic p n k`. These are explicit hypotheses that the library does not prove. Then `V` has local uniformization over `k`. The proof is the proof of `hasLocalUniformization_of_regularCenterInseparableStep`. -/
theorem hasLocalUniformization_of_regularCenterInseparableStepResidueAlgebraic (p n : ℕ)
    [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectField k]
    (htem : localUniformization_inseparable.{u})
    (hstep : RegularCenterInseparableStepResidueAlgebraic.{u} p n k)
    {K : Type u} [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = n) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (hV : IsResidueAlgebraic k V) : HasLocalUniformization k V := by
  classical
  intro s hs
  obtain ⟨L, _, _, _, _, hfin, hpi, W, hWV, h⟩ := htem k K hK V s hs
  obtain ⟨N, K₀, hK₀, h₀⟩ := exists_intermediateField_hasRegularCenter_of_isPurelyInseparable p h
  rw [hWV] at h₀
  have : CharP K₀ p := charP_of_injective_algebraMap (algebraMap k K₀).injective p
  have : ExpChar K₀ p := ExpChar.prime hp.out
  have hpi₀ : IsPurelyInseparable K₀ K :=
    (isPurelyInseparable_iff_pow_mem K₀ p).2 fun x => ⟨N, ⟨⟨_, hK₀ x⟩, rfl⟩⟩
  have : FiniteDimensional K₀ K := finiteDimensional_of_isFunctionField hK K₀
  have htr₀ : Algebra.trdeg k K₀ = n := by
    rw [← trdeg_eq_of_finiteDimensional (K := K₀) (M := K), htr]
  have h₁ := hasRegularCenter_of_isPurelyInseparable_residueAlgebraic p n hstep htr₀ V hV _ h₀
  have h₂ := h₁.union_of_pow_mem s fun x hx => ⟨p ^ N, pow_ne_zero _ hp.out.ne_zero, by
    rw [Finset.coe_image, Set.image_image]
    exact ⟨x, hx, rfl⟩⟩
  exact h₂.mono Set.subset_union_right

/-- **Local uniformization in transcendence degree 4 over perfect fields, with weaker hypotheses.** Fix a prime `p`. Assume, for each perfect field `k` of characteristic `p`, Problem W in transcendence degree 4, `FoliatedLogMonomializationOutsideOpenCaseAlgebraic p 4 k` and `MonomialInseparableStepResidueAlgebraic p 4 k`. Assume the theorem of Temkin, `LocalUniformizationTrdegTwo` and `localUniformization_three`. Then `LocalUniformizationPerfectInDim p 4` holds.

Let `V` be a valuation of `K/k`. If the residue field of `V` is not algebraic over `k`, then local uniformization in transcendence degree at most 3 gives local uniformization of `V` (`hasLocalUniformization_of_residueTrdeg_ne_zero`). If it is algebraic over `k`, then the theorem of Temkin and the step of degree `p` give it. -/
theorem localUniformizationPerfectInDim_four_of_problemW_residueAlgebraic (p : ℕ) (hp : p.Prime)
    (hW : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], ProblemW.{u} p 4 k)
    (hout : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepResidueAlgebraic.{u} p 4 k)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    LocalUniformizationPerfectInDim.{u} p 4 := by
  have : Fact p.Prime := ⟨hp⟩
  intro k K _ _ _ _ _ hK htr V _ _
  by_cases h0 : residueTrdeg k V = 0
  · refine hasLocalUniformization_of_regularCenterInseparableStepResidueAlgebraic p 4 htem
      (regularCenterInseparableStepResidueAlgebraic_of_foliated p 4
        (foliatedLogMonomializationResidueAlgebraic_of_problemW (hW k) (hout k)) (hmono k))
      hK htr V ?_
    exact (isResidueAlgebraic_iff V).2 ((residueTrdeg_eq_zero_iff V).1 h0)
  · refine hasLocalUniformization_of_residueTrdeg_ne_zero (p := p) (fun m hm => ?_) hK htr V h0
    interval_cases m
    · exact localUniformizationInDim_zero p
    · exact localUniformizationInDim_one p
    · intro k K _ _ _ _ hK htr V _ _
      exact htwo k K hK htr V
    · exact hthree p hp

/-- **Resolution in dimension 4 from Problem W, with weaker hypotheses.** This is `resolutionDimFourCharP_of_problemW` with `FoliatedLogMonomializationOutsideOpenCase` replaced by the weaker `FoliatedLogMonomializationOutsideOpenCaseAlgebraic`, and `MonomialInseparableStep` replaced by the weaker `MonomialInseparableStepResidueAlgebraic`. The other hypotheses are the same. The library does not prove these hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_residueAlgebraic
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepResidueAlgebraic.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} := by
  intro p hp
  refine hpatch p hp fun n hn => ?_
  interval_cases n
  · exact localUniformizationInDim_zero p
  · exact localUniformizationInDim_one p
  · intro k K _ _ _ _ hK htr V _ _
    exact htwo k K hK htr V
  · exact hthree p hp
  · exact hperf p hp (localUniformizationPerfectInDim_four_of_problemW_residueAlgebraic p hp
      (hW p hp) (hout p hp) htem (hmono p hp) htwo hthree)

/-- **The old main reduction follows from the new one.** The hypotheses of `resolutionDimFourCharP_of_problemW` give the hypotheses of `resolutionDimFourCharP_of_problemW_residueAlgebraic`. -/
example
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCase.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStep.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_residueAlgebraic hW
    (fun p hp k _ _ _ => foliatedLogMonomializationOutsideOpenCaseAlgebraic_of_outsideOpenCase
      (hout p hp k))
    htem
    (fun p hp k _ _ _ => monomialInseparableStepResidueAlgebraic_of_monomialInseparableStep
      (hmono p hp k))
    hperf htwo hthree hpatch

end Reduction

end Singularity
