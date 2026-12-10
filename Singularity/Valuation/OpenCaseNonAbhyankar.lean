/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.PerfectUniformization
import Singularity.Valuation.CompositeValuation
import Singularity.Valuation.OpenCaseResidueAlgebraic
import Singularity.Valuation.UniformizationCorollaries

/-!
# The main reduction needs foliated log monomialization only for valuations that are not Abhyankar

The theorem `Singularity.resolutionDimFourCharP_of_problemW_residueAlgebraic` of `Singularity/Valuation/OpenCaseResidueAlgebraic.lean` has the hypothesis `FoliatedLogMonomializationOutsideOpenCaseAlgebraic p 4 k`. It asks for foliated log monomialization along each valuation `V` with a residue field that is algebraic over `k` and that is not in the class of Problem W. This class contains the Abhyankar valuations: the valuations of rational rank 4 with an algebraic residue field.

This file removes the Abhyankar valuations from the hypothesis. It replaces them by the theorem of Knaf and Kuhlmann [KK05] (`localUniformization_abhyankar`). The library proves that theorem (`Singularity.localUniformization_abhyankar_holds` in `Singularity/Monomialization/Abhyankar/PerfectUniformization.lean`), so it is not a hypothesis here.

The argument has two parts.

1. Let `V` be an Abhyankar valuation of `K/k`, with `k` perfect. Then `V` has local uniformization directly, by the theorem of Knaf and Kuhlmann (`Singularity.hasLocalUniformization_of_isAbhyankarValuation_of_perfectField` of `Singularity/Valuation/UniformizationCorollaries.lean`).
2. Let `V` be a valuation that is not Abhyankar, with a residue field that is algebraic over `k`. Then the rational rank of `V` is less than `trdeg_k K` (`Singularity.IsBelowAbhyankar`). The route through the theorem of Temkin uses the restrictions of `V` to subfields `M` of `K` with `K/M` finite. The value group of a restriction is a subgroup of the value group of `V` (`Singularity.rationalRank_comap_le`), and `trdeg_k M = trdeg_k K`. So each restriction is also not Abhyankar (`Singularity.IsBelowAbhyankar.comap`). Thus foliated log monomialization is necessary only along valuations that are not Abhyankar.

## Main definitions

* `Singularity.IsBelowAbhyankar`: the rational rank of `V` is less than the transcendence degree of `E` over `k`. The definition does not use an algebra structure on `V`. For a residue field that is algebraic over `k`, it is the negation of `IsAbhyankarValuation`.
* `Singularity.FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar`: `FoliatedLogMonomializationOutsideOpenCaseAlgebraic` for valuations that are not Abhyankar only. This is a hypothesis.
* `Singularity.FoliatedLogMonomializationNonAbhyankar` and `Singularity.RegularCenterInseparableStepNonAbhyankar`: foliated log monomialization and the step of degree `p` for these valuations only.

## Main results

* `Singularity.rationalRank_comap_le`: the rational rank of the restriction of a valuation to a subfield is at most the rational rank of the valuation.
* `Singularity.isBelowAbhyankar_iff_not_isAbhyankarValuation`: for a residue field that is algebraic over `k`, `IsBelowAbhyankar` is the negation of `IsAbhyankarValuation`.
* `Singularity.IsBelowAbhyankar.comap`: the property passes to a subfield with the same transcendence degree.
* `Singularity.ringKrullDim_ne_one_of_outsideOpenCaseNonAbhyankar`: each valuation of the new hypothesis has a rank that is not 1.
* `Singularity.foliatedLogMonomializationOutsideOpenCaseNonAbhyankar_of_outsideOpenCaseAlgebraic`: the new hypothesis is weaker than the old one.
* `Singularity.localUniformizationPerfectInDim_four_of_problemW_nonAbhyankar`: local uniformization in transcendence degree 4 over perfect fields, from the new hypothesis. The theorem of Knaf and Kuhlmann is proved, so it is not a hypothesis.
* `Singularity.resolutionDimFourCharP_of_problemW_nonAbhyankar`: the main reduction with the new hypothesis.

## What is not proved

The hypotheses of `Singularity.resolutionDimFourCharP_of_problemW_nonAbhyankar` are not proved. The new theorem has the same hypotheses as `Singularity.resolutionDimFourCharP_of_problemW_residueAlgebraic`, with a weaker outside hypothesis. The part of the old outside hypothesis for the Abhyankar valuations is replaced by the theorem of Knaf and Kuhlmann, `localUniformization_abhyankar`, which the library proves (`Singularity.localUniformization_abhyankar_holds`). So the gain is a smaller open part (`FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar`). The file does not show that the new hypothesis and `localUniformization_abhyankar` give the old hypothesis: the theorem of Knaf and Kuhlmann gives local uniformization, not foliated log monomialization. It shows that they give the statement that the main reduction needs, `LocalUniformizationPerfectInDim p 4`. This file does not prove resolution in dimension 4.

The open part contains the valuations of rank not 1 with a residue field that is algebraic over `k` and a rational rank less than 4. This file proves only that the rank is not 1. On paper, in transcendence degree 4, the rank is 2 or 3: the rank is not 0 because the residue field is algebraic, and the rank is at most the rational rank, which is less than 4. The file `Singularity/Valuation/OpenCaseRankOne.lean` removes this hypothesis from the main reduction with the reduction to rank 1 of Novacoski and Spivakovsky.

## References

* Volume 5, Theorem 2.2.1 of the handbook (the theorem of Knaf and Kuhlmann).
* Volume 9, Section 3.35 of the handbook (Problem W).
* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. École Norm. Sup. 38 (2005).
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013).
-/

open IntermediateField Module Polynomial IsLocalRing

universe u v

namespace Singularity

section RationalRank

/-- **The rational rank of a restriction is at most the rational rank.** Let `f : E → E'` be a map of fields and let `W` be a valuation subring of `E'`. The value group of `W ∩ E` is a subgroup of the value group of `W`, so the rank of `W ∩ E` over `ℤ` is at most the rank of `W`.

The map of value groups is the map `Eˣ → Γ_W`, `x ↦ v_W(f(x))`. Its kernel is the group of units of `W ∩ E`, which is the kernel of `x ↦ v_{W ∩ E}(x)`. -/
theorem rationalRank_comap_le {E E' : Type u} [Field E] [Field E'] (f : E →+* E')
    (W : ValuationSubring E') : rationalRank (W.comap f) ≤ rationalRank W := by
  set W' := W.comap f
  let a : Eˣ →* W'.ValueGroupˣ := Units.map W'.valuation.toMonoidWithZeroHom.toMonoidHom
  let b : Eˣ →* W.ValueGroupˣ :=
    Units.map (W.valuation.toMonoidWithZeroHom.toMonoidHom.comp f.toMonoidHom)
  have ha : Function.Surjective a := by
    intro γ
    obtain ⟨x, hx⟩ := W'.valuation_surjective γ
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact γ.ne_zero (by rw [← hx, map_zero])
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩
  have hker : a.ker = b.ker := by
    ext x
    have hfx : f x ≠ 0 := (map_ne_zero f).2 x.ne_zero
    have e1 : a x = 1 ↔ W'.valuation (x : E) = 1 := Units.ext_iff
    have e2 : b x = 1 ↔ W.valuation (f x) = 1 := Units.ext_iff
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, e1, e2,
      ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ x.ne_zero,
      ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ hfx, ValuationSubring.mem_comap,
      ValuationSubring.mem_comap, map_inv₀]
  let ψ : W'.ValueGroupˣ →* W.ValueGroupˣ :=
    (QuotientGroup.kerLift b).comp ((QuotientGroup.quotientMulEquivOfEq hker).toMonoidHom.comp
      (QuotientGroup.quotientKerEquivOfSurjective a ha).symm.toMonoidHom)
  have hψ : Function.Injective ψ :=
    (QuotientGroup.kerLift_injective b).comp ((QuotientGroup.quotientMulEquivOfEq hker).injective.comp
      (QuotientGroup.quotientKerEquivOfSurjective a ha).symm.injective)
  rw [rationalRank_eq_rank_int, rationalRank_eq_rank_int]
  exact LinearMap.rank_le_of_injective (MonoidHom.toAdditive ψ).toIntLinearMap hψ

end RationalRank

section Below

variable (k : Type*) [Field k] {E : Type*} [Field E] [Algebra k E]

/-- **The rational rank is less than the transcendence degree.** The rational rank of the valuation subring `V` of `E` is less than `trdeg_k E`. The definition does not use an algebra structure on `V`, so it applies to the restriction of `V` to each subfield. For a residue field that is algebraic over `k`, it says that `V` is not an Abhyankar valuation (`Singularity.isBelowAbhyankar_iff_not_isAbhyankarValuation`). -/
def IsBelowAbhyankar (V : ValuationSubring E) : Prop :=
  rationalRank V < Algebra.trdeg k E

variable {k}

/-- **A valuation with an algebraic residue field is Abhyankar if and only if its rational rank is the transcendence degree.** Let `V` be a valuation of `E/k` with a residue field that is algebraic over `k`. Then `IsBelowAbhyankar k V` holds if and only if `V` is not an Abhyankar valuation. The direction from right to left uses the inequality of Abhyankar (`Singularity.abhyankar_inequality`). -/
theorem isBelowAbhyankar_iff_not_isAbhyankarValuation (V : ValuationSubring E) [Algebra k V]
    [IsScalarTower k V E] (hV : Algebra.IsAlgebraic k (ResidueField V)) :
    IsBelowAbhyankar k V ↔ ¬ IsAbhyankarValuation k V := by
  have h0 : Algebra.trdeg k (ResidueField V) = 0 := trdeg_eq_zero_iff.2 hV
  have hle : rationalRank V ≤ Algebra.trdeg k E := by
    have h := abhyankar_inequality V (k := k)
    rwa [h0, add_zero] at h
  rw [IsAbhyankarValuation, h0, add_zero]
  exact ⟨fun h => h.ne, fun h => lt_of_le_of_ne hle h⟩

/-- **The property passes to a subfield with the same transcendence degree.** Let `E → E'` be a map of extensions of `k` with `trdeg_k E' = trdeg_k E`, for example a finite extension. If the rational rank of `W` is less than `trdeg_k E'`, then the rational rank of `W ∩ E` is less than `trdeg_k E`. -/
theorem IsBelowAbhyankar.comap {E E' : Type u} [Field E] [Field E'] [Algebra k E] [Algebra k E']
    [Algebra E E'] {W : ValuationSubring E'} (h : IsBelowAbhyankar k W)
    (htr : Algebra.trdeg k E' = Algebra.trdeg k E) :
    IsBelowAbhyankar k (W.comap (algebraMap E E')) :=
  (rationalRank_comap_le _ W).trans_lt (h.trans_eq htr)

end Below

section Hypothesis

variable (p n : ℕ) (k : Type v) [Field k]

/-- **Foliated log monomialization outside the class of Problem W, for an algebraic residue field and a valuation that is not Abhyankar.** Let `E` be an extension of `k` with `trdeg_k E = n`, and let `V` be a valuation of `E/k` with a residue field that is algebraic over `k`. If `V` is not an Abhyankar valuation and not a valuation of Statement 3 of `Singularity/Valuation/OpenCaseDimFour.lean`, then foliated log monomialization holds along `V`.

This is a hypothesis. The library does not prove it. It is weaker than `FoliatedLogMonomializationOutsideOpenCaseAlgebraic p n k`. It contains only valuations of rank not 1 (`Singularity.ringKrullDim_ne_one_of_outsideOpenCaseNonAbhyankar`), with an algebraic residue field and a rational rank less than `n`. -/
def FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E], Algebra.trdeg k E = n →
    ∀ (V : ValuationSubring E) [Algebra k V] [IsScalarTower k V E],
      Algebra.IsAlgebraic k (ResidueField V) → ¬ IsAbhyankarValuation k V →
        ¬ IsOpenCaseValuation n k V → FoliatedLogMonomializationAlong p k V

/-- **Foliated log monomialization for valuations that are not Abhyankar.** This is `FoliatedLogMonomialization p n k` for the valuations with a residue field that is algebraic over `k` and a rational rank less than `n` only. -/
def FoliatedLogMonomializationNonAbhyankar : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E], Algebra.trdeg k E = n →
    ∀ V : ValuationSubring E, IsResidueAlgebraic k V → IsBelowAbhyankar k V →
      FoliatedLogMonomializationAlong p k V

/-- **The step of degree `p` for valuations that are not Abhyankar.** This is `RegularCenterInseparableStepResidueAlgebraic p n k` for the valuations `W` with a rational rank less than `n` only. -/
def RegularCenterInseparableStepNonAbhyankar [CharP k p] : Prop :=
  ∀ (E E' : Type u) [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
    [IsScalarTower k E E'], Algebra.trdeg k E = n → finrank E E' = p → IsPurelyInseparable E E' →
      ∀ (W : ValuationSubring E'), IsResidueAlgebraic k W → IsBelowAbhyankar k W →
        ∀ s : Finset E, HasRegularCenter k (W.comap (algebraMap E E')) (s : Set E) →
          HasRegularCenter k W (algebraMap E E' '' (s : Set E))

end Hypothesis

section Weaker

variable {p n : ℕ} {k : Type v} [Field k]

/-- **The open part has rank not 1.** Let `V` be a valuation of `E/k` with `trdeg_k E = n` and a residue field that is algebraic over `k`. If `V` is not an Abhyankar valuation and not a valuation of Statement 3, then the Krull dimension of `V` is not 1. A valuation of rank 1 with these properties is a valuation of Statement 3. -/
theorem ringKrullDim_ne_one_of_outsideOpenCaseNonAbhyankar {E : Type u} [Field E] [Algebra k E]
    (htr : Algebra.trdeg k E = n) (V : ValuationSubring E) [Algebra k V] [IsScalarTower k V E]
    (hV : Algebra.IsAlgebraic k (ResidueField V)) (hA : ¬ IsAbhyankarValuation k V)
    (hO : ¬ IsOpenCaseValuation n k V) : ringKrullDim V ≠ 1 := fun h1 =>
  hO ⟨h1, hV, ((isBelowAbhyankar_iff_not_isAbhyankarValuation V hV).2 hA).trans_eq htr⟩

/-- **The new hypothesis is weaker.** `FoliatedLogMonomializationOutsideOpenCaseAlgebraic p n k` gives `FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar p n k`. -/
theorem foliatedLogMonomializationOutsideOpenCaseNonAbhyankar_of_outsideOpenCaseAlgebraic
    (h : FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p n k) :
    FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar.{u} p n k :=
  fun E _ _ htr V _ _ hV _ hO => h E htr V hV hO

/-- **The new hypothesis is weaker than the original one.** `FoliatedLogMonomializationOutsideOpenCase p n k` gives `FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar p n k`. -/
theorem foliatedLogMonomializationOutsideOpenCaseNonAbhyankar_of_outsideOpenCase
    (h : FoliatedLogMonomializationOutsideOpenCase.{u} p n k) :
    FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar.{u} p n k :=
  foliatedLogMonomializationOutsideOpenCaseNonAbhyankar_of_outsideOpenCaseAlgebraic
    (foliatedLogMonomializationOutsideOpenCaseAlgebraic_of_outsideOpenCase h)

/-- **Problem W and the new hypothesis give foliated log monomialization for valuations that are not Abhyankar.** Let `V` be a valuation of `E/k` with an affine model `A ⊆ V`. Then `k ⊆ V`. If `V` is a valuation of Statement 3, then Problem W gives the new model. If not, then `V` is not an Abhyankar valuation, and `FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar` gives it. -/
theorem foliatedLogMonomializationNonAbhyankar_of_problemW (hW : ProblemW.{u} p n k)
    (hout : FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar.{u} p n k) :
    FoliatedLogMonomializationNonAbhyankar.{u} p n k := by
  intro E _ _ htr V hV hB A hAV
  let : Algebra k V :=
    ((algebraMap k E).codRestrict V fun c => hAV _ (A.algebraMap_mem c)).toAlgebra
  have : IsScalarTower k V E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  by_cases hO : IsOpenCaseValuation n k V
  · exact hW E htr V hO A hAV
  · have hVa := (isResidueAlgebraic_iff V).1 hV
    exact hout E htr V hVa ((isBelowAbhyankar_iff_not_isAbhyankarValuation V hVa).1 hB) hO A hAV

end Weaker

section Step

/-- **Foliated log monomialization gives the step of degree `p`, for valuations that are not Abhyankar.** This is `regularCenterInseparableStepResidueAlgebraic_of_foliated` with the restriction to valuations with a rational rank less than `n`. The valuation `W ∩ E` has this property because `W` has it and `E'/E` is finite (`Singularity.IsBelowAbhyankar.comap`). -/
theorem regularCenterInseparableStepNonAbhyankar_of_foliated (p n : ℕ)
    [hp : Fact p.Prime] {k : Type v} [Field k] [CharP k p]
    (hfol : FoliatedLogMonomializationNonAbhyankar.{u} p n k)
    (hmono : MonomialInseparableStepResidueAlgebraic.{u} p n k) :
    RegularCenterInseparableStepNonAbhyankar.{u} p n k := by
  intro E E' _ _ _ _ _ _ htr hfin hpi W hW hB s h
  have : FiniteDimensional E E' := Module.finite_of_finrank_pos (hfin ▸ hp.out.pos)
  have htr' : Algebra.trdeg k E' = Algebra.trdeg k E := trdeg_eq_of_finiteDimensional (K := E)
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
    hfol E htr (W.comap (algebraMap E E')) (hW.comap (E := E)) (hB.comap htr') A hAV hA hreg f
      hfA hnot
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

/-- **Regular centres along a purely inseparable tower, for valuations that are not Abhyankar.** This is `hasRegularCenter_of_isPurelyInseparable_residueAlgebraic` with the step `RegularCenterInseparableStepNonAbhyankar p n k` and a valuation `W` of `L` with a rational rank less than `n = trdeg_k L`. Each step of the tower uses the restriction of `W` to an intermediate field `M`. Its rational rank is at most the rational rank of `W` (`Singularity.rationalRank_comap_le`), and `trdeg_k M = n`. -/
theorem hasRegularCenter_of_isPurelyInseparable_nonAbhyankar
    (hstep : RegularCenterInseparableStepNonAbhyankar.{u} p n k)
    {K L : Type u} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsPurelyInseparable K L]
    (hK : Algebra.trdeg k K = n) (W : ValuationSubring L) (hW : IsResidueAlgebraic k W)
    (hB : IsBelowAbhyankar k W)
    (s : Finset K) (h : HasRegularCenter k (W.comap (algebraMap K L)) (s : Set K)) :
    HasRegularCenter k W (algebraMap K L '' (s : Set K)) := by
  classical
  have hBn : rationalRank W < n := by
    have hL : Algebra.trdeg k L = n := by rw [trdeg_eq_of_finiteDimensional (K := K), hK]
    exact hB.trans_eq hL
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
  have hBM : IsBelowAbhyankar k (W.comap (algebraMap M L)) :=
    ((rationalRank_comap_le _ W).trans_lt hBn).trans_eq hMtr.symm
  have hWM : HasRegularCenter k (W.comap (algebraMap M L)) (algebraMap K M '' (s : Set K)) := by
    refine hstep K M hK hM inferInstance _ (hW.comap (E := M)) hBM s ?_
    rwa [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  rw [← Finset.coe_image] at hWM
  have h' := ih _ hlt M rfl hMtr _ hWM
  have hcomp : (fun x => algebraMap M L (algebraMap K M x)) = algebraMap K L :=
    funext fun x => (IsScalarTower.algebraMap_apply K M L x).symm
  rwa [Finset.coe_image, Set.image_image, hcomp] at h'

end Towers

section Reduction

/-- **Local uniformization over a perfect field, for valuations that are not Abhyankar.** Let `k` be a perfect field of characteristic `p`, let `K` be a function field over `k` with `trdeg_k K = n`, and let `V` be a valuation of `K/k` with a residue field that is algebraic over `k` and a rational rank less than `n`. Assume the theorem of Temkin (`localUniformization_inseparable`) and `RegularCenterInseparableStepNonAbhyankar p n k`. These are explicit hypotheses that the library does not prove. Then `V` has local uniformization over `k`. The proof is the proof of `hasLocalUniformization_of_regularCenterInseparableStepResidueAlgebraic`. -/
theorem hasLocalUniformization_of_regularCenterInseparableStepNonAbhyankar (p n : ℕ)
    [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectField k]
    (htem : localUniformization_inseparable.{u})
    (hstep : RegularCenterInseparableStepNonAbhyankar.{u} p n k)
    {K : Type u} [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = n) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (hV : IsResidueAlgebraic k V) (hB : IsBelowAbhyankar k V) : HasLocalUniformization k V := by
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
  have h₁ := hasRegularCenter_of_isPurelyInseparable_nonAbhyankar p n hstep htr₀ V hV hB _ h₀
  have h₂ := h₁.union_of_pow_mem s fun x hx => ⟨p ^ N, pow_ne_zero _ hp.out.ne_zero, by
    rw [Finset.coe_image, Set.image_image]
    exact ⟨x, hx, rfl⟩⟩
  exact h₂.mono Set.subset_union_right

/-- **Local uniformization in transcendence degree 4 over perfect fields, with the Abhyankar valuations removed from the hypothesis.** Fix a prime `p`. Assume, for each perfect field `k` of characteristic `p`, Problem W in transcendence degree 4, `FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar p 4 k` and `MonomialInseparableStepResidueAlgebraic p 4 k`. Assume the theorem of Temkin, `LocalUniformizationTrdegTwo` and `localUniformization_three`. The theorem of Knaf and Kuhlmann (`localUniformization_abhyankar`) is not a hypothesis: the library proves it (`Singularity.localUniformization_abhyankar_holds`). Then `LocalUniformizationPerfectInDim p 4` holds.

Let `V` be a valuation of `K/k`. If the residue field of `V` is not algebraic over `k`, then local uniformization in transcendence degree at most 3 gives local uniformization of `V` (`hasLocalUniformization_of_residueTrdeg_ne_zero`). If it is algebraic over `k` and `V` is an Abhyankar valuation, then the theorem of Knaf and Kuhlmann gives it. If it is algebraic over `k` and `V` is not an Abhyankar valuation, then the theorem of Temkin and the step of degree `p` give it. -/
theorem localUniformizationPerfectInDim_four_of_problemW_nonAbhyankar (p : ℕ) (hp : p.Prime)
    (hW : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], ProblemW.{u} p 4 k)
    (hout : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepResidueAlgebraic.{u} p 4 k)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    LocalUniformizationPerfectInDim.{u} p 4 := by
  have : Fact p.Prime := ⟨hp⟩
  intro k K _ _ _ _ _ hK htr V _ _
  by_cases h0 : residueTrdeg k V = 0
  · have hVa : Algebra.IsAlgebraic k (ResidueField V) := (residueTrdeg_eq_zero_iff V).1 h0
    by_cases hA : IsAbhyankarValuation k V
    · exact hasLocalUniformization_of_isAbhyankarValuation_of_perfectField
        localUniformization_abhyankar_holds hK V hA
    · exact hasLocalUniformization_of_regularCenterInseparableStepNonAbhyankar p 4 htem
        (regularCenterInseparableStepNonAbhyankar_of_foliated p 4
          (foliatedLogMonomializationNonAbhyankar_of_problemW (hW k) (hout k)) (hmono k))
        hK htr V ((isResidueAlgebraic_iff V).2 hVa)
        ((isBelowAbhyankar_iff_not_isAbhyankarValuation V hVa).2 hA)
  · refine hasLocalUniformization_of_residueTrdeg_ne_zero (p := p) (fun m hm => ?_) hK htr V h0
    interval_cases m
    · exact localUniformizationInDim_zero p
    · exact localUniformizationInDim_one p
    · intro k K _ _ _ _ hK htr V _ _
      exact htwo k K hK htr V
    · exact hthree p hp

/-- **Resolution in dimension 4 from Problem W, with the Abhyankar valuations removed from the outside hypothesis.** This is `resolutionDimFourCharP_of_problemW_residueAlgebraic` with `FoliatedLogMonomializationOutsideOpenCaseAlgebraic` replaced by the weaker `FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar`, The other hypotheses are the same. The theorem of Knaf and Kuhlmann (`localUniformization_abhyankar`) is used for the Abhyankar valuations, and the library proves it (`Singularity.localUniformization_abhyankar_holds`), so it is not a hypothesis. The library does not prove these hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_nonAbhyankar
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar.{u} p 4 k)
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
  · exact hperf p hp (localUniformizationPerfectInDim_four_of_problemW_nonAbhyankar p hp
      (hW p hp) (hout p hp) htem (hmono p hp) htwo hthree)

/-- **The previous main reduction gives the hypotheses of the new one.** The hypotheses of `resolutionDimFourCharP_of_problemW_residueAlgebraic` give the hypotheses of `resolutionDimFourCharP_of_problemW_nonAbhyankar`. -/
example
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
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_nonAbhyankar hW
    (fun p hp k _ _ _ =>
      foliatedLogMonomializationOutsideOpenCaseNonAbhyankar_of_outsideOpenCaseAlgebraic
        (hout p hp k))
    htem hmono hperf htwo hthree hpatch

end Reduction

end Singularity
