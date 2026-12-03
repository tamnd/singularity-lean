/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.AdjoinRootRegular
import Singularity.Valuation.LocalUniformizationCells
import Singularity.Valuation.OpenCaseNonAbhyankar
import Singularity.Valuation.OpenCasePatchFund4

/-!
# The main reduction without the outside hypothesis, from the reduction to rank 1

The theorem `Singularity.resolutionDimFourCharP_of_problemW_nonAbhyankar` of `Singularity/Valuation/OpenCaseNonAbhyankar.lean` has the hypothesis `hout : FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar p 4 k`. It asks for foliated log monomialization along each valuation `V` with an algebraic residue field, a rational rank less than 4, and `V` not in the class of Problem W. Such a valuation has a rank that is not 1 (`Singularity.ringKrullDim_ne_one_of_outsideOpenCaseNonAbhyankar`). On paper the rank is 2 or 3.

This file removes `hout` from the main reduction. It replaces it by the reduction of local uniformization to valuations of rank 1 of Novacoski and Spivakovsky [NS14, Theorem 1.1] (`Singularity.RankOneReductionOverField`). That theorem is published, but the library does not prove it. It is an explicit hypothesis here, in the same way as the theorem of Knaf and Kuhlmann is the hypothesis `localUniformization_abhyankar`.

The argument has three parts.

1. The part of `hout` for valuations of rank 1 is empty (`Singularity.foliatedLogMonomializationOutsideOpenCaseRankOne`): a valuation of rank 1 in its class is a valuation of Problem W.
2. Let `k` be perfect and let `V` be a valuation of rank 1 of a function field `K/k` with `trdeg_k K = n`. If the residue field of `V` is not algebraic, then local uniformization in lower transcendence degree gives local uniformization of `V`. If it is algebraic and `V` is Abhyankar, then the theorem of Knaf and Kuhlmann gives it. If not, then `V` is a valuation of Problem W, and the route through the theorem of Temkin gives it. This route restricts `V` to subfields `M` of `K` with `K/M` finite and purely inseparable. The restriction keeps the rank (`Singularity.ringKrullDim_comap_eq_of_isPurelyInseparable`): the valuation ring of `V` is integral over the valuation ring of the restriction, and an integral extension keeps the Krull dimension. So each restriction is again a valuation of Problem W, and Problem W is enough. The monomial step is needed only for these valuations (`Singularity.MonomialInseparableStepRankOne`).
3. [NS14, Theorem 1.1] then gives local uniformization of all valuations in transcendence degree 4 from local uniformization of the valuations of rank 1 in transcendence degree at most 4.

## Main definitions

* `Singularity.RankOneReductionOverField`: [NS14, Theorem 1.1] for local rings that are essentially of finite type over a field `k`, in the affine form of `HasLocalUniformization`. This is a hypothesis.
* `Singularity.FoliatedLogMonomializationOutsideOpenCaseRankOne`: the part of `hout` for valuations of rank 1.
* `Singularity.FoliatedLogMonomializationRankOne`, `Singularity.MonomialInseparableStepRankOne` and `Singularity.RegularCenterInseparableStepRankOne`: foliated log monomialization, the monomial step and the step of degree `p` for the valuations of rank 1 with an algebraic residue field and a rational rank less than `n`.

## Main results

* `Singularity.ringKrullDim_comap_eq_of_isPurelyInseparable`: the restriction of a valuation to a subfield `M` with `L/M` purely inseparable has the same rank.
* `Singularity.foliatedLogMonomializationOutsideOpenCaseRankOne`: the part of `hout` for valuations of rank 1 holds, because it is empty.
* `Singularity.foliatedLogMonomializationRankOne_of_problemW`: Problem W alone gives foliated log monomialization along the valuations of rank 1 of the route.
* `Singularity.hasLocalUniformization_of_ringKrullDim_eq_one_of_problemW`: over a perfect field, local uniformization of a valuation of rank 1, without `hout`.
* `Singularity.localUniformizationPerfectInDim_four_of_problemW_rankOneReduction`: `LocalUniformizationPerfectInDim p 4` without `hout`, with [NS14] as a hypothesis.
* `Singularity.hasLocalUniformization_of_outsideOpenCaseNonAbhyankar_of_rankOneReduction`: each valuation of a function field over a perfect field in the class of `hout` has local uniformization, without `hout`. The hypotheses of the class are not used.
* `Singularity.resolutionDimFourCharP_of_problemW_rankOneReduction` and `Singularity.resolutionDimFourCharP_of_problemW_rankOneReduction_fund4`: the main reduction without `hout`, with `hpatch` or with the `Fund_4` form of `hpatch`.
* `Singularity.rankOneReductionInDim_of_rankOneReductionOverField`: the form of this file gives the form `Singularity.RankOneReductionInDim` of `Singularity/Valuation/LocalUniformizationCells.lean`.

## What is not proved

The hypotheses of the main theorems are not proved. [NS14, Theorem 1.1] is published, but the library does not prove it. The new main theorems do not have `hout`, but they have `RankOneReductionOverField` for perfect fields of characteristic `p` and transcendence degree 4. So the gain is that the open hypothesis `hout` is replaced by a published theorem. This file does not show that `RankOneReductionOverField` and the other hypotheses give `FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar`: [NS14] gives local uniformization, not foliated log monomialization. It shows that they give the statement that the main reduction needs, `LocalUniformizationPerfectInDim p 4`. This file does not prove resolution in dimension 4.

The form of `RankOneReductionOverField` is not the literal statement of [NS14]. [NS14] works with a category `M` of noetherian local rings that is closed under homomorphic images, finitely generated birational extensions and localizations, and with local uniformization by a sequence of local blowing ups (Definition 2.20 of [NS14]). Research note 134 checks that Theorem 1.1, for the class `M_{k,n}` of noetherian local rings `R` that are essentially of finite type over `k` such that the residue field at each minimal prime of `R` has transcendence degree at most `n` over `k`. This class contains rings that are not domains, and it is closed under the three operations of [NS14], gives `RankOneReductionOverField k n`. That check is on paper, not in Lean.

## References

* [NS14] J. Novacoski and M. Spivakovsky, *Reduction of local uniformization to the rank one case*, in: Valuation theory in interaction, EMS Series of Congress Reports (2014), 404 to 431. arXiv:1204.4751.
* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. École Norm. Sup. 38 (2005).
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013).
* Volume 9, Section 3.35 of the handbook (Problem W).
-/

open IntermediateField Module Polynomial IsLocalRing

universe u v

namespace Singularity

section Rank

/-- **A purely inseparable restriction keeps the rank.** Let `L/M` be a purely inseparable extension of fields and let `W` be a valuation subring of `L`. Then `W ∩ M` and `W` have the same Krull dimension.

Each `y ∈ W` has a power `y ^ q` in `M`, and then `y ^ q ∈ W ∩ M`. So `W` is integral over `W ∩ M`, and the map `W ∩ M → W` is injective. An integral extension keeps the Krull dimension (`Singularity.Algebra.ringKrullDim_eq_of_isIntegral`). -/
theorem ringKrullDim_comap_eq_of_isPurelyInseparable {M L : Type*} [Field M] [Field L]
    [Algebra M L] [IsPurelyInseparable M L] (W : ValuationSubring L) :
    ringKrullDim (W.comap (algebraMap M L)) = ringKrullDim W := by
  set W' := W.comap (algebraMap M L)
  let f : W' →+* W :=
    ((algebraMap M L).comp W'.subtype).codRestrict W fun x => x.2
  let : Algebra W' W := f.toAlgebra
  have : FaithfulSMul W' W := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro x y h
    apply Subtype.ext
    apply (algebraMap M L).injective
    exact congrArg Subtype.val h
  have : Algebra.IsIntegral W' W := by
    constructor
    intro y
    obtain ⟨n, z, hz⟩ :=
      IsPurelyInseparable.pow_mem (F := M) (q := ringExpChar M) (x := (y : L))
    have hzW : z ∈ W' := by
      show algebraMap M L z ∈ W
      rw [hz]
      exact pow_mem y.2 _
    have hpos : 0 < ringExpChar M ^ n := pow_pos (expChar_pos M (ringExpChar M)) n
    refine IsIntegral.of_pow hpos ?_
    have hy : y ^ ringExpChar M ^ n = algebraMap W' W ⟨z, hzW⟩ := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow, ← hz]
      rfl
    rw [hy]
    exact isIntegral_algebraMap
  exact Singularity.Algebra.ringKrullDim_eq_of_isIntegral (R := W') (B := W) |>.symm

end Rank

section Hypotheses

/-- **The reduction to rank 1 over a field `k`** (Novacoski and Spivakovsky [NS14, Theorem 1.1]). Let `k` be a field and `n` a natural number. Assume that each valuation of rank 1 of each function field `K'/k` with `trdeg_k K' ≤ n` has local uniformization. Then each valuation of each function field `K/k` with `trdeg_k K = n` has local uniformization.

This is a hypothesis. The library does not prove it. [NS14, Theorem 1.1] says: let `M` be a category of noetherian local rings that is closed under homomorphic images, finitely generated birational extensions and localizations; if for each `R` in `M` each valuation of rank 1 centred in `R` has local uniformization, then each valuation centred in a member of `M` has local uniformization. Research note 134 checks on paper that this theorem, for the class `M_{k,n}` of noetherian local rings `R` that are essentially of finite type over `k` such that the residue field at each minimal prime of `R` has transcendence degree at most `n` over `k`. This class contains rings that are not domains, and it is closed under the three operations of [NS14], gives this statement. The check uses that local uniformization by local blowing ups (Definition 2.20 of [NS14]) and `HasLocalUniformization` agree for valuations of function fields over `k`. [NS14] has no condition on the characteristic. -/
def RankOneReductionOverField (k : Type u) [Field k] (n : ℕ) : Prop :=
  (∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K ≤ n →
    ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K], ringKrullDim V = 1 →
      HasLocalUniformization k V) →
  ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K = n →
    ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K], HasLocalUniformization k V

variable (p n : ℕ) (k : Type v) [Field k]

/-- **The part of `hout` for valuations of rank 1.** This is `FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar p n k` for the valuations of rank 1 only. It holds, because no valuation satisfies its premises (`Singularity.foliatedLogMonomializationOutsideOpenCaseRankOne`). -/
def FoliatedLogMonomializationOutsideOpenCaseRankOne : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E], Algebra.trdeg k E = n →
    ∀ (V : ValuationSubring E) [Algebra k V] [IsScalarTower k V E],
      Algebra.IsAlgebraic k (ResidueField V) → ¬ IsAbhyankarValuation k V →
        ¬ IsOpenCaseValuation n k V → ringKrullDim V = 1 → FoliatedLogMonomializationAlong p k V

/-- **Foliated log monomialization for the valuations of rank 1 of the route.** This is `FoliatedLogMonomializationNonAbhyankar p n k` for the valuations of rank 1 only. These are the valuations of Problem W, described without an algebra structure on `V`. -/
def FoliatedLogMonomializationRankOne : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E], Algebra.trdeg k E = n →
    ∀ V : ValuationSubring E, IsResidueAlgebraic k V → IsBelowAbhyankar k V → ringKrullDim V = 1 →
      FoliatedLogMonomializationAlong p k V

/-- **The monomial step for the valuations of rank 1 of the route.** This is `MonomialInseparableStepResidueAlgebraic p n k` for the valuations `W` with a rational rank less than `n` and rank 1 only. It is weaker than `MonomialInseparableStepResidueAlgebraic p n k` (`Singularity.monomialInseparableStepRankOne_of_residueAlgebraic`). So it holds for each prime `p` and each field `k` of characteristic `p`, by `Singularity.monomialInseparableStepResidueAlgebraic_of_prime`. -/
def MonomialInseparableStepRankOne : Prop :=
  ∀ (E E' : Type u) [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
    [IsScalarTower k E E'], Algebra.trdeg k E = n → finrank E E' = p → IsPurelyInseparable E E' →
      ∀ (W : ValuationSubring E'), IsResidueAlgebraic k W → IsBelowAbhyankar k W →
        ringKrullDim W = 1 → ∀ (A : Subalgebra k E),
        (∀ a ∈ A, a ∈ W.comap (algebraMap E E')) → IsAffineModel A →
          ∀ _ : IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring),
            ∀ θ : E', θ ∉ Set.range (algebraMap E E') →
              ∀ f : centerSubring (W.comap (algebraMap E E')) A.toSubring,
                algebraMap E E' (f : E) = θ ^ p → IsMonomialModPow p f →
                  HasRegularCenter k W (algebraMap E E' '' (A : Set E))

/-- **The step of degree `p` for the valuations of rank 1 of the route.** This is `RegularCenterInseparableStepNonAbhyankar p n k` for the valuations `W` of rank 1 only. -/
def RegularCenterInseparableStepRankOne [CharP k p] : Prop :=
  ∀ (E E' : Type u) [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
    [IsScalarTower k E E'], Algebra.trdeg k E = n → finrank E E' = p → IsPurelyInseparable E E' →
      ∀ (W : ValuationSubring E'), IsResidueAlgebraic k W → IsBelowAbhyankar k W →
        ringKrullDim W = 1 → ∀ s : Finset E,
          HasRegularCenter k (W.comap (algebraMap E E')) (s : Set E) →
            HasRegularCenter k W (algebraMap E E' '' (s : Set E))

end Hypotheses

section Basic

variable {p n : ℕ} {k : Type v} [Field k]

/-- **The part of `hout` for valuations of rank 1 is empty.** A valuation of rank 1 with an algebraic residue field that is not Abhyankar is a valuation of Problem W (`Singularity.ringKrullDim_ne_one_of_outsideOpenCaseNonAbhyankar`). So the statement holds with no hypothesis. -/
theorem foliatedLogMonomializationOutsideOpenCaseRankOne :
    FoliatedLogMonomializationOutsideOpenCaseRankOne.{u} p n k :=
  fun _ _ _ htr V _ _ hV hA hO h1 =>
    absurd h1 (ringKrullDim_ne_one_of_outsideOpenCaseNonAbhyankar htr V hV hA hO)

/-- **The monomial step for rank 1 is weaker.** `MonomialInseparableStepResidueAlgebraic p n k` gives `MonomialInseparableStepRankOne p n k`. -/
theorem monomialInseparableStepRankOne_of_residueAlgebraic
    (h : MonomialInseparableStepResidueAlgebraic.{u} p n k) :
    MonomialInseparableStepRankOne.{u} p n k :=
  fun E E' _ _ _ _ _ _ htr hfin hpi W hW _ _ => h E E' htr hfin hpi W hW

/-- **Problem W gives foliated log monomialization for the valuations of rank 1 of the route.** Let `V` be a valuation of `E/k` of rank 1 with an algebraic residue field and a rational rank less than `n = trdeg_k E`, and let `A ⊆ V` be an affine model. Then `k ⊆ V`, and `V` is a valuation of Problem W. -/
theorem foliatedLogMonomializationRankOne_of_problemW (hW : ProblemW.{u} p n k) :
    FoliatedLogMonomializationRankOne.{u} p n k := by
  intro E _ _ htr V hV hB h1 A hAV
  let : Algebra k V :=
    ((algebraMap k E).codRestrict V fun c => hAV _ (A.algebraMap_mem c)).toAlgebra
  have : IsScalarTower k V E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hW E htr V ⟨h1, (isResidueAlgebraic_iff V).1 hV, hB.trans_eq htr⟩ A hAV

end Basic

section Step

/-- **Foliated log monomialization gives the step of degree `p`, for the valuations of rank 1 of the route.** This is `regularCenterInseparableStepNonAbhyankar_of_foliated` with the restriction to valuations of rank 1. The valuation `W ∩ E` has rank 1 because `W` has rank 1 and `E'/E` is purely inseparable (`Singularity.ringKrullDim_comap_eq_of_isPurelyInseparable`). -/
theorem regularCenterInseparableStepRankOne_of_foliated (p n : ℕ)
    [hp : Fact p.Prime] {k : Type v} [Field k] [CharP k p]
    (hfol : FoliatedLogMonomializationRankOne.{u} p n k)
    (hmono : MonomialInseparableStepRankOne.{u} p n k) :
    RegularCenterInseparableStepRankOne.{u} p n k := by
  intro E E' _ _ _ _ _ _ htr hfin hpi W hW hB h1 s h
  have : FiniteDimensional E E' := Module.finite_of_finrank_pos (hfin ▸ hp.out.pos)
  have htr' : Algebra.trdeg k E' = Algebra.trdeg k E := trdeg_eq_of_finiteDimensional (K := E)
  have h1' : ringKrullDim (W.comap (algebraMap E E')) = 1 := by
    rw [ringKrullDim_comap_eq_of_isPurelyInseparable W]
    exact h1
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
    hfol E htr (W.comap (algebraMap E E')) (hW.comap (E := E)) (hB.comap htr') h1' A hAV hA hreg
      f hfA hnot
  have hc' : (f' : E) = ∑ i, c i ^ p * (t : E) ^ (i : ℕ) := hc
  obtain ⟨θ', hθ', -⟩ := exists_pow_eq_of_eq_sum hc' hnot hf.symm
  have hθ'E : θ' ∉ Set.range (algebraMap E E') := by
    rintro ⟨z, rfl⟩
    refine not_exists_pow_eq_of_eq_sum hc' hnot ⟨z, (algebraMap E E').injective ?_⟩
    rw [map_pow, hθ']
  refine (hmono E E' htr hfin hpi W hW hB h1 A' hA'V hA' hreg' θ' hθ'E t hθ'.symm
    (ht.isMonomialModPow hp.out.ne_zero)).mono ?_
  exact Set.image_mono fun x hx => hAA' (hsA hx)

end Step

section Towers

variable (p n : ℕ) [hp : Fact p.Prime] {k : Type v} [Field k] [CharP k p]

attribute [local instance] isScalarTower_intermediateField

/-- **Regular centres along a purely inseparable tower, for the valuations of rank 1 of the route.** This is `hasRegularCenter_of_isPurelyInseparable_nonAbhyankar` with the step `RegularCenterInseparableStepRankOne p n k` and a valuation `W` of `L` of rank 1. Each step of the tower uses the restriction of `W` to an intermediate field `M`. It has rank 1 because `L/M` is purely inseparable (`Singularity.ringKrullDim_comap_eq_of_isPurelyInseparable`). -/
theorem hasRegularCenter_of_isPurelyInseparable_rankOne
    (hstep : RegularCenterInseparableStepRankOne.{u} p n k)
    {K L : Type u} [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsPurelyInseparable K L]
    (hK : Algebra.trdeg k K = n) (W : ValuationSubring L) (hW : IsResidueAlgebraic k W)
    (hB : IsBelowAbhyankar k W) (h1 : ringKrullDim W = 1)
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
  have : IsPurelyInseparable M L := IsPurelyInseparable.tower_top K M L
  have h1M : ringKrullDim (W.comap (algebraMap M L)) = 1 :=
    (ringKrullDim_comap_eq_of_isPurelyInseparable W).trans h1
  have hWM : HasRegularCenter k (W.comap (algebraMap M L)) (algebraMap K M '' (s : Set K)) := by
    refine hstep K M hK hM inferInstance _ (hW.comap (E := M)) hBM h1M s ?_
    rwa [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  rw [← Finset.coe_image] at hWM
  have h' := ih _ hlt M rfl hMtr _ hWM
  have hcomp : (fun x => algebraMap M L (algebraMap K M x)) = algebraMap K L :=
    funext fun x => (IsScalarTower.algebraMap_apply K M L x).symm
  rwa [Finset.coe_image, Set.image_image, hcomp] at h'

end Towers

section RankOne

/-- **Local uniformization over a perfect field, for the valuations of rank 1 of the route.** Let `k` be a perfect field of characteristic `p`, let `K` be a function field over `k` with `trdeg_k K = n`, and let `V` be a valuation of `K/k` of rank 1 with a residue field that is algebraic over `k` and a rational rank less than `n`. Assume the theorem of Temkin (`localUniformization_inseparable`) and `RegularCenterInseparableStepRankOne p n k`. Then `V` has local uniformization over `k`. The proof is the proof of `hasLocalUniformization_of_regularCenterInseparableStepNonAbhyankar`. -/
theorem hasLocalUniformization_of_regularCenterInseparableStepRankOne (p n : ℕ)
    [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectField k]
    (htem : localUniformization_inseparable.{u})
    (hstep : RegularCenterInseparableStepRankOne.{u} p n k)
    {K : Type u} [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = n) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (hV : IsResidueAlgebraic k V) (hB : IsBelowAbhyankar k V) (h1 : ringKrullDim V = 1) :
    HasLocalUniformization k V := by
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
  have h₁ := hasRegularCenter_of_isPurelyInseparable_rankOne p n hstep htr₀ V hV hB h1 _ h₀
  have h₂ := h₁.union_of_pow_mem s fun x hx => ⟨p ^ N, pow_ne_zero _ hp.out.ne_zero, by
    rw [Finset.coe_image, Set.image_image]
    exact ⟨x, hx, rfl⟩⟩
  exact h₂.mono Set.subset_union_right

/-- **Local uniformization of a valuation of rank 1 over a perfect field, without `hout`.** Let `k` be a perfect field of characteristic `p`, let `K/k` be a function field with `trdeg_k K = n`, and let `V` be a valuation of `K/k` of rank 1. Assume Problem W and `MonomialInseparableStepRankOne p n k` over `k`, the theorem of Temkin, the theorem of Knaf and Kuhlmann, and local uniformization in each transcendence degree less than `n`. Then `V` has local uniformization.

If the residue field of `V` is not algebraic over `k`, then the lower transcendence degrees give it (`hasLocalUniformization_of_residueTrdeg_ne_zero`). If it is algebraic and `V` is Abhyankar, then the theorem of Knaf and Kuhlmann gives it. If not, then `V` is a valuation of Problem W, and the route through the theorem of Temkin gives it. -/
theorem hasLocalUniformization_of_ringKrullDim_eq_one_of_problemW (p n : ℕ) [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] [PerfectField k] (hW : ProblemW.{u} p n k)
    (hmono : MonomialInseparableStepRankOne.{u} p n k)
    (htem : localUniformization_inseparable.{u}) (habh : localUniformization_abhyankar.{u})
    (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m)
    {K : Type u} [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = n) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (h1 : ringKrullDim V = 1) : HasLocalUniformization k V := by
  by_cases h0 : residueTrdeg k V = 0
  · have hVa : Algebra.IsAlgebraic k (ResidueField V) := (residueTrdeg_eq_zero_iff V).1 h0
    by_cases hA : IsAbhyankarValuation k V
    · exact hasLocalUniformization_of_isAbhyankarValuation_of_perfectField habh hK V hA
    · exact hasLocalUniformization_of_regularCenterInseparableStepRankOne p n htem
        (regularCenterInseparableStepRankOne_of_foliated p n
          (foliatedLogMonomializationRankOne_of_problemW hW) hmono)
        hK htr V ((isResidueAlgebraic_iff V).2 hVa)
        ((isBelowAbhyankar_iff_not_isAbhyankarValuation V hVa).2 hA) h1
  · exact hasLocalUniformization_of_residueTrdeg_ne_zero hlow hK htr V h0

end RankOne

section Reduction

/-- **Local uniformization in each transcendence degree less than 4**, from the library (degrees 0 and 1), the theorem of Lipman (degree 2) and the theorem of Cossart and Piltant (degree 3). -/
theorem localUniformizationInDim_lt_four (p : ℕ) (hp : p.Prime)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    ∀ m < 4, LocalUniformizationInDim.{u} p m := by
  intro m hm
  interval_cases m
  · exact localUniformizationInDim_zero p
  · exact localUniformizationInDim_one p
  · intro k K _ _ _ _ hK htr V _ _
    exact htwo k K hK htr V
  · exact hthree p hp

/-- **Local uniformization in transcendence degree 4 over perfect fields, without `hout`.** Fix a prime `p`. Assume, for each perfect field `k` of characteristic `p`, Problem W in transcendence degree 4, `MonomialInseparableStepRankOne p 4 k` and the reduction to rank 1 of Novacoski and Spivakovsky (`RankOneReductionOverField k 4`). Assume the theorem of Temkin, the theorem of Knaf and Kuhlmann, `LocalUniformizationTrdegTwo` and `localUniformization_three`. Then `LocalUniformizationPerfectInDim p 4` holds.

The reduction to rank 1 asks for local uniformization of the valuations of rank 1 of function fields `K'/k` with `trdeg_k K' ≤ 4`. For `trdeg_k K' < 4` it holds for all valuations. For `trdeg_k K' = 4` it is `Singularity.hasLocalUniformization_of_ringKrullDim_eq_one_of_problemW`. -/
theorem localUniformizationPerfectInDim_four_of_problemW_rankOneReduction (p : ℕ) (hp : p.Prime)
    (hW : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], ProblemW.{u} p 4 k)
    (hmono : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepRankOne.{u} p 4 k)
    (hNS : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], RankOneReductionOverField k 4)
    (htem : localUniformization_inseparable.{u}) (habh : localUniformization_abhyankar.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    LocalUniformizationPerfectInDim.{u} p 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have hlow := localUniformizationInDim_lt_four p hp htwo hthree
  intro k K _ _ _ _ _ hK htr V _ _
  refine hNS k (fun K' _ _ hK' htr' V' _ _ h1 => ?_) K hK htr V
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (htr'.trans_lt Cardinal.natCast_lt_aleph0)
  have hm4 : m ≤ 4 := by
    rw [hm] at htr'
    exact_mod_cast htr'
  rcases hm4.lt_or_eq with hm4 | rfl
  · exact hlow m hm4 k K' hK' hm V'
  · exact hasLocalUniformization_of_ringKrullDim_eq_one_of_problemW p 4 (hW k) (hmono k) htem
      habh hlow hK' hm V' h1

/-- **The valuations of `hout` have local uniformization, without `hout`.** Let `k` be a perfect field of characteristic `p`, let `K/k` be a function field with `trdeg_k K = 4`, and let `V` be a valuation of `K/k` in the class of `FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar`: an algebraic residue field, not Abhyankar, and not in the class of Problem W. Then `V` has local uniformization, from the hypotheses of `localUniformizationPerfectInDim_four_of_problemW_rankOneReduction`.

The hypotheses `_hV`, `_hA` and `_hO` of the class are not used: the theorem is `localUniformizationPerfectInDim_four_of_problemW_rankOneReduction` for one valuation. It covers only function fields over a perfect field. This is the property that the main reduction needs from `hout`. It is local uniformization, not foliated log monomialization. -/
theorem hasLocalUniformization_of_outsideOpenCaseNonAbhyankar_of_rankOneReduction (p : ℕ)
    (hp : p.Prime)
    (hW : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], ProblemW.{u} p 4 k)
    (hmono : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepRankOne.{u} p 4 k)
    (hNS : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], RankOneReductionOverField k 4)
    (htem : localUniformization_inseparable.{u}) (habh : localUniformization_abhyankar.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    {k K : Type u} [Field k] [CharP k p] [PerfectField k] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = 4) (V : ValuationSubring K)
    [Algebra k V] [IsScalarTower k V K] (_hV : Algebra.IsAlgebraic k (ResidueField V))
    (_hA : ¬ IsAbhyankarValuation k V) (_hO : ¬ IsOpenCaseValuation 4 k V) :
    HasLocalUniformization k V :=
  localUniformizationPerfectInDim_four_of_problemW_rankOneReduction p hp hW hmono hNS htem habh
    htwo hthree k K hK htr V

/-- **Resolution in dimension 4 from Problem W, without the outside hypothesis.** This is `resolutionDimFourCharP_of_problemW_nonAbhyankar` with three changes. The hypothesis `hout` is removed. The hypothesis `hmono` is weakened to `MonomialInseparableStepRankOne`. The reduction to rank 1 of Novacoski and Spivakovsky [NS14, Theorem 1.1] is added, for perfect fields of characteristic `p` in transcendence degree 4 (`RankOneReductionOverField`). That theorem is published, but the library does not prove it. The library does not prove the hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_rankOneReduction
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepRankOne.{u} p 4 k)
    (habh : localUniformization_abhyankar.{u})
    (hNS : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      RankOneReductionOverField k 4)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} := by
  intro p hp
  refine hpatch p hp fun n hn => ?_
  rcases hn.lt_or_eq with hn | rfl
  · exact localUniformizationInDim_lt_four p hp htwo hthree n hn
  · exact hperf p hp (localUniformizationPerfectInDim_four_of_problemW_rankOneReduction p hp
      (hW p hp) (hmono p hp) (hNS p hp) htem habh htwo hthree)

/-- **The main reduction without the outside hypothesis, in the `Fund_4` form.** This is `resolutionDimFourCharP_of_problemW_rankOneReduction` with `hpatch` replaced by the four statements of `resolutionDimFourCharP_of_problemW_fund4`: `Fund_4` (open), the first half of Theorem 3.24.4 of Volume 9 (proved in the handbook), `StrongResolutionOfRegularModificationFour` and `ResolutionBaseChangeFour` (open as far as we know). The library does not prove the hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_rankOneReduction_fund4
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepRankOne.{u} p 4 k)
    (habh : localUniformization_abhyankar.{u})
    (hNS : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      RankOneReductionOverField k 4)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hfund : FundamentalTheoremFour.{u})
    (hreg : regularModification_of_weakLocalUniformization_fundamental_four.{u})
    (hstrong : StrongResolutionOfRegularModificationFour.{u})
    (hbase : ResolutionBaseChangeFour.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_rankOneReduction hW htem hmono habh hNS hperf htwo hthree
    (resolution_of_localUniformization_four_of_fundamental hfund hreg hstrong hbase)

/-- **The hypotheses of the previous main reduction, with [NS14], give the new main reduction.** The hypotheses of `resolutionDimFourCharP_of_problemW_nonAbhyankar` without `hout`, together with `RankOneReductionOverField`, give `ResolutionDimFourCharP` through the new theorem. -/
example
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepResidueAlgebraic.{u} p 4 k)
    (habh : localUniformization_abhyankar.{u})
    (hNS : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      RankOneReductionOverField k 4)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_rankOneReduction hW htem
    (fun p hp k _ _ _ => monomialInseparableStepRankOne_of_residueAlgebraic (hmono p hp k))
    habh hNS hperf htwo hthree hpatch

end Reduction

section Comparison

/-- **The form of this file gives the form of `LocalUniformizationCells.lean`.** If `RankOneReductionOverField k n` holds for each field `k` of characteristic `p`, then `RankOneReductionInDim p n` holds. -/
theorem rankOneReductionInDim_of_rankOneReductionOverField {p n : ℕ}
    (h : ∀ (k : Type u) [Field k] [CharP k p], RankOneReductionOverField.{u} k n) :
    RankOneReductionInDim.{u} p n := by
  intro hrk k K _ _ _ _ hK htr V _ _
  refine h k (fun K' _ _ hK' htr' V' _ _ h1 => ?_) K hK htr V
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (htr'.trans_lt Cardinal.natCast_lt_aleph0)
  have hmn : m ≤ n := by
    rw [hm] at htr'
    exact_mod_cast htr'
  exact hrk m hmn k K' hK' hm V' h1

end Comparison

end Singularity
