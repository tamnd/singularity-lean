/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.TargetT
import Singularity.Algebra.RegularLocalization
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Target T: the frame of the proof of Theorem 3.69.5

This file continues `Singularity/Valuation/TargetT.lean`. It proves the outer part of the proof of Theorem 3.69.5 of Volume 9 of the handbook (Theorem 3.21.7, [Cut09, Theorem 14.4] in dimension 4), and some elementary steps of its inner part.

The proof of Theorem 3.69.5 has three parts. The reduction passes to a valuation with residue field `k`. Step 0 takes a normal model with multiplicity at most `4! = 24` (the theorem of Albanese) and starts an induction on the multiplicity of the center. Steps 1 to 5 make the multiplicity go down. This file proves the reduction and the induction in Lean, from the named inputs of `JungLocalUniformizationFour` and three further named statements of type `Prop`. Two of them are published theorems of commutative algebra. The third, `JungDescentStepFour`, is Steps 1 to 5 of the proof. The theorem of Serre on the localization of a regular local ring is used in the reduction; the library proves it (`Singularity.Algebra.isRegularLocalRing_localization`). The library does not prove it. So this file does not prove Theorem 3.69.5 from its named inputs alone.

## Main definitions

* `Singularity.TargetT.HasResidueFieldBase`: the residue field of `V` is `k`.
* `Singularity.TargetT.centerMultiplicity`: the multiplicity of the local ring of an affine model at the center of `V`.
* `Singularity.TargetT.ResidueFieldRefinementInDim`: (A13) of the handbook. Each valuation of `K/k` is a localization of a valuation of `K/k` with residue field `k`.
* `Singularity.TargetT.MultiplicityOneRegularInDim`: (A4) and (A5) of the handbook, the theorem of Nagata. A normal local ring at a closed point with multiplicity 1 is regular.
* `Singularity.TargetT.JungDescentStepFour`: Steps 1 to 5 of the proof of Theorem 3.69.5. A normal center of multiplicity `e` with `1 < e < p` has a normal affine model `A' ⊆ V` whose center has a smaller multiplicity.

## Main results

* `Singularity.TargetT.hasRegularCenter_of_le`: the reduction of the proof. A regular center for `V' ⊆ V` is a regular center for `V`.
* `Singularity.TargetT.isMaximal_valuationCenter_of_hasResidueFieldBase`: if the residue field of `V` is `k`, the center of `V` on an affine model is a closed point.
* `Singularity.TargetT.exists_center_multiplicity_le_of_albanese`: Step 0. The bound of Albanese gives a normal affine model with a center of multiplicity at most `n!`.
* `Singularity.TargetT.hasRegularCenter_of_descent`: the induction on the multiplicity.
* `Singularity.TargetT.weakLocalUniformizationInDim_four_of_descent` and `Singularity.TargetT.jungLocalUniformizationFour_of_descent`: Theorem 3.69.5 from the named inputs, (A13), the theorem of Nagata and `JungDescentStepFour`.
* `Singularity.TargetT.exists_monomial_of_localMonomialization`: Step 2. `LocalMonomializationInDim` applies to the subfield `k(x_1, ..., x_n)` of `L` and the restriction of `V`.
* `Singularity.TargetT.finrank_adjoin_simple_le_of_isScalarTower`: Steps 3 and 5. The degree of `r` over a larger field is not larger.
* `Singularity.TargetT.irreducible_X_pow_sub_C_iff_not_mem`: Step 5 and Remark 3.69.6, item 2. If the field contains the `q`-th roots of unity and `x^q = a`, then `Z^q - a` is irreducible if and only if `x` is not in the field.
* `Singularity.TargetT.step5_multiplicity_lt`: the inequality `e(S_1) ≤ max(1, ∑ b_i) e(S)/q < e(S)` of Step 5.
* `Singularity.TargetT.exists_remainderSum_lt_of_step` and `Singularity.TargetT.prod_pow_eq_pow_mul_prod_pow_mod`: the induction of Lemma 3.69.2 on the exponents, and the final form `y^a = (y^m)^e y^b`.

The results for Steps 2, 3 and 5 and for Lemma 3.69.2 are not used by the main theorems, and they do not make `JungDescentStepFour` smaller. They are parts that a future proof of `JungDescentStepFour` can use.

## What is not proved

`JungDescentStepFour` is the main gap. Its proof in the handbook uses [Cut09, Theorem 4.1] (`ReductionParametersInDim`), `LocalMonomializationInDim`, `AbhyankarLemmaInDim`, Lemma 3.21.6, Lemma 3.69.2 and the facts (A3), (A5) to (A10), (A16) to (A18) of the handbook: the multiplicity in finite extensions, completions of excellent local rings, the fundamental inequality, the discriminant criterion, Zariski's Main Theorem, Hensel's lemma and the multiplicity of a hypersurface. None of them is in Mathlib. The geometric part of Lemma 3.69.2 (the regular system of parameters after a local blowup) is not in Lean. This file proves only the results listed above.

The two published statements are hypotheses of the main theorems, not axioms. The Lean forms are the forms that the proof uses.

* `ResidueFieldRefinementInDim` is (A13) with `V' ⊆ V`. It follows from [ZS60, Chapter VI, Section 10] (composite valuations) and the existence of a valuation of the residue field `κ(V)` of `V` with residue field `k`. The field `κ(V)` need not be finitely generated over `k`, but it has finite transcendence degree over `k` (at most `n`), and this is enough for the existence of such a valuation.
* `MultiplicityOneRegularInDim` asks the conclusion only for the local ring at the center of a valuation with residue field `k` on a normal affine model, and it asks `e ≤ 1` and not `e = 1`. The center is then a closed point (`isMaximal_valuationCenter_of_hasResidueFieldBase`), the local ring has dimension `n` and the multiplicity is at least 1. The local ring is normal and excellent, so its completion is a domain (A5), and the theorem of Nagata [Nag62, (40.6)] gives that it is regular (A4).

## References

* Volume 9, Sections 3.21 and 3.69 of the handbook.
* [Cut09] S. D. Cutkosky, *Resolution of singularities for 3-folds in positive characteristic*, Amer. J. Math. 131 (2009).
* [Mat86] H. Matsumura, *Commutative ring theory*, 1986.
* [Nag62] M. Nagata, *Local rings*, 1962.
* [Ser56] J.-P. Serre, *Sur la dimension homologique des anneaux et des modules noethériens*, 1956.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra*, Volume II, 1960.
-/

open IsLocalRing Polynomial

universe u

namespace Singularity.TargetT

/-! ### The center of a valuation -/

section Center

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- The residue field of the valuation subring `V` is `k`: each element of `V` is congruent to an element of `k` modulo the maximal ideal of `V`. -/
def HasResidueFieldBase (V : ValuationSubring K) : Prop :=
  ∀ v ∈ V, ∃ c : k, V.valuation (v - algebraMap k K c) < 1

/-- The multiplicity `e_n` of the local ring of the affine model `A` at the center of `V`. For `n = 4` and a center at a closed point of a 4-fold, this is the multiplicity `e(S)` of the handbook. -/
noncomputable def centerMultiplicity (V : ValuationSubring K) (A : Subalgebra k K)
    (h : ∀ a : A, (a : K) ∈ V) (n : ℕ) : ℕ :=
  Singularity.Algebra.samuelMultiplicity
    (maximalIdeal (Localization.AtPrime (valuationCenter V A h)))
    (Localization.AtPrime (valuationCenter V A h)) n

/-- An element `a` of `A` is in the center of `V` if and only if its value is less than 1. -/
theorem mem_valuationCenter_iff_valuation_lt_one (V : ValuationSubring K) (A : Subalgebra k K)
    (h : ∀ a : A, (a : K) ∈ V) (a : A) :
    a ∈ valuationCenter V A h ↔ V.valuation (a : K) < 1 := by
  unfold valuationCenter
  rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

/-- If the residue field of `V` is `k`, then the center of `V` on an affine model is a maximal ideal. -/
theorem isMaximal_valuationCenter_of_hasResidueFieldBase {V : ValuationSubring K}
    (hres : HasResidueFieldBase k V) (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V) :
    (valuationCenter V A h).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨(Ideal.ne_top_iff_one _).mp (isPrime_valuationCenter V A h).ne_top, ?_⟩
  intro J x hle hx hxJ
  obtain ⟨c, hc⟩ := hres x (h x)
  have hmem : x - algebraMap k A c ∈ valuationCenter V A h := by
    rw [mem_valuationCenter_iff_valuation_lt_one]
    simpa using hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hx
    rw [map_zero, sub_zero] at hmem
    exact hmem
  have key : (1 : A) = algebraMap k A c⁻¹ * x - algebraMap k A c⁻¹ * (x - algebraMap k A c) := by
    rw [mul_sub, sub_sub_cancel, ← map_mul, inv_mul_cancel₀ hc0, map_one]
  rw [key]
  exact J.sub_mem (J.mul_mem_left _ hxJ) (J.mul_mem_left _ (hle hmem))

/-- If `V' ⊆ V`, then the center of `V` on `A` is contained in the center of `V'`. -/
theorem valuationCenter_le_of_le {V V' : ValuationSubring K} (hle : V' ≤ V) (A : Subalgebra k K)
    (h : ∀ a : A, (a : K) ∈ V) (h' : ∀ a : A, (a : K) ∈ V') :
    valuationCenter V A h ≤ valuationCenter V' A h' := by
  intro a ha
  rw [mem_valuationCenter_iff_valuation_lt_one] at ha ⊢
  exact (ValuationSubring.nonunits_le_nonunits (A := V') (B := V)).mpr hle ha

end Center

/-! ### The named statements -/

/-- (A13) of the handbook, in the form that the reduction of the proof of Theorem 3.69.5 uses. Let `k` be algebraically closed of characteristic `p`, let `K` be a function field of transcendence degree `n` over `k`, and let `V` be a valuation subring of `K` that contains `k`. Then there is a valuation subring `V' ⊆ V` of `K` that contains `k` and has residue field `k`.

`V` is then a localization of `V'`. This is a known theorem ([ZS60, Chapter VI, Section 10], composite valuations, with a valuation of the residue field of `V` with residue field `k`; the residue field of `V` has finite transcendence degree over `k`), and it is a hypothesis here. -/
def ResidueFieldRefinementInDim (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n → ∀ V : ValuationSubring K,
      (∀ c : k, algebraMap k K c ∈ V) →
        ∃ V' : ValuationSubring K, V' ≤ V ∧ (∀ c : k, algebraMap k K c ∈ V') ∧
          HasResidueFieldBase k V'

/-- (A4) and (A5) of the handbook, the theorem of Nagata, in the form that the proof of Theorem 3.69.5 uses. Let `k` be algebraically closed of characteristic `p`, let `K` be a function field of transcendence degree `n` over `k`, let `V` be a valuation subring of `K` that contains `k` and has residue field `k`, and let `A ⊆ V` be a normal affine model of `K/k`. If the local ring of `A` at the center of `V` has multiplicity `e_n ≤ 1`, then it is regular.

The center is a closed point, so the local ring has dimension `n`. It is normal and excellent, so its completion is a domain (A5), and a local ring whose completion is a domain and whose multiplicity is 1 is regular [Nag62, (40.6)] (A4). This is a known theorem, and it is a hypothesis here. -/
def MultiplicityOneRegularInDim (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n → ∀ V : ValuationSubring K,
      (∀ c : k, algebraMap k K c ∈ V) → HasResidueFieldBase k V →
        ∀ (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V), IsAffineModel A →
          IsIntegrallyClosed A → centerMultiplicity V A h n ≤ 1 →
            IsRegularLocalRing (Localization.AtPrime (valuationCenter V A h))

/-- Steps 1 to 5 of the proof of Theorem 3.69.5 of the handbook. Let `k` be algebraically closed of characteristic `p`, let `K` be a function field of transcendence degree 4 over `k`, let `V` be a valuation subring of `K` that contains `k` and has residue field `k`, and let `A ⊆ V` be a normal affine model of `K/k` whose local ring `S` at the center of `V` has multiplicity `e(S)` with `1 < e(S) < p`. Then there is a normal affine model `A' ⊆ V` whose local ring at the center of `V` has a smaller multiplicity.

In the case of Step 4 where the handbook ends with a regular local ring `S_0`, the multiplicity of `S_0` is `1 < e(S)`, and the normalization of the model of `S_0` is a normal affine model with the same local ring at the center (a regular local ring is normal), so the statement also holds in this case.

The handbook proves this from `ReductionParametersInDim 4`, `LocalMonomializationInDim p 4`, `AbhyankarLemmaInDim p 4`, Lemma 3.21.6, Lemma 3.69.2 and the facts (A3), (A5) to (A10) and (A16) to (A18). The library does not prove it. -/
def JungDescentStepFour (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 → ∀ V : ValuationSubring K,
      (∀ c : k, algebraMap k K c ∈ V) → HasResidueFieldBase k V →
        ∀ (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V), IsAffineModel A →
          IsIntegrallyClosed A → 1 < centerMultiplicity V A h 4 →
            centerMultiplicity V A h 4 < p →
              ∃ (A' : Subalgebra k K) (h' : ∀ a : A', (a : K) ∈ V), IsAffineModel A' ∧
                IsIntegrallyClosed A' ∧ centerMultiplicity V A' h' 4 < centerMultiplicity V A h 4

/-! ### The reduction to residue field `k` -/

section Reduction

variable {B : Type*} [CommRing B]

/-- Regularity of `B_P` depends only on the ideal `P`. -/
theorem isRegularLocalRing_atPrime_of_eq {P Q : Ideal B} (_hP : P.IsPrime) (hQ : Q.IsPrime)
    (h : P = Q) (hreg : IsRegularLocalRing (Localization.AtPrime P)) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  subst h
  exact hreg

/-- Let `M` be a submonoid of `B` and `P` a prime of `B_M`. If the local ring of `B_M` at `P` is regular, then the local ring of `B` at `P ∩ B` is regular. -/
theorem isRegularLocalRing_atPrime_of_localization (M : Submonoid B)
    (P : Ideal (Localization M)) [P.IsPrime] (hreg : IsRegularLocalRing (Localization.AtPrime P)) :
    IsRegularLocalRing (Localization.AtPrime (P.comap (algebraMap B (Localization M)))) :=
  IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M P).toRingEquiv.symm

/-- The reduction in the proof of Theorem 3.69.5. If `V' ⊆ V` and `V'` has a regular center on an affine model `A`, then `V` has a regular center on `A`. The local ring of `A` at the center of `V` is a localization of the local ring at the center of `V'`, and it is regular by the theorem of Serre ([Ser56], [Mat86, Theorem 19.3]), which the library proves as `Singularity.Algebra.isRegularLocalRing_localization`. -/
theorem hasRegularCenter_of_le {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V V' : ValuationSubring K} (hle : V' ≤ V)
    (h' : HasRegularCenter k V' ∅) : HasRegularCenter k V ∅ := by
  obtain ⟨A, hA', hAff, -, hreg⟩ := h'
  have hA : ∀ a : A, (a : K) ∈ V := fun a => hle (hA' a)
  refine ⟨A, hA, hAff, Set.empty_subset _, ?_⟩
  have hPP' := valuationCenter_le_of_le hle A hA hA'
  have hdisj : Disjoint ((valuationCenter V' A hA').primeCompl : Set A) (valuationCenter V A hA) := by
    rw [Set.disjoint_left]
    intro a ha haP
    exact ha (hPP' haP)
  have hQ := IsLocalization.isPrime_of_isPrime_disjoint (valuationCenter V' A hA').primeCompl
    (Localization.AtPrime (valuationCenter V' A hA')) (valuationCenter V A hA)
    (isPrime_valuationCenter V A hA) hdisj
  have hcomap := IsLocalization.under_map_of_isPrime_disjoint
    (valuationCenter V' A hA').primeCompl (Localization.AtPrime (valuationCenter V' A hA'))
    (isPrime_valuationCenter V A hA) hdisj
  have h1 := Singularity.Algebra.isRegularLocalRing_localization
    (R := Localization.AtPrime (valuationCenter V' A hA'))
    ((valuationCenter V A hA).map (algebraMap A (Localization.AtPrime (valuationCenter V' A hA'))))
  exact isRegularLocalRing_atPrime_of_eq _ _ hcomap
    (isRegularLocalRing_atPrime_of_localization _ _ h1)

end Reduction

/-! ### Step 0 and the induction on the multiplicity -/

section Induction

/-- Step 0 of the proof of Theorem 3.69.5. Let `V` have residue field `k`. The bound of Albanese gives a normal affine model `A ⊆ V` of `K/k` whose local ring at the center of `V` has multiplicity at most `n!`. The center is a closed point by `isMaximal_valuationCenter_of_hasResidueFieldBase`. -/
theorem exists_center_multiplicity_le_of_albanese {p n : ℕ} (hAlb : AlbaneseBoundInDim.{u} p n)
    {k K : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = n) (V : ValuationSubring K)
    (hV : ∀ c : k, algebraMap k K c ∈ V) (hres : HasResidueFieldBase k V) :
    ∃ (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V), IsAffineModel A ∧ IsIntegrallyClosed A ∧
      centerMultiplicity V A h n ≤ n.factorial := by
  obtain ⟨M, hM, hb⟩ := hAlb k K hK htr
  obtain ⟨A, hAM, h⟩ := hM.2.2.1 V hV
  obtain ⟨hA, hAi⟩ := hM.2.1 A hAM
  have := isMaximal_valuationCenter_of_hasResidueFieldBase hres A h
  exact ⟨A, h, hA, hAi, hb A hAM (valuationCenter V A h)⟩

/-- The induction on the multiplicity in the proof of Theorem 3.69.5. Let `V` have residue field `k`. If the theorem of Nagata and the descent step hold, then each normal affine model `A ⊆ V` whose center has multiplicity less than `p` leads to a regular center of `V`. -/
theorem hasRegularCenter_of_descent {p : ℕ} (hone : MultiplicityOneRegularInDim.{u} p 4)
    (hstep : JungDescentStepFour.{u} p)
    {k K : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = 4) (V : ValuationSubring K)
    (hV : ∀ c : k, algebraMap k K c ∈ V) (hres : HasResidueFieldBase k V) :
    ∀ m : ℕ, ∀ (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V), IsAffineModel A →
      IsIntegrallyClosed A → centerMultiplicity V A h 4 = m → m < p →
        HasRegularCenter k V ∅ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A h hA hAi hm hmp
    by_cases h1 : m ≤ 1
    · exact ⟨A, h, hA, Set.empty_subset _,
        hone k K hK htr V hV hres A h hA hAi (by omega)⟩
    · obtain ⟨A', h', hA', hA'i, hlt⟩ := hstep k K hK htr V hV hres A h hA hAi (by omega) (by omega)
      exact ih _ (by omega) A' h' hA' hA'i rfl (by omega)

/-- Theorem 3.69.5 for one prime `p > 24`, from the bound of Albanese and three further named statements: (A13), the theorem of Nagata and the descent step (Steps 1 to 5). The theorem of Serre is `Singularity.Algebra.isRegularLocalRing_localization`. -/
theorem weakLocalUniformizationInDim_four_of_descent {p : ℕ} (h24 : 24 < p)
    (hrefine : ResidueFieldRefinementInDim.{u} p 4) (hAlb : AlbaneseBoundInDim.{u} p 4) (hone : MultiplicityOneRegularInDim.{u} p 4)
    (hstep : JungDescentStepFour.{u} p) : WeakLocalUniformizationInDim.{u} p 4 := by
  intro k K _ _ _ _ _ hK htr V hV
  obtain ⟨V', hle, hV', hres⟩ := hrefine k K hK htr V hV
  refine hasRegularCenter_of_le hle ?_
  obtain ⟨A, h, hA, hAi, hb⟩ := exists_center_multiplicity_le_of_albanese hAlb hK htr V' hV' hres
  have h4 : (4 : ℕ).factorial = 24 := rfl
  exact hasRegularCenter_of_descent hone hstep hK htr V' hV' hres _ A h hA hAi rfl (by omega)

/-- Theorem 3.69.5 of the handbook (`JungLocalUniformizationFour`) from (A13), the theorem of Nagata and the descent step. The descent step may use the named inputs of `JungLocalUniformizationFour` other than the bound of Albanese, which Step 0 uses. -/
theorem jungLocalUniformizationFour_of_descent
    (hrefine : ∀ p : ℕ, p.Prime → ResidueFieldRefinementInDim.{u} p 4)
    (hone : ∀ p : ℕ, p.Prime → MultiplicityOneRegularInDim.{u} p 4)
    (hstep : ∀ p : ℕ, p.Prime → 24 < p → ReductionParametersInDim.{u} 4 →
      AbhyankarLemmaInDim.{u} p 4 → LocalMonomializationInDim.{u} p 4 → JungDescentStepFour.{u} p) :
    JungLocalUniformizationFour.{u} := fun p hp h24 hRed hAlb hAbh hLM =>
  weakLocalUniformizationInDim_four_of_descent h24 (hrefine p hp) hAlb (hone p hp)
    (hstep p hp h24 hRed hAbh hLM)

end Induction

/-! ### Step 2: the local monomialization on `k(x_1, ..., x_n)` -/

section StepTwo

/-- Step 2 of the proof of Theorem 3.69.5. Let `x_1, ..., x_n ∈ L` be algebraically independent over `k`, let `K = k(x_1, ..., x_n) ⊆ L`, and let `V` be a valuation subring of `L` that contains `k`. Then `LocalMonomializationInDim p n` applies to `K` and the valuation subring `V ∩ K`: each nonzero `f` in a finite subset `s` of `V ∩ K` is a unit times a monomial in a regular system of parameters of the local ring of an affine model of `K` at the center of `V ∩ K`. -/
theorem exists_monomial_of_localMonomialization {p n : ℕ}
    (hLM : LocalMonomializationInDim.{u} p n) {k L : Type u} [Field k] [IsAlgClosed k] [CharP k p]
    [Field L] [Algebra k L] (V : ValuationSubring L) (hV : ∀ c : k, algebraMap k L c ∈ V)
    {x : Fin n → L} (hx : AlgebraicIndependent k x) (K : IntermediateField k L)
    (hxK : ∀ i, x i ∈ K) (hK : K ≤ IntermediateField.adjoin k (Set.range x))
    (s : Finset K) (hs : ∀ y ∈ s, (y : L) ∈ V) (f : K) (hf : f ∈ s) (hf0 : f ≠ 0) :
    ∃ (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V.comap (algebraMap K L)),
      IsAffineModel A ∧ (s : Set K) ⊆ A ∧
        IsRegularLocalRing (Localization.AtPrime (valuationCenter (V.comap (algebraMap K L)) A h)) ∧
        ∃ t : Finset (Localization.AtPrime (valuationCenter (V.comap (algebraMap K L)) A h)),
          IsRegularSystemOfParameters t ∧ ∃ a : A, (a : K) = f ∧
            ∃ (ε : (Localization.AtPrime (valuationCenter (V.comap (algebraMap K L)) A h))ˣ)
              (c : Localization.AtPrime (valuationCenter (V.comap (algebraMap K L)) A h) → ℕ),
              algebraMap A (Localization.AtPrime (valuationCenter (V.comap (algebraMap K L)) A h)) a =
                ε * ∏ y ∈ t, y ^ c y := by
  let x' : Fin n → K := fun i => ⟨x i, hxK i⟩
  have hcomp : (K.val : K →ₐ[k] L) ∘ x' = x := rfl
  have hx' : AlgebraicIndependent k x' := AlgebraicIndependent.of_comp K.val (hcomp ▸ hx)
  have htop : IntermediateField.adjoin k (Set.range x') = ⊤ := by
    apply IntermediateField.lift_injective K
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    exact le_antisymm (IntermediateField.adjoin_le_iff.mpr
      (Set.range_subset_iff.mpr fun i => hxK i)) hK
  have hV' : ∀ c : k, algebraMap k K c ∈ V.comap (algebraMap K L) := fun c => by
    rw [ValuationSubring.mem_comap]
    exact hV c
  have hs' : ∀ y ∈ s, y ∈ V.comap (algebraMap K L) := fun y hy => by
    rw [ValuationSubring.mem_comap]
    exact hs y hy
  exact hLM k K x' hx' htop (V.comap (algebraMap K L)) hV' s hs' f hf hf0

end StepTwo

/-! ### Steps 3 to 5: the elementary parts -/

section StepFive

/-- Steps 3 and 5 of the proof of Theorem 3.69.5. If `K ⊆ K' ⊆ E` and `r ∈ E` is integral over `K`, then the degree of the minimal polynomial of `r` over `K'` is at most its degree over `K`. -/
theorem natDegree_minpoly_le_of_isScalarTower {F F' E : Type*} [Field F] [Field F'] [Field E]
    [Algebra F F'] [Algebra F' E] [Algebra F E] [IsScalarTower F F' E] {r : E} (hr : IsIntegral F r) :
    (minpoly F' r).natDegree ≤ (minpoly F r).natDegree := by
  have hdvd := minpoly.dvd_map_of_isScalarTower F F' r
  have hne : (minpoly F r).map (algebraMap F F') ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap F F').injective).mpr (minpoly.ne_zero hr)
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  rwa [Polynomial.natDegree_map] at hle

/-- The degree form: `[K'(r) : K'] ≤ [K(r) : K]` for `K ⊆ K' ⊆ E`. In Step 3 this gives `[L_0^* : K_0^*] ≤ [L^* : K^*]`, and in Step 5 it gives `[L_1^* : K_1^*(x)] ≤ [L_0^* : K_0^*(s)]`. -/
theorem finrank_adjoin_simple_le_of_isScalarTower {F F' E : Type*} [Field F] [Field F'] [Field E]
    [Algebra F F'] [Algebra F' E] [Algebra F E] [IsScalarTower F F' E] {r : E} (hr : IsIntegral F r) :
    Module.finrank F' (IntermediateField.adjoin F' {r}) ≤
      Module.finrank F (IntermediateField.adjoin F {r}) := by
  rw [IntermediateField.adjoin.finrank hr, IntermediateField.adjoin.finrank (hr.tower_top)]
  exact natDegree_minpoly_le_of_isScalarTower hr

/-- Step 5 of the proof of Theorem 3.69.5 and Remark 3.69.6, item 2. Let `F ⊆ E` be fields, `q` a prime, and assume that each `q`-th root of unity of `E` is in `F`. Let `x ∈ E` with `x^q = a ∈ F`. Then `Z^q - a` is irreducible over `F` if and only if `x ∉ F`. -/
theorem irreducible_X_pow_sub_C_iff_not_mem {F E : Type*} [Field F] [Field E] [Algebra F E]
    {q : ℕ} (hq : q.Prime) (hμ : ∀ ζ : E, ζ ^ q = 1 → ζ ∈ Set.range (algebraMap F E)) {a : F}
    {x : E} (hx : x ^ q = algebraMap F E a) :
    Irreducible (X ^ q - C a) ↔ x ∉ Set.range (algebraMap F E) := by
  constructor
  · rintro hirr ⟨c, rfl⟩
    have hca : c ^ q = a := (algebraMap F E).injective (by rw [map_pow, hx])
    have hroot : IsRoot (X ^ q - C a) c := by simp [hca]
    have hdeg := degree_eq_one_of_irreducible_of_root hirr hroot
    rw [degree_X_pow_sub_C hq.pos] at hdeg
    have hq1 : q = 1 := by exact_mod_cast hdeg
    exact hq.one_lt.ne' hq1
  · intro hxF
    apply X_pow_sub_C_irreducible_of_prime hq
    intro b hb
    apply hxF
    by_cases hb0 : b = 0
    · subst hb0
      rw [zero_pow hq.ne_zero] at hb
      rw [← hb, map_zero] at hx
      exact ⟨0, by rw [map_zero, pow_eq_zero_iff hq.ne_zero |>.mp hx]⟩
    · have hb' : algebraMap F E b ≠ 0 := (_root_.map_ne_zero _).mpr hb0
      have hζ : (x / algebraMap F E b) ^ q = 1 := by
        have ha0 : algebraMap F E a ≠ 0 := (_root_.map_ne_zero _).mpr (hb ▸ pow_ne_zero q hb0)
        rw [div_pow, hx, ← map_pow, hb, div_self ha0]
      obtain ⟨c, hc⟩ := hμ _ hζ
      refine ⟨c * b, ?_⟩
      rw [map_mul, hc, div_mul_cancel₀ _ hb']

/-- The inequality at the end of Step 5 of the proof of Theorem 3.69.5. Let `q ≥ 2`, `b < q` and `E = e(S) > 0`. If `e(F) ≤ max(1, b)`, `d q ≤ E` and `e(S_1) ≤ e(F) d`, then `e(S_1) < E`. Here `b = ∑ b_i` and `d = [L_1^* : K_1^*(x)]`. -/
theorem step5_multiplicity_lt {E q b eF d e₁ : ℕ} (hq : 2 ≤ q) (hb : b < q) (hE : 0 < E)
    (heF : eF ≤ max 1 b) (hd : d * q ≤ E) (he₁ : e₁ ≤ eF * d) : e₁ < E := by
  have hm : max 1 b < q := max_lt (by omega) hb
  have h1 : e₁ * q ≤ max 1 b * E :=
    calc e₁ * q ≤ eF * d * q := Nat.mul_le_mul_right q he₁
      _ = eF * (d * q) := by ring
      _ ≤ max 1 b * E := Nat.mul_le_mul heF hd
  have h2 : max 1 b * E < q * E := Nat.mul_lt_mul_of_pos_right hm hE
  have h3 : e₁ * q < E * q := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right h3

end StepFive

/-! ### The induction of Lemma 3.69.2 -/

section Monomial

variable {ι : Type*} [DecidableEq ι]

/-- The induction of Lemma 3.69.2 ([Cut09, Lemma 14.3]) on the exponents. Let `P` be a property of exponent vectors (for example: `y^a` has the exponents `a` in a regular system of parameters of a ring that comes from `R` by local blowups along `V`). Assume that for each `a` with `P a` and each set `T ⊆ s` that is minimal with `∑_T (a_i mod e) ≥ e`, there are `j ∈ T` and `a'` with `P a'`, where `a'` is the vector of exponents after the blowup of `(y_i : i ∈ T)` in the chart of `y_j`. Then from each `a` with `P a` we reach an `a'` with `P a'` and `∑_s (a'_i mod e) < e`.

The hypothesis `hstep` is the geometric part of Lemma 3.69.2, which is not in Lean. -/
theorem exists_remainderSum_lt_of_step (e : ℕ) (s : Finset ι) (P : (ι → ℕ) → Prop)
    (hstep : ∀ a, P a → ∀ T ⊆ s, e ≤ ∑ i ∈ T, a i % e →
      (∀ l ∈ T, ∑ i ∈ T.erase l, a i % e < e) →
        ∃ j ∈ T, ∃ a', P a' ∧ a' j = ∑ i ∈ T, a i ∧ (∀ i ∈ T.erase j, a' i = a i ∨ a' i = 0) ∧
          ∀ i ∈ s, i ∉ T → a' i = a i)
    (a : ι → ℕ) (ha : P a) : ∃ a', P a' ∧ ∑ i ∈ s, a' i % e < e := by
  suffices H : ∀ N, ∀ a, P a → ∑ i ∈ s, a i % e = N → ∃ a', P a' ∧ ∑ i ∈ s, a' i % e < e from
    H _ a ha rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a ha hN
    by_cases hlt : ∑ i ∈ s, a i % e < e
    · exact ⟨a, ha, hlt⟩
    · obtain ⟨T, hTs, hTe, hmin⟩ := exists_minimal_subset e (fun i => a i % e) s (by omega)
      obtain ⟨j, hj, a', ha', hj', hT', hout⟩ := hstep a ha T hTs hTe hmin
      have hdec := remainder_sum_lt e hTs hj a a' hTe (hmin j hj) hj' hT' hout
      exact ih _ (by omega) a' ha' rfl

omit [DecidableEq ι] in
/-- The final form of Lemma 3.69.2: `∏ y_i^(a_i) = (∏ y_i^(⌊a_i / e⌋))^e ∏ y_i^(a_i mod e)`. -/
theorem prod_pow_eq_pow_mul_prod_pow_mod {R : Type*} [CommMonoid R] (s : Finset ι) (y : ι → R)
    (a : ι → ℕ) (e : ℕ) :
    ∏ i ∈ s, y i ^ a i = (∏ i ∈ s, y i ^ (a i / e)) ^ e * ∏ i ∈ s, y i ^ (a i % e) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_add, Nat.div_add_mod']

end Monomial

end Singularity.TargetT
