/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2DominanceAtValue
import Singularity.Valuation.T2CaseOneRational
import Singularity.Valuation.T1CaseOneOddDominant
import Singularity.Valuation.T1CutTranscendental

/-!
# The Frobenius reduction over the radical base off the values

This file is part of the Lean work on Target T2 (issue #580) and Target T1 (issue #509) of the milestone S10. It proves the named hypothesis `Singularity.T2CaseOneRational.UnionFrobeniusDescentRational p r` of `Singularity/Valuation/T2CaseOneRational.lean`, and the named hypothesis `Singularity.T1CaseOneOddDominant.RadicalComponentDistance p r` of `Singularity/Valuation/T1CaseOneOddDominant.lean`. This is the Frobenius reduction over the radical base `K_E` at a good centre (Volume 9, Definition 4.3.10 and Corollary 4.3.11 (1) to (5) of the handbook) in the rational case of Case 1, where the distance `λ = w(ϖ)` need not be a value of the base. With `Singularity.T2CaseOneRational.unionCaseOneRational_of_frobeniusDescent`, the tie theorem in its top form (`UnionTieRational p r`) alone gives `UnionCaseOneRational p r`.

## The setting

Let `B` be the base, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Let `ℓ = w(ϖ)` be the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B`. The radical base is a field `E ⊇ B` with `y_i ^ (p ^ n) = u_i ∈ B`, whose `p ^ n`-th powers lie in `B`. The field `F = L(θ, T)` carries the radical grading by the exponents of `y`. The value `ℓ` need not lie in the value group of `F`. So the weights and the descent are stated in `Ω`, and only the component distance is proved in `F`, for the restriction of the valuation of `Ω`.

## Main results

* `Singularity.T2RadicalBase.isValueGrading_comap`, `isValueGrading_map` and `isValueGrading_ulift`: a value grading moves to a restriction, to the image in `Ω`, and to a lifted index type.
* `Singularity.T2RadicalBase.exists_aeval_component_sub_lt_of_radical`: the component distance over `K_E` (Lemmas A3.15 and A3.16 with Corollary 4.3.11 (1) and (5)) in the form of the hypothesis `hcomp` of `Singularity.forall_endpointWeight_pow_le_of_componentDistance_range` (`Singularity/Valuation/T2GoodCentreCut.lean`), with the base `K_E`, the field `Ω` and a point of `F`.
* `Singularity.T2RadicalBase.exists_isFrobeniusDescent_of_radical`: the Frobenius reduction over `K_E` over a general base. Its output is `Singularity.IsFrobeniusDescent` at the greatest lower bound `ℓ`, for the representative `f - (P ^ p - P)` with `P` over the base.
* `Singularity.T2RadicalBase.exists_isFrobeniusDescent_of_roots`: the same result for a coordinate over an intermediate field `B` with a field of roots `E`.
* `Singularity.T2RadicalBase.exists_isFrobeniusDescent_of_root`: the same result over the union base of `ψ`, with the union base of `ψ'(u) = ψ(u) ^ (1 / p ^ n)` as the field of roots.
* `Singularity.T2RadicalBase.unionFrobeniusDescentRational_holds`: the hypothesis `UnionFrobeniusDescentRational p r` holds.
* `Singularity.T2RadicalBase.unionCaseOneRational_of_tie`: `UnionTieRational p r` implies `UnionCaseOneRational p r`.
* `Singularity.T2RadicalBase.exists_radicalComponent_sub_lt`: the distance of a component over `K_E = B(y)` in the setting of Target T1 (Lemmas A3.15 and A3.16 with Corollary 4.3.11 (1) and (5)).
* `Singularity.T2RadicalBase.radicalComponentDistance_holds`: the hypothesis `Singularity.T1CaseOneOddDominant.RadicalComponentDistance p r` of Target T1 holds.
* `Singularity.T2RadicalBase.caseOneIrrational_holds`: the hypothesis `Singularity.T1CaseOne.CaseOneIrrational p r` of Target T1 holds, with `CutValueConstant` and `CutTaylorBound` from `Singularity/Valuation/T1CutTranscendental.lean`.
* `Singularity.T2RadicalBase.localUniformizationDefectOneFinitelyGenerated_of_caseOneRational`: for a prime `p`, `Singularity.T1CaseOne.CaseOneRational p r` alone gives the statement of Target T1.

## The proof

The parts of Corollary 4.3.11 come from merged results.

* (1) The graded `p`-basis of `E` is `Singularity.T2Dominance.gradedPBasis_unionBase`, and `E` is algebraically maximal (`Singularity.T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one`). The extension `F / E` is immediate, and the radical grading of `F` is a value grading (`Singularity.T2DominanceAtValue.isValueGrading_radicalGrading_of_ne`). Its image in `Ω` is a value grading for `W` (`isValueGrading_map`).
* (2) Lemma A3.6 over `E` (`Singularity.T1DominanceAtValue.one_le_valuation_of_not_mem_add`) excludes a constant reduced form. So some reduced coefficient is nonzero at some centre (`hne`), and kernel 10 along the pseudo Cauchy sequence (`Singularity.IsTranscendentalPseudoLimit.exists_frobeniusReduction_of_seq`) gives `r ∈ E[X]` such that `F = f - (r ^ p - r)` has `M(F) = {1}` at a value `w(θ₀ - a₀)` with `a₀ ∈ E`.
* (3) The value `ℓ` is a lower bound of the values `w(θ₀ - e)` with `e ∈ E` (`Singularity.T1DominanceAtValue.le_valuation_sub_of_grading`), and it is the greatest lower bound since `B ⊆ E`. So `M(F) = {1}` holds at `ℓ` (`Singularity.isLinearlyDominant_of_le`).
* (4) Lemma A3.6 and the greatest lower bound give `1 ≤ m` for the weight `m` of the index `1` of `F` (`Singularity.IsTranscendentalPseudoLimit.one_le_endpointWeight_of_isGLB`). In additive notation, `μ' ≤ 0`.
* (5) Write `r = B_0 + ∑_{g ≠ 0} R_g` by the degrees of the radical grading, and let `f₀ = f - (B_0 ^ p - B_0)`. Then `f₀ = F + ∑_{g ≠ 0} (R_g ^ p - R_g)`. The component distance (`Singularity.exists_valuation_component_sub_lt_of_artinSchreier`, Lemmas A3.15 and A3.16) in `F` and the cut form of the weights (`Singularity.IsTranscendentalPseudoLimit.endpointWeight_pow_le_of_artinSchreierCut`) in `Ω` give `x ^ p ≤ m` for each weight `x` of each `R_g`.

None of these steps needs `ℓ` in the value group of the base. The pseudo Cauchy sequence comes from `Singularity.T2Dominance.exists_isTranscendentalPseudoLimit`, and it needs only that the base is algebraically maximal.

## What is not proved

* `UnionTieRational p r` is not proved here. It is Theorem 5.3.7 of the handbook (the tie theorem in the rational case off the values, in its top form). So `UnionCaseOneRational p r` and `Singularity.T2DefectStep.CaseOneDichotomy p r` stay open.
* The hypotheses `CutValueConstant` and `CutTaylorBound` of `Singularity/Valuation/T1CaseOneOddDominant.lean` are not proved here. They are proved in `Singularity/Valuation/T1CutTranscendental.lean`. `Singularity.T1CaseOne.CaseOneRational p r` is not proved.
* `Singularity.T2CaseOneRational.FrobeniusDescentRational p r` for Target T1 is not proved here. The same proof applies with the field of roots `B(y)` of Target T1 in place of the union base of `ψ'`.
* Target T1 and Target T2 of the milestone S10 are not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Definition 4.3.10, Corollary 4.3.11, Lemma 4.2.30, Theorem 4.2.5, Theorem 4.4.4 (the proof, Case 1), and Theorem 5.3.8 with Theorem 5.3.7 for the union base.
-/

open Polynomial hiding monomial
open IntermediateField Finset

namespace Singularity.T2RadicalBase

open T1DescentAssembly T1DominanceAtValue T2Assembly T2UnionMaximal T2Dominance T2DominanceAtValue

universe u

/-! ### Value gradings -/

section Grading

variable {F Ω Γ₀ G : Type*} [Field F] [Field Ω] [LinearOrderedCommGroupWithZero Γ₀] [Zero G]

/-- **A value grading for the restriction.** A value grading of `F` for the restriction of `W` to `F` is a value grading for the valuation `w ∘ f`, where `w` is the valuation of `W`. The two valuations compare the values in the same way. -/
theorem isValueGrading_comap {W : ValuationSubring Ω} (f : F →+* Ω) {V : G → AddSubmonoid F}
    (hV : IsValueGrading (W.comap f).valuation V) : IsValueGrading (W.valuation.comap f) V where
  one_mem := hV.one_mem
  mul_mem := hV.mul_mem
  valuation_ne := fun hab hx hy hx0 hy0 h =>
    hV.valuation_ne hab hx hy hx0 hy0 ((valuation_eq_iff_of_comap_eq rfl _ _).2 h)

/-- **The image of a value grading.** Let `V` be a value grading of `F` for the valuation `w ∘ f`. Then the images `f(V_a)` form a value grading of `Ω` for `w`. -/
theorem isValueGrading_map (w : Valuation Ω Γ₀) (f : F →+* Ω) {V : G → AddSubmonoid F}
    (hV : IsValueGrading (w.comap f) V) : IsValueGrading w fun a => (V a).map f where
  one_mem := AddSubmonoid.mem_map.2 ⟨1, hV.one_mem, map_one f⟩
  mul_mem := by
    rintro a _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact AddSubmonoid.mem_map.2 ⟨x * y, hV.mul_mem hx hy, map_mul f x y⟩
  valuation_ne := by
    rintro a b _ _ hab ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hx0 hy0 h
    exact hV.valuation_ne hab hx hy (fun h0 => hx0 (by rw [h0, map_zero]))
      (fun h0 => hy0 (by rw [h0, map_zero])) h

/-- **A value grading on a lifted index type.** A value grading indexed by `G` gives a value grading indexed by `ULift G`. -/
theorem isValueGrading_ulift {w : Valuation F Γ₀} {V : G → AddSubmonoid F}
    (hV : IsValueGrading w V) : IsValueGrading w fun a : ULift.{u} G => V a.down where
  one_mem := hV.one_mem
  mul_mem := hV.mul_mem
  valuation_ne := fun hab hx hy hx0 hy0 h =>
    hV.valuation_ne (fun h' => hab (ULift.down_injective h')) hx hy hx0 hy0 h

end Grading

/-! ### The component distance in the form of `hcomp` -/

section Component

variable {E F Ω G ιE : Type*} [Field E] [Field F] [Field Ω] [Algebra E F] [Algebra F Ω]
  [Algebra E Ω] [IsScalarTower E F Ω] [Zero G] [Fintype ιE] {W : ValuationSubring Ω} {p : ℕ}
  [Fact p.Prime]

/-- **The component distance over the radical base** (Volume 9, Lemmas A3.15 and A3.16 with Corollary 4.3.11 (1) and (5) of the handbook). Let `E = K_E` have a graded `p`-basis, let `F ⊇ E` be immediate over `E` for the restriction of the valuation of `Ω`, and let `V` be a value grading of `F` such that each element of `E` is a graded sum. Let `θ` have the degree `0`, let `R_g(t)` have the degree `g ≠ 0` for each `g ∈ S`, and let `T = θ - ∑_{g ∈ S} R_g(t)` satisfy `T ^ p - T = F_E(t)`. Then each `R_g` satisfies the hypothesis `hcomp` of `Singularity.forall_endpointWeight_pow_le_of_componentDistance_range` for the base `E`, the field `Ω` and the point `t`: if some `w(F_E(t) - c)` with `c ∈ E` is less than `ρ ^ p` and `1 < ρ`, then some `w(R_g(t) - e)` with `e ∈ E` is less than `ρ`. The value `ρ` need not be a value of `F`. -/
theorem exists_aeval_component_sub_lt_of_radical [MulArchimedean W.ValueGroup] [CharP F p]
    {vE : Valuation E W.ValueGroup} {xE : ιE → E} (hBE : GradedPBasis vE p xE)
    (hLE : ImmediateOver vE (W.valuation.comap (algebraMap F Ω))) {V : G → AddSubmonoid F}
    (hV : IsValueGrading (W.valuation.comap (algebraMap F Ω)) V)
    (hE : ∀ e : E, ∃ U : Finset G, ∃ d : G → E,
      e = ∑ a ∈ U, d a ∧ ∀ a ∈ U, algebraMap E F (d a) ∈ V a)
    {t θ : F} (hθ : θ ∈ V 0) {S : Finset G} (hS : (0 : G) ∉ S) {FE : E[X]} {R : G → E[X]}
    (hR : ∀ g ∈ S, aeval t (R g) ∈ V g)
    (hg : (θ - ∑ g ∈ S, aeval t (R g)) ^ p - (θ - ∑ g ∈ S, aeval t (R g)) = aeval t FE) :
    ∀ a ∈ S, ∀ ρ : W.ValueGroup, 1 < ρ →
      (∃ c : E, W.valuation (aeval (algebraMap F Ω t) FE - algebraMap E Ω c) < ρ ^ p) →
        ∃ e : E, W.valuation (aeval (algebraMap F Ω t) (R a) - algebraMap E Ω e) < ρ := by
  intro a ha ρ hρ hc
  obtain ⟨c, hc⟩ := hc
  have hc' : ∃ c : E,
      W.valuation.comap (algebraMap F Ω) (aeval t FE - algebraMap E F c) < ρ ^ p := by
    refine ⟨c, ?_⟩
    rw [Valuation.comap_apply, map_sub (algebraMap F Ω), ← aeval_algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    exact hc
  obtain ⟨e, he⟩ := exists_valuation_component_sub_lt_of_artinSchreier hBE hLE hV hE hθ hS hR hg
    hρ hc' ha
  refine ⟨e, ?_⟩
  rw [Valuation.comap_apply, map_sub (algebraMap F Ω), ← aeval_algebraMap_apply,
    ← IsScalarTower.algebraMap_apply] at he
  exact he

end Component

/-! ### The Frobenius reduction over the radical base -/

section Descent

variable {K Ω G : Type u} {N E F σ ι ιE Γ₁ : Type*} [Field K] [Field N] [Field E] [Field F]
  [Field Ω] [Algebra K N] [Algebra N F] [Algebra K F] [IsScalarTower K N F] [Algebra K E]
  [Algebra E F] [IsScalarTower K E F] [Algebra F Ω] [Algebra K Ω] [Algebra E Ω] [Algebra N Ω]
  [IsScalarTower K F Ω] [IsScalarTower E F Ω] [IsScalarTower N F Ω] [IsScalarTower K E Ω]
  [Zero G] [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype ιE]
  [LinearOrderedCommGroupWithZero Γ₁] {W : ValuationSubring Ω} {p : ℕ} [Fact p.Prime]
  [CharP K p]

set_option maxHeartbeats 800000 in
/-- **The Frobenius reduction over the radical base** (Volume 9, Corollary 4.3.11 of the handbook, over a general base). Let `K` be the base, `N ⊇ K` a field with the coordinate `t`, `E = K_E` a field of roots with `y_i ^ (p ^ n) = u_i ∈ K`, and `F ⊇ N, E` a field with a value grading `V` for the restriction of the valuation of `Ω`. Let `ℓ` be the greatest lower bound of the values `w(t - a)` with `a ∈ K`. It need not be a value. Let `x` be a graded `p`-basis of `K` of monomials in `u`, let `E` have a graded `p`-basis `x_E`, and let `F` be immediate over `E`. Let `f ∈ K[X]` have degree less than `p ^ (n + 1)`, let `θ₁` of degree `0` have `θ₁ ^ p - θ₁ = f(t)`, and assume Lemma A3.6 over `E` (`hA36`). Then there is `P ∈ K[X]` such that `f - (P ^ p - P)` is the result of a Frobenius reduction at the weight `ℓ` (`Singularity.IsFrobeniusDescent`).

The proof is the proof of `Singularity.exists_dominantIndex_one_of_descent_of_radical`, up to the descent. The weights are in `Ω`, and the component distance is in `F`. -/
theorem exists_isFrobeniusDescent_of_radical [MulArchimedean W.ValueGroup] {v : Valuation K Γ₁}
    {x : ι → K} (hB : GradedPBasis v p x) {V : G → AddSubmonoid F}
    (hV : IsValueGrading (W.valuation.comap (algebraMap F Ω)) V)
    (hV0 : ∀ y : N, algebraMap N F y ∈ V 0) {t : N} {c : ℕ → K}
    (hT : IsTranscendentalPseudoLimit W c (algebraMap N Ω t)) {ℓ : W.ValueGroup} (hℓ0 : ℓ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => W.valuation (algebraMap N Ω t - algebraMap K Ω a)) ℓ)
    {n : ℕ} {u : σ → K} (hx : ∀ i, ∃ d : σ → ℕ, x i = ∏ j, u j ^ d j) {y : σ → E}
    (hy : ∀ i, y i ^ p ^ n = algebraMap K E (u i))
    (hEK : ∀ e : E, ∃ b : K, e ^ p ^ n = algebraMap K E b)
    {deg : (σ → Fin (p ^ n)) → G} (hdeg : Function.Injective deg)
    (hyV : ∀ a, algebraMap E F (∏ i, y i ^ (a i : ℕ)) ∈ V (deg a))
    {vE : Valuation E W.ValueGroup} {xE : ιE → E} (hBE : GradedPBasis vE p xE)
    (hLE : ImmediateOver vE (W.valuation.comap (algebraMap F Ω))) {f : K[X]}
    (hdegf : f.natDegree < p ^ (n + 1)) {θ₁ : F} (hθ₁0 : θ₁ ∈ V 0)
    (hθ₁ : θ₁ ^ p - θ₁ = algebraMap N F (aeval t f))
    (hA36 : ∀ P : E[X], ∀ b : E, 1 ≤ W.valuation (aeval (algebraMap N Ω t) f -
      (aeval (algebraMap N Ω t) P ^ p - aeval (algebraMap N Ω t) P) - algebraMap E Ω b)) :
    ∃ P : K[X], IsFrobeniusDescent W p (algebraMap N Ω t) ℓ (f - (P ^ p - P)) := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  set tΩ := algebraMap N Ω t with htΩ
  set tF := algebraMap N F t with htFdef
  have htF : algebraMap F Ω tF = tΩ := (IsScalarTower.algebraMap_apply N F Ω t).symm
  have hK0 : ∀ b : K, algebraMap K F b ∈ V 0 := fun b => by
    rw [IsScalarTower.algebraMap_apply K N F]
    exact hV0 _
  have hK0E : ∀ b : K, algebraMap E F (algebraMap K E b) ∈ V 0 := fun b => by
    rw [← IsScalarTower.algebraMap_apply K E F]
    exact hK0 b
  obtain ⟨fE, hfE⟩ : ∃ fE : E[X], fE = f.map (algebraMap K E) := ⟨_, rfl⟩
  have hevalE : aeval tΩ fE = aeval tΩ f := by rw [hfE, aeval_map_algebraMap]
  have hevalF : aeval tF fE = algebraMap N F (aeval t f) := by
    rw [hfE, aeval_map_algebraMap, htFdef, aeval_algebraMap_apply]
  -- The roots of the Taylor coefficients at the centres `c m`.
  have hK := isBoxSum_of_gradedPBasis hB hx n
  choose root hroot using exists_pow_eq_algebraMap_of_isBoxSum hy hK
  have hdegE : fE.natDegree < p ^ (n + 1) := by
    rwa [hfE, natDegree_map_eq_of_injective (algebraMap K E).injective]
  have hfam : ∀ m, ∃ s : ℕ → ℕ → E,
      (∀ k ∈ Icc 1 fE.natDegree, s k 0 = (hasseDeriv k fE).eval (algebraMap K E (c m))) ∧
      ∀ k ∈ Icc 1 fE.natDegree, ∀ i < k.factorization p, s k (i + 1) ^ p = s k i := fun m =>
    exists_rootFamily fE (algebraMap K E (c m)) hdegE
      (fun k => root ((hasseDeriv k f).eval (c m))) fun k _ => by
        rw [hroot, hfE, hasseDeriv_map, eval_map, eval₂_at_apply]
  choose s hs0 hs using hfam
  -- Lemma A3.6 excludes a constant reduced form (Corollary 4.3.11 (2)).
  have hC : ∀ r : E[X], ∀ b : E, fE - (r ^ p - r) ≠ Polynomial.C b := by
    intro r b h
    have h' := congrArg (aeval tΩ) h
    rw [map_sub, map_sub, map_pow, aeval_C, hevalE, ← sub_eq_zero] at h'
    have h1 := hA36 r b
    rw [h', map_zero] at h1
    exact absurd h1 (not_le.mpr zero_lt_one)
  -- Kernel 10 over `E` at a centre `a₀ ∈ E`.
  have hTE : IsTranscendentalPseudoLimit W (fun m => algebraMap K E (c m)) tΩ :=
    isTranscendentalPseudoLimit_map_of_pow_eq hT hEK
  obtain ⟨n₁, r, hF₀⟩ := hTE.exists_frobeniusReduction_of_seq fE s hs0 hs hC
  -- The greatest lower bound over `E` (Corollary 4.3.11 (3)).
  have hspan := exists_sum_algebraMap_mul_prod hy hEK hK
  have hℓE : ∀ e : E, ℓ ≤ W.valuation (tΩ - algebraMap E Ω e) := by
    intro e
    have h := le_valuation_sub_of_grading (N := N) (M := F) (K := K) (E := E) hV hV0 hdeg hyV
      hspan (t := t) (ℓ := ℓ) (fun a => by
        change ℓ ≤ W.valuation (algebraMap F Ω (algebraMap N F t - algebraMap K F a))
        rw [map_sub, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
        exact hglb.1 ⟨a, rfl⟩) e
    change ℓ ≤ W.valuation (algebraMap F Ω (algebraMap N F t - algebraMap E F e)) at h
    rwa [map_sub, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
  have hglbE : IsGLB (Set.range fun e : E => W.valuation (tΩ - algebraMap E Ω e)) ℓ := by
    refine ⟨by rintro _ ⟨e, rfl⟩; exact hℓE e, fun ℓ' h => hglb.2 ?_⟩
    rintro _ ⟨a, rfl⟩
    have h' := h ⟨algebraMap K E a, rfl⟩
    beta_reduce at h' ⊢
    rwa [← IsScalarTower.algebraMap_apply] at h'
  -- The bound `1 ≤ m` (Corollary 4.3.11 (4)).
  set FE := fE - (r ^ p - r) with hFEdef
  have hm := hTE.one_le_endpointWeight_of_isGLB hglbE FE hF₀ fun b => by
    rw [hFEdef, map_sub (aeval (R := E) tΩ), map_sub (aeval (R := E) tΩ), map_pow, hevalE]
    exact hA36 r b
  -- The graded sum of `E`.
  have hE := exists_gradedSum hV hK0E hyV hspan
  -- The decomposition `r = ∑_a y ^ a B_a`.
  choose β hβ using hspan
  obtain ⟨Bp, hBp⟩ : ∃ Bp : (σ → Fin (p ^ n)) → K[X],
      Bp = fun a => ∑ k ∈ r.support, Polynomial.monomial k (β (r.coeff k) a) := ⟨_, rfl⟩
  have hBc : ∀ a k, (Bp a).coeff k = if k ∈ r.support then β (r.coeff k) a else 0 := by
    intro a k
    simp only [hBp, finsetSum_coeff, coeff_monomial, sum_ite_eq']
  have hrdec : r = ∑ a, Polynomial.C (∏ i, y i ^ (a i : ℕ)) * (Bp a).map (algebraMap K E) := by
    ext k
    simp only [finsetSum_coeff, coeff_C_mul, coeff_map, hBc]
    by_cases hk : k ∈ r.support
    · simp only [ite_eq_left hk]
      conv_lhs => rw [← hβ (r.coeff k)]
      exact sum_congr rfl fun a _ => mul_comm _ _
    · simp only [ite_eq_right hk, map_zero, mul_zero, sum_const_zero]
      exact notMem_support_iff.mp hk
  -- The component of degree `0`.
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : σ → Fin (p ^ n), ∀ i, (a₀ i : ℕ) = 0 :=
    ⟨fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩, fun _ => rfl⟩
  have hY0 : ∏ i, y i ^ (a₀ i : ℕ) = 1 := by simp only [ha₀, pow_zero, prod_const_one]
  have hdeg0 : deg a₀ = 0 := by
    by_contra h
    have h1 := hyV a₀
    rw [hY0, map_one] at h1
    exact hV.valuation_ne h h1 hV.one_mem one_ne_zero one_ne_zero rfl
  obtain ⟨R, hR⟩ : ∃ R : G → E[X], R = fun g => ∑ a with deg a = g,
      Polynomial.C (∏ i, y i ^ (a i : ℕ)) * (Bp a).map (algebraMap K E) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset G, S = (univ.image deg).erase 0 := ⟨_, rfl⟩
  have hS0 : (0 : G) ∉ S := by
    rw [hS]
    exact notMem_erase 0 _
  have hr' : r = (Bp a₀).map (algebraMap K E) + ∑ g ∈ S, R g := by
    have h1 : ∑ g ∈ univ.image deg, ∑ a with deg a = g,
        Polynomial.C (∏ i, y i ^ (a i : ℕ)) * (Bp a).map (algebraMap K E) =
          ∑ a, Polynomial.C (∏ i, y i ^ (a i : ℕ)) * (Bp a).map (algebraMap K E) :=
      sum_fiberwise_of_maps_to (fun a _ => mem_image_of_mem deg (mem_univ a)) _
    rw [hrdec, ← h1, ← add_sum_erase _ _ (mem_image_of_mem deg (mem_univ a₀)), hdeg0]
    congr 1
    · rw [sum_eq_single_of_mem a₀ (mem_filter.mpr ⟨mem_univ _, hdeg0⟩) fun b hb hba =>
        absurd (hdeg ((mem_filter.mp hb).2.trans hdeg0.symm)) hba, hY0, map_one, one_mul]
    · rw [hS, hR]
  -- The components of degree `g ≠ 0`.
  have hCF : ∀ g ∈ S, ∀ k, ((R g).map (algebraMap E F)).coeff k ∈ V g := by
    intro g _ k
    rw [coeff_map, hR]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_map, map_sum]
    refine sum_mem fun a ha => ?_
    rw [map_mul, mul_comm, ← (mem_filter.mp ha).2]
    exact hV.mul_mem (hK0E _) (hyV a)
  have hz : ∀ g ∈ S, aeval tF (R g) ∈ V g := fun g hg => by
    have h := hV.eval_hasseDeriv_mem (hV0 t) (hCF g hg) 0
    rwa [hasseDeriv_zero', eval_map_algebraMap] at h
  -- The descent `f₀ = F + ∑_g (R_g ^ p - R_g)` over `Ω`.
  have hf₀ : (f - ((Bp a₀) ^ p - Bp a₀)).map (algebraMap K Ω) =
      FE.map (algebraMap E Ω) +
        ∑ g ∈ S, ((R g).map (algebraMap E Ω) ^ p - (R g).map (algebraMap E Ω)) := by
    rw [hFEdef, hr', hfE]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sum,
      Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [add_pow_char, sum_pow_char, sum_sub_distrib]
    abel
  -- The Artin-Schreier root of `f₀(t)` and the component distance in `F` (Corollary 4.3.11 (5)).
  set b₀ := algebraMap N F (aeval t (Bp a₀)) with hb₀
  have hθ0 : θ₁ - b₀ ∈ V 0 := by
    rw [sub_eq_add_neg]
    exact add_mem hθ₁0 (neg_mem_of_charP p (hV0 _))
  have hrF : aeval tF r = b₀ + ∑ g ∈ S, aeval tF (R g) := by
    rw [hr', map_add, map_sum, aeval_map_algebraMap, hb₀, htFdef, aeval_algebraMap_apply]
  have hg : (θ₁ - b₀ - ∑ g ∈ S, aeval tF (R g)) ^ p - (θ₁ - b₀ - ∑ g ∈ S, aeval tF (R g)) =
      aeval tF FE := by
    have hFt : aeval tF FE = aeval tF fE - (aeval tF r ^ p - aeval tF r) := by
      rw [hFEdef, map_sub, map_sub, map_pow]
    rw [hFt, hevalF, ← hθ₁, hrF, add_pow_char, sub_pow_char, sub_pow_char]
    ring
  have hcut := exists_aeval_component_sub_lt_of_radical hBE hLE hV hE hθ0 hS0 hz hg
  rw [htF] at hcut
  -- The conclusion.
  refine ⟨Bp a₀, G, inferInstance, fun a => (V a).map (algebraMap F Ω), S,
    fun g => (R g).map (algebraMap E Ω), FE.map (algebraMap E Ω),
    isValueGrading_map W.valuation (algebraMap F Ω) hV, fun b => ?_, ?_, hS0, ?_, hf₀,
    isLinearlyDominant_of_le W.valuation hF₀ hℓ0 (hℓE _), hm, fun a ha i hi => ?_⟩
  · refine AddSubmonoid.mem_map.2 ⟨algebraMap K F b, hK0 b, ?_⟩
    exact (IsScalarTower.algebraMap_apply K F Ω b).symm
  · exact AddSubmonoid.mem_map.2 ⟨tF, hV0 t, htF⟩
  · intro g hg k
    refine AddSubmonoid.mem_map.2 ⟨_, hCF g hg k, ?_⟩
    rw [coeff_map, coeff_map, ← IsScalarTower.algebraMap_apply]
  · exact hTE.endpointWeight_pow_le_of_artinSchreierCut hℓE FE hF₀ hm (R a) hp.ne_zero
      (hcut a ha) hi

end Descent

/-! ### The Frobenius reduction for a coordinate over an intermediate field -/

section Core

set_option maxHeartbeats 1600000 in
/-- **The Frobenius reduction over a base with a field of roots.** Let `θ₀` be a coordinate of `L` over a base `B`, let `L(θ)/L` be a defect step, and let `ℓ = w(ϖ)` be the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B`. It need not be a value of `B`. Let `E ⊇ B` be a field of roots as in `Singularity.T2DominanceAtValue.exists_isLinearlyDominant_of_roots`. Let `g₀ ∈ B[X]` have degree less than `p ^ (n + 1)` with `g₀(θ₀) = ℘(θ) - ℘(s₀)` for some `s₀ ∈ L`. Then there are `c ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` such that `g` is the result of a Frobenius reduction at the weight `ℓ` (`Singularity.IsFrobeniusDescent`).

The proof feeds `exists_isFrobeniusDescent_of_radical` with `K = B`, `N = L`, `E`, and `F = L(θ, T)` with the radical grading. The setting of the fields is the setting of `exists_isLinearlyDominant_of_roots`. -/
theorem exists_isFrobeniusDescent_of_roots {k Ω : Type u} [Field k] {p : ℕ} [CharP k p]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω} [MulArchimedean W.ValueGroup]
    {L B E : IntermediateField k Ω} {θ₀ θ : Ω} (hC : IsCoordinateOver W B L θ₀)
    (hD : IsDefectStep p k W L θ) {r n : ℕ} {u y : Fin r → Ω} (hu : ∀ i, u i ∈ B)
    (hyE : ∀ i, y i ∈ E) (hy : ∀ i, y i ^ p ^ n = u i) {T : Set Ω}
    (hTB : ∀ t ∈ T, t ^ p ^ n ∈ B) (hBE : B ≤ E) (hET : E ≤ B ⊔ adjoin k T)
    (hX : GradedPBasis (W.valuation.comap (algebraMap B Ω)) p
      fun a : Fin r → Fin p => ∏ i, (⟨u i, hu i⟩ : B) ^ (a i : ℕ))
    (hXE : GradedPBasis (W.valuation.comap (algebraMap E Ω)) p
      fun a : Fin r → Fin p => ∏ i, (⟨y i, hyE i⟩ : E) ^ (a i : ℕ))
    (hmax : IsAlgebraicallyMaximalIn E W.valuation)
    (hvalE : ∀ b ∈ B, b ≠ 0 → ∃ d ∈ E, W.valuation b = W.valuation d ^ p ^ n)
    (hres : ∀ e : Ω, W.valuation e = 1 → ∃ d ∈ E, W.valuation (e - d) < 1)
    (hsep : ∀ c ∈ B, ∀ c' ∈ B, c ≠ 0 → c' ≠ 0 → ∀ a b : Fin r → Fin (p ^ n), a ≠ b →
      W.valuation (c * ∏ i, y i ^ (a i : ℕ)) ≠ W.valuation (c' * ∏ i, y i ^ (b i : ℕ)))
    {cs : ℕ → B} (hc : IsTranscendentalPseudoLimit W cs θ₀)
    {s₀ : Ω} (hs₀ : s₀ ∈ L) {g₀ : B[X]} (hg₀ : aeval θ₀ g₀ = (θ ^ p - θ) - (s₀ ^ p - s₀))
    (hdeg : g₀.natDegree < p ^ (n + 1)) {ϖ : Ω} (hϖ0 : ϖ ≠ 0)
    (hglb : IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap B Ω b)) (W.valuation ϖ)) :
    ∃ c ∈ L, ∃ g : B[X], aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧
      IsFrobeniusDescent W p θ₀ (W.valuation ϖ) g := by
  classical
  -- The characteristic.
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  -- The base, the coordinate and the defect step.
  have hBL : B ≤ L := T2Perturbation.IsCoordinateOver.base_le hC
  have hvalθ := T2DefectStep.value_of_isDefectStep hC hD
  have hθ₀L : θ₀ ∈ L := hC.mem
  have hzL : θ ^ p - θ ∈ L := hD.artinSchreier
  -- The fields.
  obtain ⟨Lθ, hLθ⟩ : ∃ Lθ : IntermediateField k Ω, L ⊔ adjoin k {θ} = Lθ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField k Ω, Lθ ⊔ adjoin k T = F := ⟨_, rfl⟩
  have hLLθ : L ≤ Lθ := hLθ ▸ le_sup_left
  have hθLθ : θ ∈ Lθ := hLθ ▸ (le_sup_right : adjoin k {θ} ≤ _) (subset_adjoin k _ rfl)
  have hLθF : Lθ ≤ F := hF ▸ le_sup_left
  have hBLθ : B ≤ Lθ := hBL.trans hLLθ
  have hKEP : E ≤ L ⊔ adjoin k T := hET.trans (sup_le_sup_right hBL _)
  have hLEF : L ⊔ adjoin k T ≤ F := hF ▸ sup_le_sup_right hLLθ _
  have hKEF : E ≤ F := hKEP.trans hLEF
  -- The algebras.
  let : Algebra B L := (inclusion hBL).toRingHom.toAlgebra
  let : Algebra L F := (inclusion (hLLθ.trans hLθF)).toRingHom.toAlgebra
  let : Algebra B F := (inclusion (hBLθ.trans hLθF)).toRingHom.toAlgebra
  let : Algebra B E := (inclusion hBE).toRingHom.toAlgebra
  let : Algebra E F := (inclusion hKEF).toRingHom.toAlgebra
  have : IsScalarTower B L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- The valuations.
  let wF := W.valuation.comap (algebraMap F Ω)
  let vE := wF.comap (algebraMap E F)
  -- The elements.
  let tL : L := ⟨θ₀, hθ₀L⟩
  let zB : Fin r → B := fun i => ⟨u i, hu i⟩
  let yE : Fin r → E := fun i => ⟨y i, hyE i⟩
  have hyEB : ∀ i, yE i ^ p ^ n = algebraMap B E (zB i) := fun i => Subtype.ext (hy i)
  have hθ₀ : algebraMap L Ω tL = θ₀ := rfl
  have hLΩ : ∀ g : B[X], algebraMap L Ω (aeval tL g) = aeval θ₀ g := fun g => by
    rw [← aeval_algebraMap_apply, hθ₀]
  -- The graded `p`-bases of `B` and of `E`.
  have hx : ∀ a : Fin r → Fin p, ∃ d : Fin r → ℕ, ∏ i, zB i ^ (a i : ℕ) = ∏ j, zB j ^ d j :=
    fun a => ⟨fun j => a j, rfl⟩
  have hEK : ∀ e : E, ∃ b : B, e ^ p ^ n = algebraMap B E b := fun e =>
    ⟨⟨_, pow_mem_of_mem_sup hTB (hET e.2)⟩, Subtype.ext rfl⟩
  have hBE' : GradedPBasis vE p fun a : Fin r → Fin p => ∏ i, yE i ^ (a i : ℕ) :=
    gradedPBasis_of_le_iff (fun _ _ => Iff.rfl) hXE
  -- The values and residues of `F`.
  have hFpow : ∀ e ∈ F, e ^ p ^ n ∈ Lθ := fun e he =>
    pow_mem_of_mem_sup (fun t ht => hBLθ (hTB t ht)) (hF ▸ he)
  have hvalF' : ∀ e ∈ F, e ≠ 0 → ∃ d ∈ E, W.valuation e = W.valuation d := by
    intro e he he0
    obtain ⟨b, hb, hbe⟩ := hvalθ _ (hLθ ▸ hFpow e he) (pow_ne_zero _ he0)
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hbe
      exact pow_ne_zero _ he0 hbe
    obtain ⟨d, hd, hdb⟩ := hvalE b hb hb0
    refine ⟨d, hd, (pow_left_inj₀ zero_le zero_le (pow_ne_zero n hp.ne_zero)).1 ?_⟩
    rw [← map_pow, hbe, hdb]
  -- The immediate extension `F / E` (Corollary 4.3.11 (1)).
  have hLE : ImmediateOver vE wF := by
    refine immediateOver_of_values wF (fun _ _ => Iff.rfl) (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨d, hd, h⟩ := hvalF' u u.2 fun h0 => hu (Subtype.ext h0)
      exact ⟨⟨d, hd⟩, h⟩
    · obtain ⟨d, hd, h⟩ := hres u hu
      exact ⟨⟨d, hd⟩, h⟩
  -- Lemma 4.2.30 (1) over `E`.
  have hθLE : θ ∉ L ⊔ adjoin k T := fun h =>
    hD.not_mem (mem_of_mem_sup_of_artinSchreier (n := n) (fun t ht => hBL (hTB t ht)) hzL h)
  have h5' : ∀ e ∈ E, ∀ x ∈ L ⊔ adjoin k T, θ ^ p - θ ≠ e + (x ^ p - x) :=
    fun e he x hx => artinSchreier_ne_of_isAlgebraicallyMaximalIn hmax hKEP hLEF
      (hLθF hθLθ) hθLE hvalF' (fun e _ he1 => hres e he1) he hx
  -- The value grading (Corollary 4.3.11 (1)).
  have hV₁ := isValueGrading_radicalGrading_of_ne (q := p ^ n) (S := Lθ) (B := B) (F := F)
    (fun c hc hc0 => hvalθ c (hLθ ▸ hc) hc0) hsep
  have hV : IsValueGrading wF fun a : ULift.{u} (Fin r → Fin (p ^ n)) =>
      radicalGrading (q := p ^ n) Lθ F y a.down :=
    isValueGrading_ulift (isValueGrading_comap (algebraMap F Ω) hV₁)
  have hV0 : ∀ v : L, algebraMap L F v ∈ radicalGrading (q := p ^ n) Lθ F y
      (0 : ULift.{u} (Fin r → Fin (p ^ n))).down :=
    fun v => ⟨v, hLLθ v.2, by simp; rfl⟩
  have hyV : ∀ a : Fin r → Fin (p ^ n), algebraMap E F (∏ i, yE i ^ (a i : ℕ)) ∈
      radicalGrading (q := p ^ n) Lθ F y (ULift.up.{u} a).down :=
    fun a => ⟨1, one_mem _, by simp [yE]; rfl⟩
  -- Lemma A3.6 over `E`.
  have hT' : ∀ t ∈ T, IsIntegral L t := fun t ht =>
    IsIntegral.of_pow (pow_pos hp.pos n) (isIntegral_algebraMap (x := (⟨_, hBL (hTB t ht)⟩ : L)))
  have hA : ∀ x ∈ L ⊔ adjoin k T, ∀ e ∈ E,
      1 ≤ W.valuation ((θ ^ p - θ) - (x ^ p - x) - e) := fun x hx e he =>
    one_le_valuation_of_not_mem_add (T2DefectStep.isHenselianIn_of_isCoordinateOver hC) hT' hKEP
      ((le_sup_left : L ≤ _) hzL) h5' hx he
  have hA36 : ∀ P : E[X], ∀ b : E, 1 ≤ W.valuation (aeval (algebraMap L Ω tL) g₀ -
      (aeval (algebraMap L Ω tL) P ^ p - aeval (algebraMap L Ω tL) P) - algebraMap E Ω b) := by
    intro P b
    have hPx : s₀ + aeval θ₀ P ∈ L ⊔ adjoin k T :=
      add_mem ((le_sup_left : L ≤ _) hs₀) (aeval_mem (fun e => hKEP e.2)
        ((le_sup_left : L ≤ _) hθ₀L) P)
    have h := hA _ hPx b b.2
    rw [hθ₀, hg₀, show algebraMap E Ω b = (b : Ω) from rfl]
    convert h using 3
    rw [add_pow_char]
    ring
  -- The Artin-Schreier root.
  have hθ₁F : θ - s₀ ∈ F := hLθF (sub_mem hθLθ (hLLθ hs₀))
  have hθ₁0 : (⟨θ - s₀, hθ₁F⟩ : F) ∈ radicalGrading (q := p ^ n) Lθ F y
      (0 : ULift.{u} (Fin r → Fin (p ^ n))).down :=
    ⟨θ - s₀, sub_mem hθLθ (hLLθ hs₀), by simp⟩
  have hθ₁ : (⟨θ - s₀, hθ₁F⟩ : F) ^ p - ⟨θ - s₀, hθ₁F⟩ = algebraMap L F (aeval tL g₀) := by
    apply Subtype.ext
    change (θ - s₀) ^ p - (θ - s₀) = algebraMap L Ω (aeval tL g₀)
    rw [hLΩ, hg₀, sub_pow_char]
    ring
  -- The Frobenius reduction.
  have hglb' : IsGLB (Set.range fun a : B => W.valuation (algebraMap L Ω tL - algebraMap B Ω a))
      (W.valuation ϖ) := hglb
  obtain ⟨P, hP⟩ := exists_isFrobeniusDescent_of_radical (K := B) (N := L) (E := E) (F := F)
    (Ω := Ω) (W := W) (G := ULift.{u} (Fin r → Fin (p ^ n)))
    (x := fun a : Fin r → Fin p => ∏ i, zB i ^ (a i : ℕ)) (u := zB) (y := yE) (n := n)
    (deg := ULift.up) (V := fun a => radicalGrading (q := p ^ n) Lθ F y a.down) hX hV hV0
    (t := tL) hc ((Valuation.ne_zero_iff _).2 hϖ0) hglb' hx hyEB hEK ULift.up_injective hyV hBE'
    hLE hdeg hθ₁0 hθ₁ hA36
  -- The conclusion in `Ω`.
  refine ⟨s₀ + aeval θ₀ P, add_mem hs₀ (aeval_mem (fun e => hBL e.2) hθ₀L P), g₀ - (P ^ p - P),
    ?_, hP⟩
  rw [map_sub, map_sub, map_pow, hg₀, sub_pow_char, add_pow_char]
  ring

end Core

/-! ### The Frobenius reduction over the union base -/

section Roots

variable {p r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω} {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}
  {ψ ψ' : V.ValueGroupˣ →* Ωˣ} {n : ℕ}

/-- **The Frobenius reduction over the union base of the roots** (Volume 9, Corollary 4.3.11 of the handbook, in the setting of Target T2). Let `ψ'(u) ^ (p ^ n) = ψ(u)`, and let `B` be the union base of `ψ`. Let `g₀ ∈ B[X]` have degree less than `p ^ (n + 1)` with `g₀(θ₀) = ℘(θ) - ℘(s₀)`, and let `ℓ = w(ϖ)` be the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B`. Then there are `c ∈ L` and `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)` such that `f` is the result of a Frobenius reduction at the weight `ℓ`. The field of roots is the union base of `ψ'`, as in `Singularity.T2DominanceAtValue.exists_isLinearlyDominant_of_root`. -/
theorem exists_isFrobeniusDescent_of_root [Fact p.Prime] (hS : IsT2Setting r k K Ω V W)
    (hd : IsMonomialData p V g x) (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1)
    (hψ' : ∀ u, (ψ' u : Ω) ^ p ^ n = ψ u) {L : IntermediateField k Ω} {θ₀ θ : Ω}
    (hC : IsCoordinateOver W (unionBase k W ψ) L θ₀) (hD : IsDefectStep p k W L θ)
    {cs : ℕ → unionBase k W ψ} (hc : IsTranscendentalPseudoLimit W cs θ₀)
    {s₀ : Ω} (hs₀ : s₀ ∈ L) {g₀ : (unionBase k W ψ)[X]}
    (hg₀ : aeval θ₀ g₀ = (θ ^ p - θ) - (s₀ ^ p - s₀)) (hdeg : g₀.natDegree < p ^ (n + 1))
    {ϖ : Ω} (hϖ0 : ϖ ≠ 0)
    (hglb : IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
      (W.valuation ϖ)) :
    ∃ c ∈ L, ∃ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
      IsFrobeniusDescent W p θ₀ (W.valuation ϖ) f := by
  have hp : p.Prime := Fact.out
  have := mulArchimedean_of_isT2Setting hS
  have : MulArchimedean W.ValueGroup := T1DominanceInputs.mulArchimedean_of_units
  have h1' : ∀ u : V.ValueGroupˣ, W.valuation (ψ' u : Ω) = 1 → u = 1 := fun u hu =>
    h1 u (by rw [← hψ' u, map_pow, hu, one_pow])
  have hTB : ∀ t ∈ Set.range (fun u => (ψ' u : Ω)), t ^ p ^ n ∈ unionBase k W ψ := by
    rintro _ ⟨u, rfl⟩
    change (ψ' u : Ω) ^ p ^ n ∈ _
    rw [hψ' u]
    exact mem_unionBase ψ u
  have hvalE : ∀ b ∈ unionBase k W ψ, b ≠ 0 →
      ∃ d ∈ unionBase k W ψ', W.valuation b = W.valuation d ^ p ^ n := by
    intro b hb hb0
    obtain ⟨u, hu⟩ := T2DefectStep.exists_valuation_root_eq g hS h1 hb hb0
    exact ⟨ψ' u, mem_unionBase ψ' u, by rw [← hu, ← hψ' u, map_pow]⟩
  have hres : ∀ e : Ω, W.valuation e = 1 → ∃ d ∈ unionBase k W ψ', W.valuation (e - d) < 1 := by
    intro e he
    obtain ⟨c, hc⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS he.le
    exact ⟨_, IntermediateField.algebraMap_mem _ c, hc⟩
  exact exists_isFrobeniusDescent_of_roots hC hD (u := fun i => monomial ψ (g i))
    (y := fun i => monomial ψ' (g i)) (fun i => mem_unionBase ψ _) (fun i => mem_unionBase ψ' _)
    (fun i => hψ' _) hTB (unionBase_le_of_pow hψ') (unionBase_le_sup (pow_pos hp.pos n) hψ')
    (gradedPBasis_unionBase hS hd h1 _ fun _ _ => Iff.rfl)
    (gradedPBasis_unionBase hS hd h1' _ fun _ _ => Iff.rfl)
    (T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one hp hS hd h1') hvalE hres
    (valuation_mul_prod_ne hS hd h1 hψ') hc hs₀ hg₀ hdeg hϖ0 hglb

end Roots

/-! ### The named hypothesis -/

section Main

/-- **The Frobenius reduction in the rational case holds for Target T2** (Volume 9, Corollary 4.3.11 of the handbook over the union base, and the descent of Case 1 of Theorem 5.3.8). The hypothesis `Singularity.T2CaseOneRational.UnionFrobeniusDescentRational p r` holds.

The proof. Let `B` be the union base of `ψ`. H3 gives `s₀ ∈ L` and `g₀ ∈ B[X]` with `g₀(θ₀) = ℘(θ) - ℘(s₀)` (`Singularity.T2DominanceAtValue.exists_polynomialRepresentative`). Let `n` be the degree of `g₀`, and let `ψ'(u)` be the `p ^ n`-th root of `ψ(u)` in `Ω`. The base `B` is algebraically maximal, so `θ₀` is the limit of a pseudo Cauchy sequence in `B` of transcendental type (`Singularity.T2Dominance.exists_isTranscendentalPseudoLimit`). Then `exists_isFrobeniusDescent_of_root` gives the conclusion. The hypothesis that the distance is not a value of `B` is not used. -/
theorem unionFrobeniusDescentRational_holds (p r : ℕ) :
    T2CaseOneRational.UnionFrobeniusDescentRational.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD
    _ ϖ hϖ0 hglb
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1 := fun _ hu =>
    T2DefectStep.eq_one_of_valuation_root_eq_one hS hφ hψ hu
  have hM := T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one hp hS hd h1
  have := mulArchimedean_of_isT2Setting hS
  have : MulArchimedean W.ValueGroup := T1DominanceInputs.mulArchimedean_of_units
  obtain ⟨cs, hcs⟩ := exists_isTranscendentalPseudoLimit hC hM
  obtain ⟨s₀, hs₀, g₀, hg₀⟩ := exists_polynomialRepresentative hS hC hD
  -- The roots `ψ'(u) = ψ(u) ^ (1 / p ^ n)`.
  let ψ' : V.ValueGroupˣ →* Ωˣ :=
    (Units.map (iterateFrobeniusEquiv Ω p g₀.natDegree).symm.toMonoidHom).comp ψ
  have hψ' : ∀ u, (ψ' u : Ω) ^ p ^ g₀.natDegree = ψ u := fun u => by
    have h := (iterateFrobeniusEquiv Ω p g₀.natDegree).apply_symm_apply (ψ u : Ω)
    rw [iterateFrobeniusEquiv_def] at h
    exact h
  have hdeg : g₀.natDegree < p ^ (g₀.natDegree + 1) :=
    (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt)
  exact exists_isFrobeniusDescent_of_root hS hd h1 hψ' hC hD hcs hs₀ hg₀ hdeg hϖ0 hglb

/-- **The rational case of Case 1 from the tie theorem** (Target T2). `UnionTieRational p r` implies `Singularity.T2CaseOneRational.UnionCaseOneRational p r`. The Frobenius reduction is `unionFrobeniusDescentRational_holds`. The tie theorem `UnionTieRational p r` (Theorem 5.3.7 of the handbook in its top form) is not proved here. -/
theorem unionCaseOneRational_of_tie {p r : ℕ} (hT : T2CaseOneRational.UnionTieRational.{u} p r) :
    T2CaseOneRational.UnionCaseOneRational.{u} p r :=
  T2CaseOneRational.unionCaseOneRational_of_frobeniusDescent
    (unionFrobeniusDescentRational_holds p r) hT

end Main

/-! ### The distance of a component over the radical base for Target T1 -/

section ComponentDistance

open T1CaseOneOddDominant

set_option maxHeartbeats 1600000 in
/-- **The distance of a component over `K_E`** (Volume 9, Lemmas A3.15 and A3.16, with Corollary 4.3.11 (1) and (5), in the setting of Target T1). Let `θ₀` be a coordinate of `L` over `B = k(z)^h`, let `L(θ)/L` be a defect step, and let `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)` for some `s ∈ L`. Let `y_i ^ (p ^ n) = z_i` with `n ≥ 1`, and let `K_E = B(y)`. Let `g = F + ℘(∑_a y ^ a R_a)` with `R_a ∈ B[X]` and `F ∈ K_E[X]`. Let `1 < ρ`, and let some `w(F(θ₀) - c)` with `c ∈ K_E` be less than `ρ ^ p`. Then for each `a ≠ 0`, some `w(y ^ a R_a(θ₀) - e)` with `e ∈ K_E` is less than `ρ`.

The proof. In `M = L(θ, y)` with the radical grading, let `θ' = θ - s - R_0(θ₀)` of degree `0` and `z_a = y ^ a R_a(θ₀)` of degree `a`. Then `℘(θ' - ∑_{a ≠ 0} z_a) = F(θ₀)`. The field `K_E` has a graded `p`-basis, `M` is immediate over `K_E`, and Lemmas A3.15 and A3.16 (`Singularity.exists_valuation_component_sub_lt_of_artinSchreier`) give the bound. -/
theorem exists_radicalComponent_sub_lt {k Ω : Type*} [Field k] [IsAlgClosed k] {p : ℕ}
    [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}
    [MulArchimedean W.ValueGroup] {r : ℕ} {z : Fin r → Ω} {L B : IntermediateField k Ω}
    {θ₀ θ : Ω} (hBdef : henselization W.valuation (adjoin k (Set.range z)) = B)
    (hz : HasFreeValues W z) (hC : IsCoordinate k W z L θ₀) (hD : IsDefectStep p k W L θ)
    (h1 : ∀ b ∈ B, b ≠ 0 → ∃ m : Fin r → ℤ, W.valuation b = W.valuation (laurentMonomial z m))
    {s : Ω} (hs : s ∈ L) {g : B[X]} (hg : aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s)) {n : ℕ}
    (hn1 : 1 ≤ n) {y : Fin r → Ω} (hy : ∀ i, y i ^ p ^ n = z i)
    (R : (Fin r → Fin (p ^ n)) → B[X]) (F : Polynomial Ω)
    (hF : ∀ j, F.coeff j ∈ B ⊔ adjoin k (Set.range y))
    (hgF : g.map (algebraMap B Ω) =
      F + ((∑ a, radicalComponent y R a) ^ p - ∑ a, radicalComponent y R a))
    {a : Fin r → Fin (p ^ n)} (ha : ∃ l, (a l : ℕ) ≠ 0) {ρ : W.ValueGroup} (hρ : 1 < ρ)
    (hc : ∃ c ∈ B ⊔ adjoin k (Set.range y), W.valuation (F.eval θ₀ - c) < ρ ^ p) :
    ∃ e ∈ B ⊔ adjoin k (Set.range y), W.valuation ((radicalComponent y R a).eval θ₀ - e) < ρ := by
  classical
  -- The characteristic.
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hz0 : ∀ i, z i ≠ 0 := fun i => hC.algebraicIndependent.ne_zero (some i)
  -- The base, the coordinate and the defect step.
  have hBL : B ≤ L := hBdef ▸ T1DefectStep.base_le_of_isCoordinate hC
  have hzB : ∀ i, z i ∈ B := fun i => hBdef ▸ T1DefectStep.mem_base i
  have hvalθ := T1DefectStep.value_of_isDefectStep hC hD
  have hresθ := T1DefectStep.residue_of_isDefectStep hC hD
  rw [hBdef] at hvalθ hresθ
  have hθ₀L : θ₀ ∈ L := hC.mem
  -- The fields.
  obtain ⟨Lθ, hLθ⟩ : ∃ Lθ : IntermediateField k Ω, L ⊔ adjoin k {θ} = Lθ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField k Ω, Lθ ⊔ adjoin k (Set.range y) = M := ⟨_, rfl⟩
  obtain ⟨KE, hKE⟩ : ∃ KE : IntermediateField k Ω, B ⊔ adjoin k (Set.range y) = KE := ⟨_, rfl⟩
  have hLLθ : L ≤ Lθ := hLθ ▸ le_sup_left
  have hθLθ : θ ∈ Lθ := hLθ ▸ (le_sup_right : adjoin k {θ} ≤ _) (subset_adjoin k _ rfl)
  have hLθM : Lθ ≤ M := hM ▸ le_sup_left
  have hBKE : B ≤ KE := hKE ▸ le_sup_left
  have hyKE : ∀ i, y i ∈ KE := fun i =>
    hKE ▸ (le_sup_right : adjoin k (Set.range y) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  have hKEM : KE ≤ M := hKE ▸ hM ▸ sup_le_sup_right (hBL.trans hLLθ) _
  have hBLθ : B ≤ Lθ := hBL.trans hLLθ
  -- The algebras.
  let : Algebra B M := (inclusion (hBLθ.trans hLθM)).toRingHom.toAlgebra
  let : Algebra B KE := (inclusion hBKE).toRingHom.toAlgebra
  let : Algebra KE M := (inclusion hKEM).toRingHom.toAlgebra
  have : IsScalarTower B KE M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower KE M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B KE Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharP KE p := charP_of_injective_algebraMap (algebraMap k KE).injective p
  have : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  -- The valuations.
  let wM := W.valuation.comap (algebraMap M Ω)
  let vE := wM.comap (algebraMap KE M)
  -- The elements.
  let zB : Fin r → B := fun i => ⟨z i, hzB i⟩
  let yE : Fin r → KE := fun i => ⟨y i, hyKE i⟩
  have hyE : ∀ i, yE i ^ p ^ n = algebraMap B KE (zB i) := fun i => Subtype.ext (hy i)
  -- The graded `p`-basis of `B`.
  have hB : GradedPBasis (W.valuation.comap (algebraMap B Ω)) p
      fun a : Fin r → Fin p => ∏ i, zB i ^ (a i : ℕ) :=
    gradedPBasis_henselization hBdef hz hz0
      (hC.algebraicIndependent.comp some (Option.some_injective _)) h1 (fun _ => rfl) _
      fun _ _ => Iff.rfl
  have hx : ∀ a : Fin r → Fin p, ∃ d : Fin r → ℕ, ∏ i, zB i ^ (a i : ℕ) = ∏ j, zB j ^ d j :=
    fun a => ⟨fun j => a j, rfl⟩
  have hKbox : ∀ b : B, IsBoxSum (p ^ n) zB b := isBoxSum_of_gradedPBasis hB hx n
  have hroot : ∀ b : B, ∃ d : KE, d ^ p ^ n = algebraMap B KE b :=
    exists_pow_eq_algebraMap_of_isBoxSum hyE hKbox
  have hEK : ∀ e : KE, ∃ b : B, e ^ p ^ n = algebraMap B KE b := by
    intro e
    have he : (e : Ω) ∈ B ⊔ adjoin k (Set.range y) := hKE ▸ e.2
    have h := pow_mem_of_mem_sup (p := p) (n := n) (S := B) (T := Set.range y)
      (by rintro _ ⟨i, rfl⟩; rw [hy i]; exact hzB i) he
    exact ⟨⟨_, h⟩, Subtype.ext rfl⟩
  -- The values of `L(θ)`, `K_E` and `M`.
  have hLθval : ∀ c ∈ Lθ, c ≠ 0 → ∃ m, W.valuation c = W.valuation (laurentMonomial z m) := by
    intro c hc hc0
    obtain ⟨b, hb, hcb⟩ := hvalθ c (hLθ ▸ hc) hc0
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hcb
      exact hc0 hcb
    obtain ⟨m, hm⟩ := h1 b hb hb0
    exact ⟨m, hcb.trans hm⟩
  have hMpow : ∀ e ∈ M, e ^ p ^ n ∈ Lθ := fun e he =>
    pow_mem_of_mem_sup (by rintro _ ⟨i, rfl⟩; rw [hy i]; exact hBLθ (hzB i)) (hM ▸ he)
  have hKEpow : ∀ e ∈ KE, e ^ p ^ n ∈ B := fun e he =>
    pow_mem_of_mem_sup (by rintro _ ⟨i, rfl⟩; rw [hy i]; exact hzB i) (hKE ▸ he)
  have hvalM : ∀ e ∈ M, e ≠ 0 → ∃ m, W.valuation e = W.valuation (laurentMonomial y m) :=
    fun e he he0 => exists_valuation_eq_of_pow_mem hp.ne_zero hy hLθval (hMpow e he) he0
  have hvalKE : ∀ e ∈ KE, e ≠ 0 → ∃ m, W.valuation e = W.valuation (laurentMonomial y m) :=
    fun e he he0 => exists_valuation_eq_of_pow_mem hp.ne_zero hy h1 (hKEpow e he) he0
  have hlmKE : ∀ m, laurentMonomial y m ∈ KE := fun m =>
    prod_mem fun i _ => zpow_mem (hyKE i) _
  -- The graded `p`-basis of `K_E` (Corollary 4.3.11 (1)).
  have hyE0 : ∀ i, yE i ≠ 0 := fun i h0 => hz0 i (by
    rw [← hy i, show y i = 0 from congrArg Subtype.val h0, zero_pow (NeZero.ne _)])
  have hBE : GradedPBasis vE p fun a : Fin r → Fin p => ∏ i, yE i ^ (a i : ℕ) :=
    gradedPBasis_radical hn1 hyE hEK hKbox (hasFreeValues_of_pow_eq_self hz hy) hyE0
      (fun s hs => hvalKE s s.2 fun h0 => hs (Subtype.ext h0)) vE fun _ _ => Iff.rfl
  -- The immediate extension `M / K_E` (Corollary 4.3.11 (1)).
  have hLE : ImmediateOver vE wM := by
    refine immediateOver_of_values wM (fun _ _ => Iff.rfl) (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨m, hm⟩ := hvalM u u.2 fun h0 => hu (Subtype.ext h0)
      exact ⟨⟨_, hlmKE m⟩, hm⟩
    · obtain ⟨d, hd, h⟩ := exists_valuation_sub_lt_one_of_pow_mem (S := Lθ) (B := B) (E := KE)
        (fun c hc hc1 => hresθ c (hLθ ▸ hc) hc1)
        (fun b hb => by
          obtain ⟨d, hd⟩ := hroot ⟨b, hb⟩
          exact ⟨d, d.2, congrArg Subtype.val hd⟩)
        (hMpow u u.2) hu
      exact ⟨⟨d, hd⟩, h⟩
  -- The value grading (Corollary 4.3.11 (1)).
  have hV : IsValueGrading wM (radicalGrading (q := p ^ n) Lθ M y) :=
    isValueGrading_comap (algebraMap M Ω)
      (isValueGrading_radicalGrading (q := p ^ n) (F := M) hz hz0 hy hLθval)
  have hK0 : ∀ c : B, algebraMap KE M (algebraMap B KE c) ∈
      radicalGrading (q := p ^ n) Lθ M y 0 := fun c => ⟨c, hBLθ c.2, by simp; rfl⟩
  have hyV : ∀ a : Fin r → Fin (p ^ n), algebraMap KE M (∏ i, yE i ^ (a i : ℕ)) ∈
      radicalGrading (q := p ^ n) Lθ M y (id a) := fun a => ⟨1, one_mem _, by simp [yE]; rfl⟩
  have hE := exists_gradedSum hV hK0 hyV (exists_sum_algebraMap_mul_prod hyE hEK hKbox)
  -- The components in `M`.
  have hRL : ∀ b, aeval θ₀ (R b) ∈ L := fun b => aeval_mem (fun e => hBL e.2) hθ₀L (R b)
  have hcompM : ∀ b, (radicalComponent y R b).eval θ₀ ∈ M := fun b => by
    rw [radicalComponent, eval_mul, eval_C, eval_map_algebraMap]
    exact mul_mem (prod_mem fun i _ => pow_mem (hKEM (hyKE i)) _) (hLθM (hLLθ (hRL b)))
  let zc : (Fin r → Fin (p ^ n)) → M := fun b => ⟨_, hcompM b⟩
  have hzc : ∀ b, (radicalComponent y R b).eval θ₀ = (∏ i, y i ^ (b i : ℕ)) * aeval θ₀ (R b) :=
    fun b => by rw [radicalComponent, eval_mul, eval_C, eval_map_algebraMap]
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin r → Fin (p ^ n)), S = univ.erase 0 := ⟨_, rfl⟩
  have hS0 : (0 : Fin r → Fin (p ^ n)) ∉ S := by
    rw [hS]
    exact notMem_erase 0 _
  have hzV : ∀ b ∈ S, zc b ∈ radicalGrading (q := p ^ n) Lθ M y b := fun b _ =>
    ⟨_, hLLθ (hRL b), by change (radicalComponent y R b).eval θ₀ = _; rw [hzc, mul_comm]⟩
  -- The root `θ' = θ - s - R_0(θ₀)` of degree `0`.
  have hθ'M : θ - s - aeval θ₀ (R 0) ∈ M :=
    hLθM (sub_mem (sub_mem hθLθ (hLLθ hs)) (hLLθ (hRL 0)))
  have hθ'0 : (⟨_, hθ'M⟩ : M) ∈ radicalGrading (q := p ^ n) Lθ M y 0 :=
    ⟨_, sub_mem (sub_mem hθLθ (hLLθ hs)) (hLLθ (hRL 0)), by simp⟩
  -- The value `F(θ₀)` in `M`.
  have hFM : F.eval θ₀ ∈ M := by
    rw [eval_eq_sum_range]
    exact sum_mem fun j _ => mul_mem (hKEM (hKE ▸ hF j)) (pow_mem (hLθM (hLLθ hθ₀L)) _)
  have hgM : ((⟨_, hθ'M⟩ : M) - ∑ b ∈ S, zc b) ^ p - ((⟨_, hθ'M⟩ : M) - ∑ b ∈ S, zc b) =
      ⟨_, hFM⟩ := by
    apply Subtype.ext
    simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum]
    have h := congrArg (eval θ₀) hgF
    rw [eval_map_algebraMap, hg, eval_add, eval_sub, eval_pow, eval_finsetSum] at h
    have hsum : ∑ b, (radicalComponent y R b).eval θ₀ =
        aeval θ₀ (R 0) + ∑ b ∈ S, (radicalComponent y R b).eval θ₀ := by
      rw [hS, ← add_sum_erase _ _ (mem_univ 0), hzc]
      simp only [Pi.zero_apply, Fin.val_zero, pow_zero, prod_const_one, one_mul]
    rw [hsum] at h
    change (θ - s - aeval θ₀ (R 0) - ∑ b ∈ S, (radicalComponent y R b).eval θ₀) ^ p -
      (θ - s - aeval θ₀ (R 0) - ∑ b ∈ S, (radicalComponent y R b).eval θ₀) = F.eval θ₀
    rw [add_pow_char] at h
    rw [sub_pow_char, sub_pow_char, sub_pow_char]
    linear_combination h
  -- Lemmas A3.15 and A3.16.
  have ha0 : a ∈ S := by
    rw [hS]
    refine mem_erase.2 ⟨fun h0 => ?_, mem_univ _⟩
    obtain ⟨l, hl⟩ := ha
    exact hl (by rw [h0]; rfl)
  obtain ⟨c, hc, hcρ⟩ := hc
  obtain ⟨e, he⟩ := exists_valuation_component_sub_lt_of_artinSchreier (w := wM) hBE hLE hV hE
    hθ'0 hS0 hzV hgM hρ ⟨⟨c, hKE ▸ hc⟩, hcρ⟩ ha0
  exact ⟨e, hKE ▸ e.2, he⟩

/-- **The distance of a component holds** (Volume 9, Lemmas A3.15 and A3.16 with Corollary 4.3.11 (1) and (5), for Target T1). The named hypothesis `Singularity.T1CaseOneOddDominant.RadicalComponentDistance p r` holds. The values of `B` are `Singularity.T1DominanceInputs.baseValues_holds`, and the value group is archimedean (`Singularity.T1DominanceInputs.archimedeanValues_holds`). For `n = 0` each exponent `a` is `0`, and the statement is empty. The hypothesis that the distance is not in the value group is not used. -/
theorem radicalComponentDistance_holds (p r : ℕ) : RadicalComponentDistance.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD _ s hs g hg n y hy R F hF
    hgF a ha ρ hρ hc
  have := T1DominanceInputs.archimedeanValues_holds p r k K Ω V W hS z L θ₀ θ hz hC hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨l, hl⟩ := ha
    exact absurd (Nat.lt_one_iff.1 (by simpa using (a l).isLt)) hl
  exact exists_radicalComponent_sub_lt rfl hz hC hD
    (T1DominanceInputs.baseValues_holds p r k K Ω V W hS z L θ₀ θ hz hC hD) hs hg hn hy R F hF
    hgF ha hρ hc

/-- **The irrational case of Case 1 for Target T1** (Volume 9, Theorem 4.4.4 of the handbook, the proof, Case 1, for `λ ∉ ℚΓ`). The named hypothesis `Singularity.T1CaseOne.CaseOneIrrational p r` holds. The proof is `Singularity.T1CutTranscendental.caseOneIrrational_of_radicalComponentDistance` with `radicalComponentDistance_holds`. -/
theorem caseOneIrrational_holds (p r : ℕ) : T1CaseOne.CaseOneIrrational.{u} p r :=
  T1CutTranscendental.caseOneIrrational_of_radicalComponentDistance
    (radicalComponentDistance_holds p r)

/-- **Target T1 from the rational case.** For a prime `p`, the named hypothesis `Singularity.T1CaseOne.CaseOneRational p r` alone gives the statement of Target T1 for the rational rank `r` (`Singularity.LocalUniformizationDefectOneFinitelyGenerated`). This is not a proof of Target T1, because `CaseOneRational p r` is not proved. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_caseOneRational (p r : ℕ)
    [Fact p.Prime] (hR : T1CaseOne.CaseOneRational.{u} p r) :
    LocalUniformizationDefectOneFinitelyGenerated.{u} p r :=
  T1CutTranscendental.localUniformizationDefectOneFinitelyGenerated_of_radicalComponentDistance p r
    (radicalComponentDistance_holds p r) hR

end ComponentDistance

end Singularity.T2RadicalBase
