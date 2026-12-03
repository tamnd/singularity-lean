/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1CaseOneOddDominant
import Singularity.Valuation.T1CutTranscendental
import Singularity.Valuation.T2CaseOneRational
import Singularity.Valuation.T2DominanceAtValue
import Singularity.Valuation.T2RadicalBase
import Singularity.Valuation.T2TameRootChange

/-!
# The irrational case of Case 1 for Target T2

This file is part of the Lean work on Target T2 (issue #580) of the milestone S10. It proves the hypothesis `Singularity.T2CaseOneRational.UnionCaseOneIrrational` (Volume 9, Theorem 5.3.8 of the handbook, the proof, Case 1 with Theorem 5.3.7, when the distance `λ` is not in `QG'`). The proof uses three statements over the union base: the values near `θ₀` (Corollary 4.2.24 in cut form), the distance of a component (Lemmas A3.15 and A3.16) and the Taylor weights near `θ₀` (Lemma 4.2.26, the lower half). These are the statements of `Singularity/Valuation/T1CaseOneOddDominant.lean` for Target T1, with the union base in the place of `k(z)^h`. This file proves all three. With the rational case of `Singularity/Valuation/T2RadicalBase.lean` and `Singularity/Valuation/T2TameRootChange.lean`, it gives `Singularity.T2DefectStep.CaseOneDichotomy p r` and `Singularity.T2Assembly.DefectStep p r`.

## The setting

Let `B` be the union base of `ψ`, with `ψ(u) ^ n₀ = φ(u)`, in an algebraically closed field `Ω` of characteristic `p`. Let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. In the irrational case, the values `w(θ₀ - b)` with `b ∈ B` have no greatest lower bound in the value group of `Ω`. Then the image of `B` in `Ω` is a cut of distance type, and the cut is tie free. Let `y_i ^ (p ^ n) = ψ(g_i)`, and let `K_E = B(y)` be the radical base.

## The proof

1. The core `exists_isCutLinearlyDominant_of_roots` is steps 1 to 6 of the proof of `Singularity.T1CaseOneOddDominant.exists_isCutLinearlyDominant_of_goodCentre`, for a general base `B` with a graded `p`-basis `u ^ a`, roots `y_i ^ (p ^ n) = u_i`, and a radical base `K_E = B(y)` that is algebraically maximal. The values of `L(θ, y)` come from the values of `L(θ)` and the `p ^ n`-th roots of the values of `B` in `K_E`. The residues come from a hypothesis on `Ω`.
2. In the setting of Target T2, let `n` be the degree of the representative `g₀` and let `ψ'(u)` be the `p ^ n`-th root of `ψ(u)`. Then `K_E` with `y_i = ψ'(g_i)` is the union base of `ψ'` (`unionBase_eq_sup`). So `K_E` is algebraically maximal (`Singularity.T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one`), and each value of `B` is a `p ^ n`-th power of a value of `K_E`.
3. The good centre comes from `UnionCutValueConstant` (`Singularity.T1CaseOneOddDominant.exists_isCutGoodCentre_of_cut`). The core gives `f ∈ B[X]` and `c ∈ L` with `f(θ₀) = ℘(θ - c)` and `M(f) = {1}` in the cut form. This gives the conclusion of `UnionCaseOneIrrational` (`aeval_hasseDeriv_mul_pow_lt_of_isCutLinearlyDominant`).
4. The union base is algebraically maximal, so the Kaplansky results of `Singularity/Valuation/T1CutTranscendental.lean` give `UnionCutValueConstant` and `UnionCutTaylorBound`. The radical grading of `K_E` is a value grading (`Singularity.T2DominanceAtValue.valuation_mul_prod_ne`), so the Artin-Schreier step of `Singularity/Valuation/T2RadicalBase.lean` gives `UnionRadicalComponentDistance` (`exists_radicalComponent_sub_lt_of_roots`).

## Main definitions

* `UnionCutValueConstant p r`: Corollary 4.2.24 in cut form, for the union base.
* `UnionRadicalComponentDistance p r`: Lemmas A3.15 and A3.16 with Corollary 4.3.11 (1), for the radical base `K_E` of the union base.
* `UnionCutTaylorBound p r`: Lemma 4.2.26, the lower half, in cut form, for the radical base `K_E` of the union base.

## Main results

* `aeval_hasseDeriv_mul_pow_lt_of_isCutLinearlyDominant`: `M(f) = {1}` in the cut form gives `f_1(t) ≠ 0` and `β_j w(t - a) ^ (j - 1) < β_1` at some point `a`, for each `j ≥ 2`.
* `exists_isCutLinearlyDominant_of_roots`: steps 1 to 6 for one representative over a general base.
* `unionBase_eq_sup`: the union base of the roots `ψ'` is `B(ψ'(g))`.
* `exists_radicalComponent_sub_lt_of_roots`: the distance of a component over a general base with a value grading of the radical base.
* `unionCaseOneIrrational_of_cutValueConstant`: `UnionCutValueConstant p r`, `UnionRadicalComponentDistance p r` and `UnionCutTaylorBound p r` imply `Singularity.T2CaseOneRational.UnionCaseOneIrrational p r`.
* `unionCutValueConstant_holds`, `unionCutTaylorBound_holds`, `unionRadicalComponentDistance_holds`: the three statements hold.
* `unionCaseOneIrrational_holds`: `Singularity.T2CaseOneRational.UnionCaseOneIrrational p r` holds.
* `caseOneDichotomy_holds`: `Singularity.T2DefectStep.CaseOneDichotomy p r` holds.
* `defectStep_holds`: `Singularity.T2Assembly.DefectStep p r` holds.

## What is not proved

* The other named hypotheses of `Singularity/Valuation/T2Assembly.lean` are not proved here.
* Target T2 of the milestone S10 is not proved. This file does not prove it.

## References

* The handbook, Volume 9, Theorem 5.3.8, the proof, Case 1, Theorem 5.3.7, Theorem 4.4.4, the proof, Case 1, Section 4.3 (Definition 4.3.10, Corollary 4.3.11), Corollary 4.2.24, Lemmas 4.2.26, 4.2.29 and 4.2.30, and Lemmas A3.6, A3.15 and A3.16.
-/

open Polynomial hiding monomial
open IntermediateField Finset

namespace Singularity.T2CaseOneIrrational

open T1DescentAssembly T1DefectStep T1DominanceAtValue T1CaseOneOddDominant T2Assembly
  T2UnionMaximal T2Dominance

universe u

/-! ### The dominant index `1` -/

section Dominant

/-- **The conclusion of the irrational case from `M(f) = {1}`.** Let `f ∈ K[X]`, and let `M(f) = {1}` in the cut form for the points of the image of `K`. Then `f_1(t) ≠ 0`, and for each `2 ≤ j ≤ deg f` some `a ∈ K` has `β_j w(t - a) ^ (j - 1) < β_1`, with `β_j = w(f_j(t))`. This is the argument of `Singularity.T1CaseOneIrrational.caseOneIrrational_of_oddDominantRepresentative` for `J = 1`. -/
theorem aeval_hasseDeriv_mul_pow_lt_of_isCutLinearlyDominant {L Γ₀ K : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ₀] [Field K] [Algebra K L] {w : Valuation L Γ₀} {t : L}
    {f : K[X]}
    (h : IsCutLinearlyDominant w t (Set.range (algebraMap K L)) (f.map (algebraMap K L))) :
    aeval t (hasseDeriv 1 f) ≠ 0 ∧ ∀ j ∈ Icc 2 f.natDegree, ∃ a : K,
      w (aeval t (hasseDeriv j f)) * w (t - algebraMap K L a) ^ (j - 1) <
        w (aeval t (hasseDeriv 1 f)) := by
  obtain ⟨J, -, hJ0, hdom, rfl⟩ := h.exists_oddDominant
  refine ⟨hJ0, fun j hj => ?_⟩
  obtain ⟨hj2, hjN⟩ := mem_Icc.1 hj
  obtain ⟨a, ha⟩ := hdom j (mem_erase.2 ⟨by omega, mem_Icc.2 ⟨by omega, hjN⟩⟩)
  refine ⟨a, ?_⟩
  have hlt := ha a le_rfl a
  by_contra hge
  push Not at hge
  refine not_le.2 hlt ?_
  calc w (aeval t (hasseDeriv 1 f)) * w (t - algebraMap K L a) ^ 1
      ≤ w (aeval t (hasseDeriv j f)) * w (t - algebraMap K L a) ^ (j - 1) *
          w (t - algebraMap K L a) := by
        rw [pow_one]
        exact mul_le_mul' hge le_rfl
    _ = w (aeval t (hasseDeriv j f)) * w (t - algebraMap K L a) ^ j := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]

end Dominant

/-! ### The core over a general base -/

section Core

set_option maxHeartbeats 1600000 in
/-- **Steps 1 to 6 over a general base.** Let `θ₀` be a coordinate of `L` over a base `B`, let `L(θ)/L` be a defect step, and let `g₀(θ₀) = ℘(θ) - ℘(s₀)` with `s₀ ∈ L`, `g₀ ∈ B[X]` and `deg g₀ < p ^ (n + 1)`. Let `y_i ^ (p ^ n) = u_i ∈ B`, let the monomials `u ^ a` with `a ∈ {0, ..., p - 1} ^ r` be a graded `p`-basis of `B`, and let `K_E = B(y)` be algebraically maximal. Let each value of `B` be the `p ^ n`-th power of a value of `K_E`, and let each element of `Ω` of value `1` be near an element of `K_E`. Let the cut of `B` be of distance type and tie free, and let `g₀` have a good centre in `B`. Let the distance of the components (`hcomp`, Lemmas A3.15 and A3.16) and the Taylor weights (`hadm`, Lemma 4.2.26) hold over `K_E`. Then there are `c ∈ L` and `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)` and `M(f) = {1}` in the cut form.

The proof is the proof of `Singularity.T1CaseOneOddDominant.exists_isCutLinearlyDominant_of_goodCentre`. The values of `L(θ, y)` come from `Singularity.T2DefectStep.value_of_isDefectStep` and `hvalE`, as in `Singularity.T2DominanceAtValue.exists_isLinearlyDominant_of_roots`. -/
theorem exists_isCutLinearlyDominant_of_roots {k Ω : Type*} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}
    {L B : IntermediateField k Ω} {θ₀ θ : Ω} (hC : IsCoordinateOver W B L θ₀)
    (hD : IsDefectStep p k W L θ) {r n : ℕ} {u y : Fin r → Ω} (hu : ∀ i, u i ∈ B)
    (hy : ∀ i, y i ^ p ^ n = u i)
    (hX : GradedPBasis (W.valuation.comap (algebraMap B Ω)) p
      fun a : Fin r → Fin p => ∏ i, (⟨u i, hu i⟩ : B) ^ (a i : ℕ))
    (hmax : IsAlgebraicallyMaximalIn (B ⊔ adjoin k (Set.range y) : IntermediateField k Ω)
      W.valuation)
    (hvalE : ∀ b ∈ B, b ≠ 0 →
      ∃ d ∈ B ⊔ adjoin k (Set.range y), W.valuation b = W.valuation d ^ p ^ n)
    (hres : ∀ e : Ω, W.valuation e = 1 →
      ∃ d ∈ B ⊔ adjoin k (Set.range y), W.valuation (e - d) < 1)
    {s₀ : Ω} (hs₀ : s₀ ∈ L) {g₀ : B[X]} (hg₀ : aeval θ₀ g₀ = (θ ^ p - θ) - (s₀ ^ p - s₀))
    (hdeg₀ : g₀.natDegree < p ^ (n + 1))
    (hcut : IsDistanceCut W.valuation θ₀ (Set.range (algebraMap B Ω)))
    (htf : IsTieFreeCut W.valuation θ₀ (Set.range (algebraMap B Ω)))
    (hgood : ∃ a : B, (∃ c : B, W.valuation (θ₀ - algebraMap B Ω c) <
        W.valuation (θ₀ - algebraMap B Ω a)) ∧
      IsCutGoodCentre p W.valuation θ₀ (g₀.map (algebraMap B Ω)) (algebraMap B Ω a))
    (hcomp : ∀ (R : (Fin r → Fin (p ^ n)) → B[X]) (F : Polynomial Ω),
        (∀ j, F.coeff j ∈ B ⊔ adjoin k (Set.range y)) →
        g₀.map (algebraMap B Ω) =
          F + ((∑ a, radicalComponent y R a) ^ p - ∑ a, radicalComponent y R a) →
        ∀ a : Fin r → Fin (p ^ n), (∃ l, (a l : ℕ) ≠ 0) → ∀ ρ : W.ValueGroup, 1 < ρ →
          (∃ c ∈ B ⊔ adjoin k (Set.range y), W.valuation (F.eval θ₀ - c) < ρ ^ p) →
          ∃ e ∈ B ⊔ adjoin k (Set.range y),
            W.valuation ((radicalComponent y R a).eval θ₀ - e) < ρ)
    (hadm : ∀ G : Polynomial Ω,
      (∀ j, G.coeff j ∈ B ⊔ adjoin k (Set.range y)) → ∀ e ∈ B ⊔ adjoin k (Set.range y),
        ∃ a₃ ∈ Set.range (algebraMap B Ω), ∀ i ∈ Icc 1 G.natDegree,
          W.valuation ((hasseDeriv i G).eval θ₀) * W.valuation (θ₀ - a₃) ^ i <
            W.valuation (G.eval θ₀ - e)) :
    ∃ c ∈ L, ∃ g : B[X], aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧
      IsCutLinearlyDominant W.valuation θ₀ (Set.range (algebraMap B Ω))
        (g.map (algebraMap B Ω)) := by
  classical
  -- The characteristic.
  have hp : p.Prime := Fact.out
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime hp
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  -- The base, the coordinate and the defect step.
  have hBL : B ≤ L := T2Perturbation.IsCoordinateOver.base_le hC
  have hvalθ := T2DefectStep.value_of_isDefectStep hC hD
  have hθ₀L : θ₀ ∈ L := hC.mem
  have hzL : θ ^ p - θ ∈ L := hD.artinSchreier
  have hTB : ∀ t ∈ Set.range y, t ^ p ^ n ∈ B := by
    rintro _ ⟨i, rfl⟩
    rw [hy i]
    exact hu i
  -- The fields.
  obtain ⟨Lθ, hLθ⟩ : ∃ Lθ : IntermediateField k Ω, L ⊔ adjoin k {θ} = Lθ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField k Ω, Lθ ⊔ adjoin k (Set.range y) = F := ⟨_, rfl⟩
  obtain ⟨KE, hKE⟩ : ∃ KE : IntermediateField k Ω, B ⊔ adjoin k (Set.range y) = KE := ⟨_, rfl⟩
  rw [hKE] at hmax hvalE hres
  have hLLθ : L ≤ Lθ := hLθ ▸ le_sup_left
  have hθLθ : θ ∈ Lθ := hLθ ▸ (le_sup_right : adjoin k {θ} ≤ _) (subset_adjoin k _ rfl)
  have hLθF : Lθ ≤ F := hF ▸ le_sup_left
  have hBKE : B ≤ KE := hKE ▸ le_sup_left
  have hyKE : ∀ i, y i ∈ KE := fun i =>
    hKE ▸ (le_sup_right : adjoin k (Set.range y) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  have hKEP : KE ≤ L ⊔ adjoin k (Set.range y) := hKE ▸ sup_le_sup_right hBL _
  have hBLθ : B ≤ Lθ := hBL.trans hLLθ
  -- The algebras.
  let : Algebra B KE := (inclusion hBKE).toRingHom.toAlgebra
  have : IsScalarTower B KE Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharP KE p := charP_of_injective_algebraMap (algebraMap k KE).injective p
  -- The elements.
  let zB : Fin r → B := fun i => ⟨u i, hu i⟩
  let yE : Fin r → KE := fun i => ⟨y i, hyKE i⟩
  have hyE : ∀ i, yE i ^ p ^ n = algebraMap B KE (zB i) := fun i => Subtype.ext (hy i)
  -- The graded `p`-basis of `B` and the roots in `K_E`.
  have hx : ∀ a : Fin r → Fin p, ∃ d : Fin r → ℕ, ∏ i, zB i ^ (a i : ℕ) = ∏ j, zB j ^ d j :=
    fun a => ⟨fun j => a j, rfl⟩
  have hKbox : ∀ b : B, IsBoxSum (p ^ n) zB b := isBoxSum_of_gradedPBasis hX hx n
  have hroot : ∀ b : B, ∃ d : KE, d ^ p ^ n = algebraMap B KE b :=
    exists_pow_eq_algebraMap_of_isBoxSum hyE hKbox
  have hEK : ∀ e : KE, ∃ b : B, e ^ p ^ n = algebraMap B KE b := by
    intro e
    have he : (e : Ω) ∈ B ⊔ adjoin k (Set.range y) := hKE ▸ e.2
    exact ⟨⟨_, pow_mem_of_mem_sup hTB he⟩, Subtype.ext rfl⟩
  -- The values and the residues of `F`.
  have hFpow : ∀ e ∈ F, e ^ p ^ n ∈ Lθ := fun e he =>
    pow_mem_of_mem_sup (fun t ht => hBLθ (hTB t ht)) (hF ▸ he)
  have hvalF' : ∀ e ∈ F, e ≠ 0 → ∃ d ∈ KE, W.valuation e = W.valuation d := by
    intro e he he0
    obtain ⟨b, hb, hbe⟩ := hvalθ _ (hLθ ▸ hFpow e he) (pow_ne_zero _ he0)
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hbe
      exact pow_ne_zero _ he0 hbe
    obtain ⟨d, hd, hdb⟩ := hvalE b hb hb0
    refine ⟨d, hd, (pow_left_inj₀ zero_le zero_le (pow_ne_zero n hp.ne_zero)).1 ?_⟩
    rw [← map_pow, hbe, hdb]
  have hresF : ∀ e ∈ F, W.valuation e = 1 → ∃ d ∈ KE, W.valuation (e - d) < 1 :=
    fun e _ he1 => hres e he1
  -- Lemma 4.2.30 (1) and Lemma A3.6 over `K_E` (step 2).
  have hLEF : L ⊔ adjoin k (Set.range y) ≤ F := hF ▸ sup_le_sup_right hLLθ _
  have hθLE : θ ∉ L ⊔ adjoin k (Set.range y) := fun h =>
    hD.not_mem (mem_of_mem_sup_of_artinSchreier (n := n) (fun t ht => hBL (hTB t ht)) hzL h)
  have h5' : ∀ e ∈ KE, ∀ x ∈ L ⊔ adjoin k (Set.range y), θ ^ p - θ ≠ e + (x ^ p - x) :=
    fun e he x hx => artinSchreier_ne_of_isAlgebraicallyMaximalIn hmax hKEP hLEF
      (hLθF hθLθ) hθLE hvalF' hresF he hx
  have hT' : ∀ t ∈ Set.range y, IsIntegral L t := fun t ht =>
    IsIntegral.of_pow (pow_pos hp.pos n) (isIntegral_algebraMap (x := (⟨_, hBL (hTB t ht)⟩ : L)))
  have hA : ∀ x ∈ L ⊔ adjoin k (Set.range y), ∀ e ∈ KE,
      1 ≤ W.valuation ((θ ^ p - θ) - (x ^ p - x) - e) := fun x hx e he =>
    one_le_valuation_of_not_mem_add (T2DefectStep.isHenselianIn_of_isCoordinateOver hC) hT' hKEP
      ((le_sup_left : L ≤ _) hzL) h5' hx he
  have hA' : ∀ P : KE[X], ∀ e : KE, 1 ≤ W.valuation
      (aeval θ₀ g₀ - (aeval θ₀ P ^ p - aeval θ₀ P) - algebraMap KE Ω e) := by
    intro P e
    have hPx : s₀ + aeval θ₀ P ∈ L ⊔ adjoin k (Set.range y) :=
      add_mem ((le_sup_left : L ≤ _) hs₀) (aeval_mem (fun e => hKEP e.2)
        ((le_sup_left : L ≤ _) hθ₀L) P)
    have h := hA _ hPx e e.2
    rw [hg₀]
    convert h using 3
    · rw [add_pow_char]
      ring
    · rfl
  -- The polynomial over `K_E` and the good centre (step 1).
  have hdegf : (g₀.map (algebraMap B KE)).natDegree = g₀.natDegree := natDegree_map _
  have hfΩ : (g₀.map (algebraMap B KE)).map (algebraMap KE Ω) = g₀.map (algebraMap B Ω) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  obtain ⟨aB, ⟨cB, hcB⟩, hgoodC⟩ := hgood
  have hgoodE : IsCutGoodCentre p W.valuation θ₀
      ((g₀.map (algebraMap B KE)).map (algebraMap KE Ω))
      (algebraMap KE Ω (algebraMap B KE aB)) := by
    rw [hfΩ]
    exact hgoodC
  choose d hd using fun j => hroot ((hasseDeriv j g₀).eval aB)
  have hd' : ∀ j ∈ Icc 1 (g₀.map (algebraMap B KE)).natDegree,
      d j ^ p ^ n = (hasseDeriv j (g₀.map (algebraMap B KE))).eval (algebraMap B KE aB) := by
    intro j _
    rw [hd j, hasseDeriv_map, eval_map, eval₂_hom]
  have hdeg : (g₀.map (algebraMap B KE)).natDegree < p ^ (n + 1) := by
    rw [hdegf]
    exact hdeg₀
  obtain ⟨s, hs0, hs⟩ := exists_rootFamily (p := p) (g₀.map (algebraMap B KE))
    (algebraMap B KE aB) hdeg d hd'
  -- A nonzero reduced coefficient (step 3).
  have hCf : ∀ q : KE[X], ∀ b : KE, g₀.map (algebraMap B KE) - (q ^ p - q) ≠ C b := by
    intro q b hqb
    have h := hA' q b
    have e := congrArg (aeval θ₀) hqb
    rw [map_sub, map_sub, map_pow, aeval_C, aeval_map_algebraMap] at e
    rw [e, sub_self, map_zero] at h
    exact absurd h (not_le.2 zero_lt_one)
  have hne := exists_frobeniusReducedCoeff_ne_zero _ _ s hs0 hs hCf
  -- Kernel 10 with cut weights (step 3).
  obtain ⟨q, hFdom⟩ := exists_frobeniusReduction_isCutLinearlyDominant hcut
    (g₀.map (algebraMap B KE)) (algebraMap B KE aB) s hs0 hs
    ⟨_, ⟨cB, rfl⟩, hcB⟩ hne (hgoodE.frobeniusReducedCoeff_ne s hs0 hs)
  set FΩ := ((g₀.map (algebraMap B KE)) - (q ^ p - q)).map (algebraMap KE Ω) with hFΩ
  -- Fact (F2) for `F` (step 4).
  have h1F : ∀ b ∈ Set.range (algebraMap B Ω), 1 ≤ W.valuation (FΩ.eval θ₀ - FΩ.eval b) := by
    rintro _ ⟨β, rfl⟩
    have e1 : FΩ.eval θ₀ = aeval θ₀ g₀ - (aeval θ₀ q ^ p - aeval θ₀ q) := by
      rw [hFΩ, eval_map_algebraMap, map_sub, map_sub, map_pow, aeval_map_algebraMap]
    have e2 : FΩ.eval (algebraMap B Ω β) = algebraMap KE Ω
        (aeval (algebraMap B KE β) ((g₀.map (algebraMap B KE)) - (q ^ p - q))) := by
      rw [hFΩ, IsScalarTower.algebraMap_apply B KE Ω, eval_map_algebraMap,
        aeval_algebraMap_apply]
    rw [e1, e2]
    exact hA' q _
  have hN := one_lt_endpointWeight_of_cut hcut.exists_lt hFdom h1F
  -- The components of `q` (step 5).
  choose β hβ using fun e : KE => exists_sum_algebraMap_mul_prod hyE hEK hKbox e
  obtain ⟨R, hR⟩ : ∃ R : (Fin r → Fin (p ^ n)) → B[X],
      R = fun a => ∑ j ∈ q.support, Polynomial.monomial j (β (q.coeff j) a) := ⟨_, rfl⟩
  have hRc : ∀ a j, (R a).coeff j = if j ∈ q.support then β (q.coeff j) a else 0 := by
    intro a j
    simp only [hR, finsetSum_coeff, coeff_monomial, sum_ite_eq']
  have hqdec : q.map (algebraMap KE Ω) = ∑ a, radicalComponent y R a := by
    ext j
    simp only [radicalComponent, finsetSum_coeff, coeff_C_mul, coeff_map, hRc]
    by_cases hj : j ∈ q.support
    · simp only [hj, ↓reduceIte]
      conv_lhs => rw [← hβ (q.coeff j)]
      rw [map_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [map_mul, map_prod, mul_comm]
      rfl
    · simp only [hj, ↓reduceIte, map_zero, mul_zero, sum_const_zero]
      rw [notMem_support_iff.mp hj, map_zero]
  -- The component of degree `0`.
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin r → Fin (p ^ n), ∀ i, (a₀ i : ℕ) = 0 :=
    ⟨fun _ => ⟨0, Nat.pos_of_ne_zero (pow_ne_zero n hp.ne_zero)⟩, fun _ => rfl⟩
  have hcomp0 : radicalComponent y R a₀ = (R a₀).map (algebraMap B Ω) := by
    simp only [radicalComponent, ha₀, pow_zero, prod_const_one, map_one, one_mul]
  have hDa : ∀ a ∈ univ.erase a₀, ∃ l, (a l : ℕ) ≠ 0 := by
    intro a ha
    by_contra h
    push Not at h
    exact (mem_erase.1 ha).1 (funext fun l => Fin.ext ((h l).trans (ha₀ l).symm))
  -- The representative `f^0`.
  have hcL : s₀ + aeval θ₀ (R a₀) ∈ L :=
    add_mem hs₀ (aeval_mem (fun b => hBL b.2) hθ₀L (R a₀))
  have hf0 : aeval θ₀ (g₀ - ((R a₀) ^ p - R a₀)) =
      (θ - (s₀ + aeval θ₀ (R a₀))) ^ p - (θ - (s₀ + aeval θ₀ (R a₀))) := by
    rw [map_sub, map_sub, map_pow, hg₀, sub_pow_char, add_pow_char]
    ring
  have hdec : g₀.map (algebraMap B Ω) =
      FΩ + ((∑ a, radicalComponent y R a) ^ p - ∑ a, radicalComponent y R a) := by
    rw [hFΩ, ← hqdec, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, hfΩ]
    abel
  have hf₀ : (g₀ - ((R a₀) ^ p - R a₀)).map (algebraMap B Ω) =
      FΩ + ∑ a ∈ univ.erase a₀, (radicalComponent y R a ^ p - radicalComponent y R a) := by
    rw [hFΩ, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_pow, hfΩ, hqdec, ← add_sum_erase _ _ (mem_univ a₀),
      hcomp0, add_pow_char, sum_pow_char, sum_sub_distrib]
    abel
  -- Kernel 11 with cut weights (step 6).
  have hFcoeff : ∀ j, FΩ.coeff j ∈ B ⊔ adjoin k (Set.range y) := by
    intro j
    rw [hFΩ, coeff_map, hKE]
    exact SetLike.coe_mem _
  have hFE : ∀ b ∈ Set.range (algebraMap B Ω),
      FΩ.eval b ∈ ((B ⊔ adjoin k (Set.range y) : IntermediateField k Ω) : Set Ω) := by
    rintro _ ⟨β, rfl⟩
    rw [hFΩ, IsScalarTower.algebraMap_apply B KE Ω, eval_map_algebraMap, aeval_algebraMap_apply,
      SetLike.mem_coe, hKE]
    exact SetLike.coe_mem _
  have hCcoeff : ∀ a j, (radicalComponent y R a).coeff j ∈ B ⊔ adjoin k (Set.range y) := by
    intro a j
    rw [radicalComponent, coeff_C_mul, coeff_map, hKE]
    exact mul_mem (prod_mem fun l _ => pow_mem (hyKE l) _) (hBKE (SetLike.coe_mem _))
  obtain ⟨hdom, -⟩ := isCutLinearlyDominant_of_negativeDescent_of_componentDistance hcut htf
    (exists_pow_eq_of_isAlgClosed W) hf₀ hFdom hN hFE
    (fun a ha ρ hρ hc => hcomp R FΩ hFcoeff hdec a (hDa a ha) ρ hρ hc)
    (fun a _ e he => hadm _ (hCcoeff a) e he)
  exact ⟨_, hcL, _, hf0, hdom⟩

end Core

/-! ### The radical base of the union base -/

section RootBase

/-- **A field of roots lies in the radical extension.** Let `B ≤ E` be fields between `k` and `Ω`, and let `B` have a graded `p`-basis of the monomials in `z_1, ..., z_r`. Let `y_i ^ (p ^ n) = z_i`, and let the `p ^ n`-th power of each element of `E` lie in `B`. Then `E ≤ B(y)`. Each element of `B` is a box sum for `z` (`Singularity.isBoxSum_of_gradedPBasis`), so each element of `E` is a sum `∑_a c_a y ^ a` with `c_a ∈ B` (`Singularity.exists_sum_algebraMap_mul_prod`). -/
theorem le_sup_adjoin_of_gradedPBasis {k Ω : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {B E : IntermediateField k Ω} (hBE : B ≤ E)
    {r n : ℕ} {z : Fin r → B} {y : Fin r → Ω} (hyE : ∀ i, y i ∈ E)
    (hy : ∀ i, y i ^ p ^ n = z i)
    (hX : GradedPBasis (W.valuation.comap (algebraMap B Ω)) p
      fun a : Fin r → Fin p => ∏ i, z i ^ (a i : ℕ))
    (hpow : ∀ e ∈ E, e ^ p ^ n ∈ B) : E ≤ B ⊔ adjoin k (Set.range y) := by
  classical
  intro e he
  let : Algebra B E := (inclusion hBE).toRingHom.toAlgebra
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  let yE : Fin r → E := fun i => ⟨y i, hyE i⟩
  have hyE' : ∀ i, yE i ^ p ^ n = algebraMap B E (z i) := fun i => Subtype.ext (hy i)
  have hx : ∀ a : Fin r → Fin p, ∃ d : Fin r → ℕ, ∏ i, z i ^ (a i : ℕ) = ∏ j, z j ^ d j :=
    fun a => ⟨fun j => a j, rfl⟩
  have hKbox : ∀ b : B, IsBoxSum (p ^ n) z b := isBoxSum_of_gradedPBasis hX hx n
  have hEK : ∀ e : E, ∃ b : B, e ^ p ^ n = algebraMap B E b := fun e =>
    ⟨⟨_, hpow e e.2⟩, Subtype.ext rfl⟩
  obtain ⟨β, hβ⟩ := exists_sum_algebraMap_mul_prod hyE' hEK hKbox ⟨e, he⟩
  have h : ((∑ a, algebraMap B E (β a) * ∏ i, yE i ^ (a i : ℕ) : E) : Ω) = e :=
    congrArg Subtype.val hβ
  rw [← h, IntermediateField.coe_sum]
  refine sum_mem fun a _ => ?_
  rw [IntermediateField.coe_mul, IntermediateField.coe_prod]
  refine mul_mem ((le_sup_left : B ≤ _) (β a).2) (prod_mem fun i _ => ?_)
  rw [IntermediateField.coe_pow]
  exact pow_mem ((le_sup_right : adjoin k _ ≤ _) (subset_adjoin k (Set.range y) ⟨i, rfl⟩)) _

variable {p r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω} {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}
  {ψ ψ' : V.ValueGroupˣ →* Ωˣ} {n : ℕ}

omit [IsScalarTower k K Ω] [IsScalarTower k V K] in
/-- **The union base of the roots is the radical base.** Let a monomial `ψ(u)` of value `1` have `u = 1`, and let `ψ'(u) ^ (p ^ n) = ψ(u)`. Then the union base of `ψ'` is `B(ψ'(g))`, with `B` the union base of `ψ`. The union base of `ψ'` lies in `B(ψ'(G))` (`Singularity.T2DominanceAtValue.unionBase_le_sup`), so the `p ^ n`-th power of each of its elements lies in `B`. Then `le_sup_adjoin_of_gradedPBasis` applies with the graded `p`-basis of `Singularity.T2Dominance.gradedPBasis_unionBase`. -/
theorem unionBase_eq_sup [Fact p.Prime] (hS : IsT2Setting r k K Ω V W)
    (hd : IsMonomialData p V g x) (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1)
    (hψ' : ∀ u, (ψ' u : Ω) ^ p ^ n = ψ u) :
    unionBase k W ψ' = unionBase k W ψ ⊔ adjoin k (Set.range fun i => monomial ψ' (g i)) := by
  have hp : p.Prime := Fact.out
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime hp
  have hBE : unionBase k W ψ ≤ unionBase k W ψ' := T2DominanceAtValue.unionBase_le_of_pow hψ'
  have hTB : ∀ t ∈ Set.range (fun u => (ψ' u : Ω)), t ^ p ^ n ∈ unionBase k W ψ := by
    rintro _ ⟨u, rfl⟩
    change (ψ' u : Ω) ^ p ^ n ∈ _
    rw [hψ' u]
    exact mem_unionBase ψ u
  refine le_antisymm (le_sup_adjoin_of_gradedPBasis hBE (z := fun i => unionMonomial k W ψ (g i))
    (fun i => mem_unionBase ψ' _) (fun i => hψ' (Additive.toMul (g i)))
    (gradedPBasis_unionBase hS hd h1 _ fun _ _ => Iff.rfl)
    fun e he => pow_mem_of_mem_sup hTB (T2DominanceAtValue.unionBase_le_sup (pow_pos hp.pos n) hψ' he))
    (sup_le hBE (adjoin_le_iff.2 ?_))
  rintro _ ⟨i, rfl⟩
  exact mem_unionBase ψ' _

end RootBase

/-! ### The distance of a component over a field of roots -/

section ComponentDistance

set_option maxHeartbeats 1600000 in
/-- **The distance of a component over a field of roots** (Volume 9, Lemmas A3.15 and A3.16, with Corollary 4.3.11 (1) and (5), over a general base). Let `θ₀` be a coordinate of `L` over a base `B`, let `L(θ)/L` be a defect step, and let `f ∈ B[X]` with `f(θ₀) = ℘(θ) - ℘(s)` for some `s ∈ L`. Let `y_i ^ (p ^ n) = u_i ∈ B`, and let `E = B(y)` have a graded `p`-basis of monomials in `y`. Let each value of `B` be the `p ^ n`-th power of a value of `E`, let each element of `Ω` of value `1` be near an element of `E`, and let the values `w(c y ^ a)` with `c ∈ B` separate the exponents `a`. Let `f = F + ℘(∑_a y ^ a R_a)` with `R_a ∈ B[X]` and `F ∈ E[X]`. Let `1 < ρ`, and let some `w(F(θ₀) - c)` with `c ∈ E` be less than `ρ ^ p`. Then for each `a ≠ 0`, some `w(y ^ a R_a(θ₀) - e)` with `e ∈ E` is less than `ρ`.

The proof is the proof of `Singularity.T2RadicalBase.exists_radicalComponent_sub_lt` for Target T1. The value grading of `M = L(θ, y)` comes from the separation of the values (`Singularity.T2DominanceAtValue.isValueGrading_radicalGrading_of_ne`), and the immediate extension `M / E` comes from the values and the residues of `E`, as in `Singularity.T2RadicalBase.exists_isFrobeniusDescent_of_roots`. -/
theorem exists_radicalComponent_sub_lt_of_roots {k Ω : Type u} [Field k] {p : ℕ} [CharP k p]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω} [MulArchimedean W.ValueGroup]
    {L B E : IntermediateField k Ω} {θ₀ θ : Ω} (hC : IsCoordinateOver W B L θ₀)
    (hD : IsDefectStep p k W L θ) {r n : ℕ} {u y : Fin r → Ω} (hu : ∀ i, u i ∈ B)
    (hy : ∀ i, y i ^ p ^ n = u i) (hEdef : B ⊔ adjoin k (Set.range y) = E)
    (hyE : ∀ i, y i ∈ E)
    (hX : GradedPBasis (W.valuation.comap (algebraMap B Ω)) p
      fun a : Fin r → Fin p => ∏ i, (⟨u i, hu i⟩ : B) ^ (a i : ℕ))
    (hXE : GradedPBasis (W.valuation.comap (algebraMap E Ω)) p
      fun a : Fin r → Fin p => ∏ i, (⟨y i, hyE i⟩ : E) ^ (a i : ℕ))
    (hvalE : ∀ b ∈ B, b ≠ 0 → ∃ d ∈ E, W.valuation b = W.valuation d ^ p ^ n)
    (hres : ∀ e : Ω, W.valuation e = 1 → ∃ d ∈ E, W.valuation (e - d) < 1)
    (hsep : ∀ c ∈ B, ∀ c' ∈ B, c ≠ 0 → c' ≠ 0 → ∀ a b : Fin r → Fin (p ^ n), a ≠ b →
      W.valuation (c * ∏ i, y i ^ (a i : ℕ)) ≠ W.valuation (c' * ∏ i, y i ^ (b i : ℕ)))
    {s : Ω} (hs : s ∈ L) {g : B[X]} (hg : aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s))
    (R : (Fin r → Fin (p ^ n)) → B[X]) (F : Polynomial Ω) (hF : ∀ j, F.coeff j ∈ E)
    (hgF : g.map (algebraMap B Ω) =
      F + ((∑ a, radicalComponent y R a) ^ p - ∑ a, radicalComponent y R a))
    {a : Fin r → Fin (p ^ n)} (ha : ∃ l, (a l : ℕ) ≠ 0) {ρ : W.ValueGroup} (hρ : 1 < ρ)
    (hc : ∃ c ∈ E, W.valuation (F.eval θ₀ - c) < ρ ^ p) :
    ∃ e ∈ E, W.valuation ((radicalComponent y R a).eval θ₀ - e) < ρ := by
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
  have hTB : ∀ t ∈ Set.range y, t ^ p ^ n ∈ B := by
    rintro _ ⟨i, rfl⟩
    rw [hy i]
    exact hu i
  -- The fields.
  obtain ⟨Lθ, hLθ⟩ : ∃ Lθ : IntermediateField k Ω, L ⊔ adjoin k {θ} = Lθ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField k Ω, Lθ ⊔ adjoin k (Set.range y) = M := ⟨_, rfl⟩
  have hLLθ : L ≤ Lθ := hLθ ▸ le_sup_left
  have hθLθ : θ ∈ Lθ := hLθ ▸ (le_sup_right : adjoin k {θ} ≤ _) (subset_adjoin k _ rfl)
  have hLθM : Lθ ≤ M := hM ▸ le_sup_left
  have hBE : B ≤ E := hEdef ▸ le_sup_left
  have hBLθ : B ≤ Lθ := hBL.trans hLLθ
  have hEM : E ≤ M := hEdef ▸ hM ▸ sup_le_sup_right hBLθ _
  -- The algebras.
  let : Algebra B M := (inclusion (hBLθ.trans hLθM)).toRingHom.toAlgebra
  let : Algebra B E := (inclusion hBE).toRingHom.toAlgebra
  let : Algebra E M := (inclusion hEM).toRingHom.toAlgebra
  have : IsScalarTower B E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  have : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  -- The valuations.
  let wM := W.valuation.comap (algebraMap M Ω)
  let vE := wM.comap (algebraMap E M)
  -- The elements.
  let zB : Fin r → B := fun i => ⟨u i, hu i⟩
  let yE : Fin r → E := fun i => ⟨y i, hyE i⟩
  have hyEB : ∀ i, yE i ^ p ^ n = algebraMap B E (zB i) := fun i => Subtype.ext (hy i)
  -- The graded `p`-bases of `B` and of `E`.
  have hx : ∀ a : Fin r → Fin p, ∃ d : Fin r → ℕ, ∏ i, zB i ^ (a i : ℕ) = ∏ j, zB j ^ d j :=
    fun a => ⟨fun j => a j, rfl⟩
  have hKbox : ∀ b : B, IsBoxSum (p ^ n) zB b := isBoxSum_of_gradedPBasis hX hx n
  have hEK : ∀ e : E, ∃ b : B, e ^ p ^ n = algebraMap B E b := fun e =>
    ⟨⟨_, pow_mem_of_mem_sup hTB (hEdef ▸ e.2)⟩, Subtype.ext rfl⟩
  have hBE' : GradedPBasis vE p fun a : Fin r → Fin p => ∏ i, yE i ^ (a i : ℕ) :=
    T2DominanceAtValue.gradedPBasis_of_le_iff (fun _ _ => Iff.rfl) hXE
  -- The values and the residues of `M`.
  have hMpow : ∀ e ∈ M, e ^ p ^ n ∈ Lθ := fun e he =>
    pow_mem_of_mem_sup (fun t ht => hBLθ (hTB t ht)) (hM ▸ he)
  have hvalM : ∀ e ∈ M, e ≠ 0 → ∃ d ∈ E, W.valuation e = W.valuation d := by
    intro e he he0
    obtain ⟨b, hb, hbe⟩ := hvalθ _ (hLθ ▸ hMpow e he) (pow_ne_zero _ he0)
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hbe
      exact pow_ne_zero _ he0 hbe
    obtain ⟨d, hd, hdb⟩ := hvalE b hb hb0
    refine ⟨d, hd, (pow_left_inj₀ zero_le zero_le (pow_ne_zero n hp.ne_zero)).1 ?_⟩
    rw [← map_pow, hbe, hdb]
  -- The immediate extension `M / E` (Corollary 4.3.11 (1)).
  have hLE : ImmediateOver vE wM := by
    refine immediateOver_of_values wM (fun _ _ => Iff.rfl) (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨d, hd, h⟩ := hvalM u u.2 fun h0 => hu (Subtype.ext h0)
      exact ⟨⟨d, hd⟩, h⟩
    · obtain ⟨d, hd, h⟩ := hres u hu
      exact ⟨⟨d, hd⟩, h⟩
  -- The value grading (Corollary 4.3.11 (1)).
  have hV : IsValueGrading wM (radicalGrading (q := p ^ n) Lθ M y) :=
    T2RadicalBase.isValueGrading_comap (algebraMap M Ω)
      (T2DominanceAtValue.isValueGrading_radicalGrading_of_ne (q := p ^ n) (S := Lθ) (B := B)
        (F := M) (fun c hc hc0 => hvalθ c (hLθ ▸ hc) hc0) hsep)
  have hK0 : ∀ c : B, algebraMap E M (algebraMap B E c) ∈
      radicalGrading (q := p ^ n) Lθ M y 0 := fun c => ⟨c, hBLθ c.2, by simp; rfl⟩
  have hyV : ∀ a : Fin r → Fin (p ^ n), algebraMap E M (∏ i, yE i ^ (a i : ℕ)) ∈
      radicalGrading (q := p ^ n) Lθ M y (id a) := fun a => ⟨1, one_mem _, by simp [yE]; rfl⟩
  have hE := exists_gradedSum hV hK0 hyV (exists_sum_algebraMap_mul_prod hyEB hEK hKbox)
  -- The components in `M`.
  have hRL : ∀ b, aeval θ₀ (R b) ∈ L := fun b => aeval_mem (fun e => hBL e.2) hθ₀L (R b)
  have hcompM : ∀ b, (radicalComponent y R b).eval θ₀ ∈ M := fun b => by
    rw [radicalComponent, eval_mul, eval_C, eval_map_algebraMap]
    exact mul_mem (prod_mem fun i _ => pow_mem (hEM (hyE i)) _) (hLθM (hLLθ (hRL b)))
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
    exact sum_mem fun j _ => mul_mem (hEM (hF j)) (pow_mem (hLθM (hLLθ hθ₀L)) _)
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
  obtain ⟨e, he⟩ := exists_valuation_component_sub_lt_of_artinSchreier (w := wM) hBE' hLE hV hE
    hθ'0 hS0 hzV hgM hρ ⟨⟨c, hc⟩, hcρ⟩ ha0
  exact ⟨e, e.2, he⟩

end ComponentDistance

/-! ### The three statements over the union base -/

section Hypotheses

/-- **The values near `θ₀` over the union base** (Volume 9, Corollary 4.2.24 in cut form, in the setting of Target T2). This statement holds (`unionCutValueConstant_holds`). Let `θ₀` be a coordinate of `L` over the union base `B` of `ψ`, and let the values `w(θ₀ - b)` with `b ∈ B` have no greatest lower bound. Then the value of each nonzero polynomial `G ∈ B[X]` is constant and nonzero near `θ₀`: some `U ≠ 0` and some `a₀ ∈ B` have `w(G(a)) = U` for each `a ∈ B` with `w(θ₀ - a) ≤ w(θ₀ - a₀)`. This is `Singularity.T1CaseOneOddDominant.CutValueConstant` with the union base in the place of `k(z)^h`. The union base is algebraically maximal (`Singularity.T2DefectStep.rootBaseMaximal_holds`). -/
def UnionCutValueConstant (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
        (∀ ℓ : W.ValueGroup,
          ¬ IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b)) ℓ) →
        ∀ G : (unionBase k W ψ)[X], G ≠ 0 →
          ∃ U ≠ 0, CutEventually W.valuation θ₀ (algebraMap (unionBase k W ψ) Ω) Set.univ
            fun a => W.valuation (algebraMap (unionBase k W ψ) Ω (G.eval a)) = U

/-- **The distance of a component over the union base** (Volume 9, Lemmas A3.15 and A3.16, with Corollary 4.3.11 (1), in the setting of Target T2). This statement holds (`unionRadicalComponentDistance_holds`). Let `B` be the union base of `ψ`, let `s ∈ L` and `f ∈ B[X]` with `f(θ₀) = ℘(θ) - ℘(s)`, let `y_i ^ (p ^ n) = ψ(g_i)`, and let `K_E = B(y)`. Let `f = F + ℘(∑_a y ^ a R_a)` with `R_a ∈ B[X]` and `F ∈ K_E[X]`. Let `1 < ρ`, and let some `w(F(θ₀) - c)` with `c ∈ K_E` be less than `ρ ^ p`. Then for each component `C_a = y ^ a R_a` with `a ≠ 0`, some `w(C_a(θ₀) - e)` with `e ∈ K_E` is less than `ρ`. This is `Singularity.T1CaseOneOddDominant.RadicalComponentDistance` with the union base in the place of `k(z)^h`. -/
def UnionRadicalComponentDistance (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
      IsDefectStep p k W L θ →
        (∀ ℓ : W.ValueGroup,
          ¬ IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b)) ℓ) →
        ∀ s ∈ L, ∀ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ ^ p - θ) - (s ^ p - s) →
          ∀ (n : ℕ) (y : Fin r → Ω), (∀ i, y i ^ p ^ n = monomial ψ (g i)) →
          ∀ (R : (Fin r → Fin (p ^ n)) → (unionBase k W ψ)[X]) (F : Polynomial Ω),
            (∀ j, F.coeff j ∈ unionBase k W ψ ⊔ adjoin k (Set.range y)) →
            f.map (algebraMap _ Ω) =
              F + ((∑ a, radicalComponent y R a) ^ p - ∑ a, radicalComponent y R a) →
            ∀ a : Fin r → Fin (p ^ n), (∃ l, (a l : ℕ) ≠ 0) → ∀ ρ : W.ValueGroup, 1 < ρ →
              (∃ c ∈ unionBase k W ψ ⊔ adjoin k (Set.range y),
                W.valuation (F.eval θ₀ - c) < ρ ^ p) →
              ∃ e ∈ unionBase k W ψ ⊔ adjoin k (Set.range y),
                W.valuation ((radicalComponent y R a).eval θ₀ - e) < ρ

/-- **The Taylor weights near `θ₀` over the union base** (Volume 9, Lemma 4.2.26, the lower half, in cut form, in the setting of Target T2). This statement holds (`unionCutTaylorBound_holds`). Let `B` be the union base of `ψ`, let `y_i ^ (p ^ n) = ψ(g_i)` and `K_E = B(y)`. Let `G ∈ K_E[X]` and `e ∈ K_E`. Then some `a₃ ∈ B` has `w(G^[i](θ₀)) w(θ₀ - a₃) ^ i < w(G(θ₀) - e)` for each `1 ≤ i ≤ deg G`. This is `Singularity.T1CaseOneOddDominant.CutTaylorBound` with the union base in the place of `k(z)^h`. -/
def UnionCutTaylorBound (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
        (∀ ℓ : W.ValueGroup,
          ¬ IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b)) ℓ) →
        ∀ (n : ℕ) (y : Fin r → Ω), (∀ i, y i ^ p ^ n = monomial ψ (g i)) → ∀ G : Polynomial Ω,
          (∀ j, G.coeff j ∈ unionBase k W ψ ⊔ adjoin k (Set.range y)) →
          ∀ e ∈ unionBase k W ψ ⊔ adjoin k (Set.range y),
            ∃ a₃ ∈ Set.range (algebraMap (unionBase k W ψ) Ω),
              ∀ i ∈ Icc 1 G.natDegree, W.valuation ((hasseDeriv i G).eval θ₀) *
                W.valuation (θ₀ - a₃) ^ i < W.valuation (G.eval θ₀ - e)

end Hypotheses

/-! ### The reduction of the irrational case -/

section Main

variable {p r : ℕ}

/-- **The irrational case of Case 1 for Target T2 from the cut inputs** (Volume 9, Theorem 5.3.8, the proof, Case 1, for `λ ∉ QG'`). `UnionCutValueConstant p r`, `UnionRadicalComponentDistance p r` and `UnionCutTaylorBound p r` imply `Singularity.T2CaseOneRational.UnionCaseOneIrrational p r`.

The proof. H3 gives `s₀ ∈ L` and `g₀ ∈ B[X]` with `g₀(θ₀) = ℘(θ) - ℘(s₀)` (`Singularity.T2DominanceAtValue.exists_polynomialRepresentative`). The cut of `B` is of distance type and tie free (`Singularity.isDistanceCut_of_comap_eq`, `Singularity.isTieFreeCut_of_comap_eq`), and `UnionCutValueConstant` gives a good centre of `g₀`. Let `n` be the degree of `g₀`, let `ψ'(u)` be the `p ^ n`-th root of `ψ(u)`, and let `y_i = ψ'(g_i)`. Then `K_E = B(y)` is the union base of `ψ'` (`unionBase_eq_sup`), so it is algebraically maximal. The core `exists_isCutLinearlyDominant_of_roots` gives the representative. -/
theorem unionCaseOneIrrational_of_cutValueConstant (hV : UnionCutValueConstant.{u} p r)
    (hA : UnionRadicalComponentDistance.{u} p r) (hT : UnionCutTaylorBound.{u} p r) :
    T2CaseOneRational.UnionCaseOneIrrational.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD hirr
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1 := fun _ hu =>
    T2DefectStep.eq_one_of_valuation_root_eq_one hS hφ hψ hu
  have := mulArchimedean_of_isT2Setting hS
  have : MulArchimedean W.ValueGroup := T1DominanceInputs.mulArchimedean_of_units
  -- The representative and the good centre.
  obtain ⟨s₀, hs₀, g₀, hg₀⟩ := T2DominanceAtValue.exists_polynomialRepresentative hS hC hD
  have hcut := isDistanceCut_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq hirr
  obtain ⟨a, -, ⟨_, ⟨c, -, rfl⟩, hc⟩, hgood⟩ := exists_isCutGoodCentre_of_cut
    (by rwa [Set.image_univ]) (hV k K Ω V W hS g x φ n₀ ψ L θ₀ hd hφ hn₀ hcop hψ hC hirr) g₀
  -- The roots `ψ'(u) = ψ(u) ^ (1 / p ^ n)`.
  let ψ' : V.ValueGroupˣ →* Ωˣ :=
    (Units.map (iterateFrobeniusEquiv Ω p g₀.natDegree).symm.toMonoidHom).comp ψ
  have hψ' : ∀ u, (ψ' u : Ω) ^ p ^ g₀.natDegree = ψ u := fun u => by
    have h := (iterateFrobeniusEquiv Ω p g₀.natDegree).apply_symm_apply (ψ u : Ω)
    rw [iterateFrobeniusEquiv_def] at h
    exact h
  have h1' : ∀ u : V.ValueGroupˣ, W.valuation (ψ' u : Ω) = 1 → u = 1 := fun u hu =>
    h1 u (by rw [← hψ' u, map_pow, hu, one_pow])
  have hdeg : g₀.natDegree < p ^ (g₀.natDegree + 1) :=
    (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt)
  have hy : ∀ i, monomial ψ' (g i) ^ p ^ g₀.natDegree = monomial ψ (g i) := fun i =>
    hψ' (Additive.toMul (g i))
  -- The radical base is the union base of `ψ'`.
  have hE := unionBase_eq_sup hS hd h1 hψ'
  have hmax : IsAlgebraicallyMaximalIn
      (unionBase k W ψ ⊔ adjoin k (Set.range fun i => monomial ψ' (g i)) : IntermediateField k Ω)
      W.valuation := by
    rw [← hE]
    exact T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one hp hS hd h1'
  have hvalE : ∀ b ∈ unionBase k W ψ, b ≠ 0 →
      ∃ d ∈ unionBase k W ψ ⊔ adjoin k (Set.range fun i => monomial ψ' (g i)),
        W.valuation b = W.valuation d ^ p ^ g₀.natDegree := by
    intro b hb hb0
    obtain ⟨u, hu⟩ := T2DefectStep.exists_valuation_root_eq g hS h1 hb hb0
    exact ⟨ψ' u, hE.le (mem_unionBase ψ' u), by rw [← hu, ← hψ' u, map_pow]⟩
  have hres : ∀ e : Ω, W.valuation e = 1 → ∃ d ∈ unionBase k W ψ ⊔
      adjoin k (Set.range fun i => monomial ψ' (g i)), W.valuation (e - d) < 1 := by
    intro e he
    obtain ⟨c, hc⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS he.le
    exact ⟨_, IntermediateField.algebraMap_mem _ c, hc⟩
  -- The core.
  obtain ⟨c, hcL, f, hf, hdom⟩ := exists_isCutLinearlyDominant_of_roots hC hD
    (u := fun i => monomial ψ (g i)) (y := fun i => monomial ψ' (g i))
    (fun i => mem_unionBase ψ _) hy (gradedPBasis_unionBase hS hd h1 _ fun _ _ => Iff.rfl)
    hmax hvalE hres hs₀ hg₀ hdeg hcut
    (isTieFreeCut_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq hirr) ⟨a, ⟨c, hc⟩, hgood⟩
    (fun R F hF hdec => hA k K Ω V W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD hirr s₀ hs₀
      g₀ hg₀ g₀.natDegree _ hy R F hF hdec)
    (hT k K Ω V W hS g x φ n₀ ψ L θ₀ hd hφ hn₀ hcop hψ hC hirr g₀.natDegree _ hy)
  exact ⟨c, hcL, f, hf, aeval_hasseDeriv_mul_pow_lt_of_isCutLinearlyDominant hdom⟩

/-! ### The three hypotheses hold -/

/-- **The values near `θ₀` over the union base hold** (Volume 9, Corollary 4.2.24 in cut form, in the setting of Target T2). For a prime `p`, the hypothesis `UnionCutValueConstant p r` holds. The union base is algebraically maximal (`Singularity.T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one`), and the values `w(θ₀ - b)` have no smallest element. So `Singularity.cutEventually_valuation_eval_eq_of_isAlgebraicallyMaximalIn` applies. -/
theorem unionCutValueConstant_holds (p r : ℕ) [Fact p.Prime] : UnionCutValueConstant.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ hd hφ _ _ hψ _ hirr G hG
  have h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1 := fun _ hu =>
    T2DefectStep.eq_one_of_valuation_root_eq_one hS hφ hψ hu
  exact cutEventually_valuation_eval_eq_of_isAlgebraicallyMaximalIn
    (T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one Fact.out hS hd h1)
    (exists_lt_of_not_isGLB_range hirr) hG

/-- **The Taylor weights near `θ₀` over the union base hold** (Volume 9, Lemma 4.2.26, the lower half, in cut form, in the setting of Target T2). For a prime `p`, the hypothesis `UnionCutTaylorBound p r` holds. The `p ^ n`-th power of each element of `K_E = B(y)` lies in the union base `B`, and `B` is algebraically maximal. So `Singularity.exists_valuation_hasseDeriv_mul_pow_lt_sub_of_isAlgebraicallyMaximalIn` applies. -/
theorem unionCutTaylorBound_holds (p r : ℕ) [Fact p.Prime] : UnionCutTaylorBound.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ hd hφ _ _ hψ _ hirr n y hy G hG e he
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime Fact.out
  have h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1 := fun _ hu =>
    T2DefectStep.eq_one_of_valuation_root_eq_one hS hφ hψ hu
  have hpow : ∀ c ∈ unionBase k W ψ ⊔ adjoin k (Set.range y),
      ∃ b : unionBase k W ψ, c ^ p ^ n = algebraMap _ Ω b := fun c hc =>
    ⟨⟨_, pow_mem_of_mem_sup (by rintro _ ⟨i, rfl⟩; rw [hy i]; exact mem_unionBase ψ _) hc⟩, rfl⟩
  obtain ⟨a, ha⟩ := exists_valuation_hasseDeriv_mul_pow_lt_sub_of_isAlgebraicallyMaximalIn
    (T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one Fact.out hS hd h1)
    (exists_lt_of_not_isGLB_range hirr) G (fun j => hpow _ (hG j)) e (hpow e he)
  exact ⟨_, ⟨a, rfl⟩, ha⟩

/-- **The distance of a component over the union base holds** (Volume 9, Lemmas A3.15 and A3.16, with Corollary 4.3.11 (1) and (5), in the setting of Target T2). The hypothesis `UnionRadicalComponentDistance p r` holds. The roots `y_i` are `ψ'(g_i)` with `ψ'(u) ^ (p ^ n) = ψ(u)`, since the `p ^ n`-th power is injective in characteristic `p`. So `K_E = B(y)` is the union base of `ψ'` (`unionBase_eq_sup`), with the graded `p`-basis of `Singularity.T2Dominance.gradedPBasis_unionBase`, and the values `w(c y ^ a)` separate the exponents (`Singularity.T2DominanceAtValue.valuation_mul_prod_ne`). Then `exists_radicalComponent_sub_lt_of_roots` applies. The hypothesis that the distance is not in the value group is not used. -/
theorem unionRadicalComponentDistance_holds (p r : ℕ) :
    UnionRadicalComponentDistance.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ hd hφ _ _ hψ hC hD _ s hs f hf
    n y hy R F hF hfF a ha ρ hρ hc
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime hp
  have h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1 := fun _ hu =>
    T2DefectStep.eq_one_of_valuation_root_eq_one hS hφ hψ hu
  have := mulArchimedean_of_isT2Setting hS
  have : MulArchimedean W.ValueGroup := T1DominanceInputs.mulArchimedean_of_units
  -- The roots `ψ'(u) = ψ(u) ^ (1 / p ^ n)`.
  let ψ' : V.ValueGroupˣ →* Ωˣ :=
    (Units.map (iterateFrobeniusEquiv Ω p n).symm.toMonoidHom).comp ψ
  have hψ' : ∀ u, (ψ' u : Ω) ^ p ^ n = ψ u := fun u => by
    have h := (iterateFrobeniusEquiv Ω p n).apply_symm_apply (ψ u : Ω)
    rw [iterateFrobeniusEquiv_def] at h
    exact h
  have h1' : ∀ u : V.ValueGroupˣ, W.valuation (ψ' u : Ω) = 1 → u = 1 := fun u hu =>
    h1 u (by rw [← hψ' u, map_pow, hu, one_pow])
  -- The roots `y_i` are `ψ'(g_i)`.
  have hyψ : y = fun i => monomial ψ' (g i) := funext fun i =>
    (iterateFrobeniusEquiv Ω p n).injective (by
      rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, hy i]
      exact (hψ' (Additive.toMul (g i))).symm)
  subst hyψ
  -- The radical base is the union base of `ψ'`.
  have hE := unionBase_eq_sup hS hd h1 hψ'
  have hvalE : ∀ b ∈ unionBase k W ψ, b ≠ 0 →
      ∃ d ∈ unionBase k W ψ', W.valuation b = W.valuation d ^ p ^ n := by
    intro b hb hb0
    obtain ⟨u, hu⟩ := T2DefectStep.exists_valuation_root_eq g hS h1 hb hb0
    exact ⟨ψ' u, mem_unionBase ψ' u, by rw [← hu, ← hψ' u, map_pow]⟩
  have hres : ∀ e : Ω, W.valuation e = 1 → ∃ d ∈ unionBase k W ψ', W.valuation (e - d) < 1 := by
    intro e he
    obtain ⟨c, hc⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS he.le
    exact ⟨_, IntermediateField.algebraMap_mem _ c, hc⟩
  rw [← hE] at hF hc ⊢
  exact exists_radicalComponent_sub_lt_of_roots hC hD (u := fun i => monomial ψ (g i))
    (fun i => mem_unionBase ψ _) (fun i => hψ' _) hE.symm (fun i => mem_unionBase ψ' _)
    (gradedPBasis_unionBase hS hd h1 _ fun _ _ => Iff.rfl)
    (gradedPBasis_unionBase hS hd h1' _ fun _ _ => Iff.rfl) hvalE hres
    (T2DominanceAtValue.valuation_mul_prod_ne hS hd h1 hψ') hs hf R F hF hfF ha hρ hc

/-! ### The irrational case -/

/-- **The irrational case of Case 1 for Target T2** (Volume 9, Theorem 5.3.8, the proof, Case 1, for `λ ∉ QG'`). The named hypothesis `Singularity.T2CaseOneRational.UnionCaseOneIrrational p r` holds. A defect step makes `p` prime, so the three hypotheses hold (`unionCutValueConstant_holds`, `unionRadicalComponentDistance_holds`, `unionCutTaylorBound_holds`), and `unionCaseOneIrrational_of_cutValueConstant` applies. -/
theorem unionCaseOneIrrational_holds (p r : ℕ) :
    T2CaseOneRational.UnionCaseOneIrrational.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD hirr
  have : Fact p.Prime := ⟨T1DefectStep.prime_of_isDefectStep hD⟩
  exact unionCaseOneIrrational_of_cutValueConstant (unionCutValueConstant_holds p r)
    (unionRadicalComponentDistance_holds p r) (unionCutTaylorBound_holds p r) k K Ω V W hS g x φ
    n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD hirr

/-- **The dichotomy of Case 1 for Target T2** (Volume 9, Theorem 5.3.8 of the handbook, the proof, Case 1). The named hypothesis `Singularity.T2DefectStep.CaseOneDichotomy p r` holds. The irrational case is `unionCaseOneIrrational_holds`. The rational case is `Singularity.T2RadicalBase.unionCaseOneRational_of_tie` with the tie theorem `Singularity.T2TameRootChange.unionTieRational_holds`. The proof is `Singularity.T2CaseOneRational.caseOneDichotomy_of_unionCases`. -/
theorem caseOneDichotomy_holds (p r : ℕ) : T2DefectStep.CaseOneDichotomy.{u} p r :=
  T2CaseOneRational.caseOneDichotomy_of_unionCases (unionCaseOneIrrational_holds p r)
    (T2RadicalBase.unionCaseOneRational_of_tie T2TameRootChange.unionTieRational_holds)

/-- **Proposition 5.4.9 for Target T2** (Volume 9 of the handbook). The named hypothesis `Singularity.T2Assembly.DefectStep p r` holds, by `caseOneDichotomy_holds` and `Singularity.T2DominanceAtValue.defectStep_of_caseOne`. -/
theorem defectStep_holds (p r : ℕ) : T2Assembly.DefectStep.{u} p r :=
  T2DominanceAtValue.defectStep_of_caseOne (caseOneDichotomy_holds p r)

end Main

end Singularity.T2CaseOneIrrational
