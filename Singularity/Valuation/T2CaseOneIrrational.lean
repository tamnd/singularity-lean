/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1CaseOneOddDominant
import Singularity.Valuation.T2CaseOneRational
import Singularity.Valuation.T2DominanceAtValue

/-!
# The irrational case of Case 1 for Target T2

This file is part of the Lean work on Target T2 (issue #580) of the milestone S10. It reduces the hypothesis `Singularity.T2CaseOneRational.UnionCaseOneIrrational` (Volume 9, Theorem 5.3.8 of the handbook, the proof, Case 1 with Theorem 5.3.7, when the distance `λ` is not in `QG'`) to three named hypotheses over the union base: the values near `θ₀` (Corollary 4.2.24 in cut form), the distance of a component (Lemmas A3.15 and A3.16) and the Taylor weights near `θ₀` (Lemma 4.2.26, the lower half). These are the hypotheses of `Singularity/Valuation/T1CaseOneOddDominant.lean` for Target T1, with the union base in the place of `k(z)^h`. Then it gives `Singularity.T2Assembly.DefectStep p r` from the three hypotheses and the two hypotheses of the rational case.

## The setting

Let `B` be the union base of `ψ`, with `ψ(u) ^ n₀ = φ(u)`, in an algebraically closed field `Ω` of characteristic `p`. Let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. In the irrational case, the values `w(θ₀ - b)` with `b ∈ B` have no greatest lower bound in the value group of `Ω`. Then the image of `B` in `Ω` is a cut of distance type, and the cut is tie free. Let `y_i ^ (p ^ n) = ψ(g_i)`, and let `K_E = B(y)` be the radical base.

## The proof

1. The core `exists_isCutLinearlyDominant_of_roots` is steps 1 to 6 of the proof of `Singularity.T1CaseOneOddDominant.exists_isCutLinearlyDominant_of_goodCentre`, for a general base `B` with a graded `p`-basis `u ^ a`, roots `y_i ^ (p ^ n) = u_i`, and a radical base `K_E = B(y)` that is algebraically maximal. The values of `L(θ, y)` come from the values of `L(θ)` and the `p ^ n`-th roots of the values of `B` in `K_E`. The residues come from a hypothesis on `Ω`.
2. In the setting of Target T2, let `n` be the degree of the representative `g₀` and let `ψ'(u)` be the `p ^ n`-th root of `ψ(u)`. Then `K_E` with `y_i = ψ'(g_i)` is the union base of `ψ'` (`unionBase_eq_sup`). So `K_E` is algebraically maximal (`Singularity.T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one`), and each value of `B` is a `p ^ n`-th power of a value of `K_E`.
3. The good centre comes from the named hypothesis `UnionCutValueConstant` (`Singularity.T1CaseOneOddDominant.exists_isCutGoodCentre_of_cut`). The core gives `f ∈ B[X]` and `c ∈ L` with `f(θ₀) = ℘(θ - c)` and `M(f) = {1}` in the cut form. This gives the conclusion of `UnionCaseOneIrrational` (`aeval_hasseDeriv_mul_pow_lt_of_isCutLinearlyDominant`).

## Main definitions

* `UnionCutValueConstant p r`: Corollary 4.2.24 in cut form, for the union base. A named hypothesis.
* `UnionRadicalComponentDistance p r`: Lemmas A3.15 and A3.16 with Corollary 4.3.11 (1), for the radical base `K_E` of the union base. A named hypothesis.
* `UnionCutTaylorBound p r`: Lemma 4.2.26, the lower half, in cut form, for the radical base `K_E` of the union base. A named hypothesis.

## Main results

* `aeval_hasseDeriv_mul_pow_lt_of_isCutLinearlyDominant`: `M(f) = {1}` in the cut form gives `f_1(t) ≠ 0` and `β_j w(t - a) ^ (j - 1) < β_1` at some point `a`, for each `j ≥ 2`.
* `exists_isCutLinearlyDominant_of_roots`: steps 1 to 6 for one representative over a general base.
* `unionBase_eq_sup`: the union base of the roots `ψ'` is `B(ψ'(g))`.
* `unionCaseOneIrrational_of_cutValueConstant`: `UnionCutValueConstant p r`, `UnionRadicalComponentDistance p r` and `UnionCutTaylorBound p r` imply `Singularity.T2CaseOneRational.UnionCaseOneIrrational p r`.
* `defectStep_of_caseOne_inputs`: these three hypotheses, `Singularity.T2CaseOneRational.UnionFrobeniusDescentRational p r` and `Singularity.T2CaseOneRational.UnionTieRational p r` imply `Singularity.T2Assembly.DefectStep p r`.

## What is not proved

* `UnionCutValueConstant`, `UnionRadicalComponentDistance` and `UnionCutTaylorBound` are not proved.
* `UnionFrobeniusDescentRational` and `UnionTieRational` are not proved here.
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

variable {p r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω} {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}
  {ψ ψ' : V.ValueGroupˣ →* Ωˣ} {n : ℕ}

omit [IsAlgClosed k] [IsScalarTower k K Ω] [IsScalarTower k V K] in
/-- **The union base of the roots is the radical base.** Let a monomial `ψ(u)` of value `1` have `u = 1`, and let `ψ'(u) ^ (p ^ n) = ψ(u)`. Then the union base of `ψ'` is `B(ψ'(g))`, with `B` the union base of `ψ`. The union base of `ψ'` lies in `B(ψ'(G))` (`Singularity.T2DominanceAtValue.unionBase_le_sup`), so the `p ^ n`-th power of each of its elements lies in `B`. Each element of `B` is a box sum for the monomials `ψ(g)` (`Singularity.isBoxSum_of_gradedPBasis`), so each element of the union base of `ψ'` is a sum `∑_a c_a ψ'(g) ^ a` with `c_a ∈ B` (`Singularity.exists_sum_algebraMap_mul_prod`). -/
theorem unionBase_eq_sup [Fact p.Prime] (hS : IsT2Setting r k K Ω V W)
    (hd : IsMonomialData p V g x) (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1)
    (hψ' : ∀ u, (ψ' u : Ω) ^ p ^ n = ψ u) :
    unionBase k W ψ' = unionBase k W ψ ⊔ adjoin k (Set.range fun i => monomial ψ' (g i)) := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime hp
  have hBE : unionBase k W ψ ≤ unionBase k W ψ' := T2DominanceAtValue.unionBase_le_of_pow hψ'
  refine le_antisymm (fun e he => ?_) (sup_le hBE (adjoin_le_iff.2 ?_))
  · let : Algebra (unionBase k W ψ) (unionBase k W ψ') := (inclusion hBE).toRingHom.toAlgebra
    have : CharP (unionBase k W ψ) p :=
      charP_of_injective_algebraMap (algebraMap k (unionBase k W ψ)).injective p
    let zB : Fin r → unionBase k W ψ := fun i => unionMonomial k W ψ (g i)
    let yE : Fin r → unionBase k W ψ' := fun i => unionMonomial k W ψ' (g i)
    have hyE : ∀ i, yE i ^ p ^ n = algebraMap _ _ (zB i) := fun i =>
      Subtype.ext (hψ' (Additive.toMul (g i)))
    have hX := gradedPBasis_unionBase hS hd h1
      (W.valuation.comap (algebraMap (unionBase k W ψ) Ω)) fun _ _ => Iff.rfl
    have hx : ∀ a : Fin r → Fin p, ∃ d : Fin r → ℕ, ∏ i, zB i ^ (a i : ℕ) = ∏ j, zB j ^ d j :=
      fun a => ⟨fun j => a j, rfl⟩
    have hKbox : ∀ b : unionBase k W ψ, IsBoxSum (p ^ n) zB b := isBoxSum_of_gradedPBasis hX hx n
    have hTB : ∀ t ∈ Set.range (fun u => (ψ' u : Ω)), t ^ p ^ n ∈ unionBase k W ψ := by
      rintro _ ⟨u, rfl⟩
      change (ψ' u : Ω) ^ p ^ n ∈ _
      rw [hψ' u]
      exact mem_unionBase ψ u
    have hEK : ∀ e : unionBase k W ψ', ∃ b : unionBase k W ψ, e ^ p ^ n = algebraMap _ _ b :=
      fun e => ⟨⟨_, pow_mem_of_mem_sup hTB
        (T2DominanceAtValue.unionBase_le_sup (pow_pos hp.pos n) hψ' e.2)⟩, Subtype.ext rfl⟩
    obtain ⟨β, hβ⟩ := exists_sum_algebraMap_mul_prod hyE hEK hKbox ⟨e, he⟩
    have h : algebraMap (unionBase k W ψ') Ω
        (∑ a, algebraMap _ _ (β a) * ∏ i, yE i ^ (a i : ℕ)) = e := congrArg Subtype.val hβ
    rw [← h, map_sum]
    refine sum_mem fun a _ => ?_
    rw [map_mul, map_prod]
    refine mul_mem ((le_sup_left : unionBase k W ψ ≤ _) (β a).2) (prod_mem fun i _ => ?_)
    rw [map_pow]
    exact pow_mem ((le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)) _
  · rintro _ ⟨i, rfl⟩
    exact mem_unionBase ψ' _

end RootBase

/-! ### The named hypotheses -/

section Hypotheses

/-- **The values near `θ₀` over the union base** (Volume 9, Corollary 4.2.24 in cut form, in the setting of Target T2). This is a named hypothesis. It is not proved. Let `θ₀` be a coordinate of `L` over the union base `B` of `ψ`, and let the values `w(θ₀ - b)` with `b ∈ B` have no greatest lower bound. Then the value of each nonzero polynomial `G ∈ B[X]` is constant and nonzero near `θ₀`: some `U ≠ 0` and some `a₀ ∈ B` have `w(G(a)) = U` for each `a ∈ B` with `w(θ₀ - a) ≤ w(θ₀ - a₀)`. This is `Singularity.T1CaseOneOddDominant.CutValueConstant` with the union base in the place of `k(z)^h`. The union base is algebraically maximal (`Singularity.T2DefectStep.rootBaseMaximal_holds`). -/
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

/-- **The distance of a component over the union base** (Volume 9, Lemmas A3.15 and A3.16, with Corollary 4.3.11 (1), in the setting of Target T2). This is a named hypothesis. It is not proved. Let `B` be the union base of `ψ`, let `s ∈ L` and `f ∈ B[X]` with `f(θ₀) = ℘(θ) - ℘(s)`, let `y_i ^ (p ^ n) = ψ(g_i)`, and let `K_E = B(y)`. Let `f = F + ℘(∑_a y ^ a R_a)` with `R_a ∈ B[X]` and `F ∈ K_E[X]`. Let `1 < ρ`, and let some `w(F(θ₀) - c)` with `c ∈ K_E` be less than `ρ ^ p`. Then for each component `C_a = y ^ a R_a` with `a ≠ 0`, some `w(C_a(θ₀) - e)` with `e ∈ K_E` is less than `ρ`. This is `Singularity.T1CaseOneOddDominant.RadicalComponentDistance` with the union base in the place of `k(z)^h`. -/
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

/-- **The Taylor weights near `θ₀` over the union base** (Volume 9, Lemma 4.2.26, the lower half, in cut form, in the setting of Target T2). This is a named hypothesis. It is not proved. Let `B` be the union base of `ψ`, let `y_i ^ (p ^ n) = ψ(g_i)` and `K_E = B(y)`. Let `G ∈ K_E[X]` and `e ∈ K_E`. Then some `a₃ ∈ B` has `w(G^[i](θ₀)) w(θ₀ - a₃) ^ i < w(G(θ₀) - e)` for each `1 ≤ i ≤ deg G`. This is `Singularity.T1CaseOneOddDominant.CutTaylorBound` with the union base in the place of `k(z)^h`. -/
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
  have hp : p.Prime := prime_of_isDefectStep hD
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
      (unionBase k W ψ ⊔ adjoin k (Set.range fun i => monomial ψ' (g i))) W.valuation := by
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

/-- **Proposition 5.4.9 from the inputs of Case 1** (Volume 9 of the handbook, in the setting of Target T2). `UnionCutValueConstant p r`, `UnionRadicalComponentDistance p r`, `UnionCutTaylorBound p r`, `Singularity.T2CaseOneRational.UnionFrobeniusDescentRational p r` and `Singularity.T2CaseOneRational.UnionTieRational p r` imply `Singularity.T2Assembly.DefectStep p r`. The proof is `Singularity.T2CaseOneRational.caseOneDichotomy_of_unionCases` and `Singularity.T2DominanceAtValue.defectStep_of_caseOne`. Target T2 is not proved here, because the five hypotheses are not proved here. -/
theorem defectStep_of_caseOne_inputs (hV : UnionCutValueConstant.{u} p r)
    (hA : UnionRadicalComponentDistance.{u} p r) (hT : UnionCutTaylorBound.{u} p r)
    (hD : T2CaseOneRational.UnionFrobeniusDescentRational.{u} p r)
    (hTie : T2CaseOneRational.UnionTieRational.{u} p r) : T2Assembly.DefectStep.{u} p r :=
  T2DominanceAtValue.defectStep_of_caseOne
    (T2CaseOneRational.caseOneDichotomy_of_unionCases
      (unionCaseOneIrrational_of_cutValueConstant hV hA hT)
      (T2CaseOneRational.unionCaseOneRational_of_frobeniusDescent hD hTie))

end Main

end Singularity.T2CaseOneIrrational
