/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1CaseOneIrrational
import Singularity.Valuation.T1CutKernels
import Singularity.Valuation.T1GradedSum
import Singularity.Valuation.T1DominanceInputs

/-!
# The irrational case of Case 1 for Target T1: the representative `f^0`

This file is part of the Lean proof of Target T1 (milestone S10, issue #509). It reduces the hypothesis `Singularity.T1CaseOneIrrational.OddDominantRepresentative` (Volume 9, Theorem 4.4.4 of the handbook, the proof, Case 1, when the distance `λ` is not in `QΓ`) to two named hypotheses: the good centre (Definition 4.3.10 with Corollary 4.3.11 (3)) and the component bound (Corollary 4.3.11 (5)). Then it gives `Singularity.T1CaseOne.CaseOneIrrational` from these two hypotheses.

## The setting

Let `B = k(z)^h` be the henselian monomial base in an algebraically closed field `Ω` of characteristic `p`, let `t = θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. The valuations are multiplicative. In the irrational case, the values `w(θ₀ - b)` with `b ∈ B` have no greatest lower bound in the value group of `Ω`. Then the image `S` of `B` in `Ω` is a cut of distance type, and the cut is tie free (`Singularity.isDistanceCut_of_comap_eq`, `Singularity.isTieFreeCut_of_comap_eq`). Let `s₀ ∈ L` and `g₀ ∈ B[X]` with `g₀(θ₀) = ℘(θ) - ℘(s₀)`, where `℘(X) = X ^ p - X` (Lemmas 4.2.29 and 4.2.19). Let `y_i ^ (p ^ n) = z_i` with `n = deg g₀ + 1`, and let `K_E = B(y)` be the radical base.

## The proof

1. A good centre `a ∈ B` of `g₀` is farther from `θ₀` than some point of `B`, and the nonzero values `w(b_q) * w(θ₀ - a) ^ q` of the Frobenius reduced coefficients `b_q` of `g₀` at `a` are pairwise different (the named hypothesis `GoodCentreExists`). The `p`-th roots of the Taylor coefficients of `g₀` at `a` lie in `K_E`, because `B` has the graded `p`-basis of the monomials in `z`.
2. Lemma A3.6 over `K_E`: `w(℘(θ) - ℘(x) - e) ≥ 1` for each `x ∈ L(y)` and `e ∈ K_E`. It uses the algebraic maximality of `K_E` (Lemma 4.2.30 (1)) and Hensel's lemma in `L(y)`.
3. By step 2, no `g₀ - ℘(r)` with `r ∈ K_E[X]` is a constant. So some reduced coefficient is nonzero (`Singularity.exists_frobeniusReducedCoeff_ne_zero`). Kernel 10 with cut weights (`Singularity.exists_frobeniusReduction_isCutLinearlyDominant`) gives `r ∈ K_E[X]` such that `F = g₀ - ℘(r)` has `M(F) = {1}` in the cut form.
4. Fact (F2) for `F`: `1 < w(F'(θ₀)) w(θ₀ - b)` for each `b ∈ B`. Otherwise take a point `b₁ ∈ B` nearer to `θ₀` than `b` and than the points of the cut form of `M(F) = {1}`. Each term of the Taylor expansion of `F(b₁) - F(θ₀)` at `θ₀` has a value less than `1`. But `F(θ₀) - F(b₁) = ℘(θ) - ℘(s₀ + r(θ₀)) - F(b₁)` with `F(b₁) ∈ K_E`, and step 2 gives a value of at least `1` (`one_lt_endpointWeight_of_cut`).
5. Each coefficient of `r` is a sum `∑_a c_a y ^ a` with `c_a ∈ B` (`Singularity.exists_sum_algebraMap_mul_prod`). So `r = ∑_a y ^ a R_a` with `R_a ∈ B[X]`. Let `f^0 = g₀ - ℘(R_0) ∈ B[X]` and `c = s₀ + R_0(θ₀) ∈ L`. Then `f^0(θ₀) = ℘(θ - c)` and `f^0 = F + ∑_{a ≠ 0} ℘(y ^ a R_a)`.
6. The component bound (the named hypothesis `ComponentDistanceBound`) gives the hypothesis `hCw` of kernel 11 for the components `y ^ a R_a` with `a ≠ 0`. Kernel 11 with cut weights (`Singularity.isCutLinearlyDominant_of_negativeDescent`) gives `M(f^0) = {1}` in the cut form. This is the first alternative `J = 1` of `OddDominantRepresentative` (`Singularity.IsCutLinearlyDominant.exists_oddDominant`).

## Main definitions

* `IsCutGoodCentre p w t f a`: the nonzero values `w(b_q) * w(t - a) ^ q` of the Frobenius reduced coefficients `b_q` of `f` at `a` are pairwise different. This is the condition of Definition 4.3.10 of the handbook.
* `radicalComponent y R a`: the component `y ^ a R_a` of a polynomial over the radical base.
* `GoodCentreExists p r`: Definition 4.3.10 with Corollary 4.3.11 (3). A named hypothesis.
* `ComponentDistanceBound p r`: Corollary 4.3.11 (5). A named hypothesis.

## Main results

* `exists_near_of_forall`: for a cut with no minimum, finitely many properties that hold near `t` hold together at a point nearer to `t` than a given point.
* `one_lt_endpointWeight_of_cut`: fact (F2) in the cut form, from `M(F) = {1}` and `w(F(t) - F(b)) ≥ 1`.
* `frobeniusReducedCoeff_map`, `IsCutGoodCentre.frobeniusReducedCoeff_ne`: the good centre over `Ω` gives the hypothesis `hdist` of kernel 10 over a subfield.
* `exists_isCutLinearlyDominant_of_goodCentre`: steps 1 to 6 for one representative `g₀`.
* `oddDominantRepresentative_of_goodCentreExists`: `GoodCentreExists p r` and `ComponentDistanceBound p r` imply `OddDominantRepresentative p r`.
* `caseOneIrrational_of_goodCentreExists`: they imply `Singularity.T1CaseOne.CaseOneIrrational p r`.
* `localUniformizationDefectOneFinitelyGenerated_of_goodCentreExists`: for a prime `p`, they and `Singularity.T1CaseOne.CaseOneRational p r` give the statement of Target T1.

## What is not proved

* `GoodCentreExists` and `ComponentDistanceBound` are not proved. The file `Singularity/Valuation/T2GoodCentreCut.lean` gives a good centre from the cut form of Corollary 4.2.24 (`Singularity.exists_goodCentre_of_cut`), and the bound `hCw` from the cut form of Lemmas A3.15, A3.16 and 4.2.26 (`Singularity.forall_endpointWeight_pow_le_of_componentDistance_range`). These inputs are not proved here for the base `B`.
* `CaseOneRational` is not proved.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Theorem 4.4.4, the proof, Case 1, Section 4.3 (Lemma 4.3.9, Definition 4.3.10, Proposition 4.3.10, Corollary 4.3.11), Lemmas 4.2.19, 4.2.29 and 4.2.30, and Lemma A3.6.
-/

open Polynomial IntermediateField Finset

namespace Singularity.T1CaseOneOddDominant

open T1DescentAssembly T1DefectStep T1DominanceAtValue T1DominanceOffValue T1CaseOneIrrational

universe u

/-! ### Points near `t` and fact (F2) -/

section Cut

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation L Γ₀}
  {t : L} {S : Set L}

/-- **Finitely many properties near `t`.** Let no value `w (t - b)` with `b ∈ S` be the smallest. If each property `P i` with `i ∈ s` holds at the points `b₁ ∈ S` nearer to `t` than some `a ∈ S`, then for each `b ∈ S` some `b₁ ∈ S` is strictly nearer to `t` than `b`, and all the properties hold at `b₁`. -/
theorem exists_near_of_forall {ι : Type*} (hlt : ∀ b ∈ S, ∃ b' ∈ S, w (t - b') < w (t - b))
    (P : ι → L → Prop) (s : Finset ι)
    (hP : ∀ i ∈ s, ∃ a ∈ S, ∀ b₁ ∈ S, w (t - b₁) ≤ w (t - a) → P i b₁) :
    ∀ b ∈ S, ∃ b₁ ∈ S, w (t - b₁) < w (t - b) ∧ ∀ i ∈ s, P i b₁ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro b hb
    obtain ⟨b', hb', h⟩ := hlt b hb
    exact ⟨b', hb', h, fun i hi => absurd hi (notMem_empty i)⟩
  | insert i s _ ih =>
    intro b hb
    obtain ⟨a, ha, hPa⟩ := hP i (mem_insert_self i s)
    obtain ⟨c, hc, hca, hcb⟩ := exists_mem_le_le w t ha hb
    obtain ⟨b₁, hb₁, hlt₁, hs⟩ := ih (fun j hj => hP j (mem_insert_of_mem hj)) c hc
    refine ⟨b₁, hb₁, hlt₁.trans_le hcb, fun j hj => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact hPa b₁ hb₁ (hlt₁.le.trans hca)
    · exact hs j hj

/-- **Fact (F2) in the cut form.** Let no value `w (t - b)` with `b ∈ S` be the smallest, let `M(F) = {1}` in the cut form, and let `w (F(t) - F(b)) ≥ 1` for each `b ∈ S`. Then `1 < w (F'(t)) * w (t - b)` for each `b ∈ S`. Otherwise, at a point `b₁` near `t` and nearer than `b`, each term `F^[j](t) (b₁ - t) ^ j` of the Taylor expansion has a value less than `1`, so `w (F(t) - F(b₁)) < 1`. -/
theorem one_lt_endpointWeight_of_cut (hlt : ∀ b ∈ S, ∃ b' ∈ S, w (t - b') < w (t - b))
    {F : L[X]} (hF : IsCutLinearlyDominant w t S F)
    (h1 : ∀ b ∈ S, 1 ≤ w (F.eval t - F.eval b)) :
    ∀ b ∈ S, 1 < endpointWeight w t (w (t - b)) F 1 := by
  intro b hb
  obtain ⟨b₁, hb₁, hlt₁, hdom⟩ := exists_near_of_forall hlt
    (fun j b₁ => ∀ b' ∈ S, w ((hasseDeriv j F).eval t) * w (t - b₁) ^ j <
      w ((hasseDeriv 1 F).eval t) * w (t - b') ^ 1) (Icc 2 F.natDegree)
    (fun j hj => hF j (by have := (mem_Icc.1 hj).1; omega) (by have := (mem_Icc.1 hj).1; omega))
    b hb
  by_contra hle
  rw [not_lt, endpointWeight, pow_one] at hle
  have hval : w (F.eval t - F.eval b₁) < 1 := by
    rw [← Valuation.map_neg, neg_sub, eval_sub_eval_eq_sum_hasseDeriv F le_rfl t b₁]
    refine Valuation.map_sum_lt w one_ne_zero fun j hj => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    obtain ⟨hj1, hjN⟩ := mem_Icc.1 hj
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · rw [pow_one]
      by_cases h0 : w ((hasseDeriv 1 F).eval t) = 0
      · rw [h0, zero_mul]
        exact zero_lt_one
      · exact (mul_lt_mul_of_pos_left hlt₁ (zero_lt_iff.2 h0)).trans_le hle
    · exact (hdom j (mem_Icc.2 ⟨hj2, hjN⟩) b hb).trans_le (by rw [pow_one]; exact hle)
  exact absurd (h1 b₁ hb₁) (not_le.2 hval)

end Cut

/-! ### The good centre -/

section GoodCentre

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]

/-- **A good centre in the cut form** (Volume 9, Definition 4.3.10). Let `s` be a family of iterated `p`-th roots of the Taylor coefficients of `f` at `a`, and let `b_q = frobeniusReducedCoeff p f s q` be the Frobenius reduced coefficients for the indices `q` prime to `p`. Then the nonzero values `w (b_q) * w (t - a) ^ q` are pairwise different. In characteristic `p` the roots are unique, so the condition does not depend on `s`. This is the hypothesis `hdist` of kernel 10 (`Singularity.exists_frobeniusReduction_isCutLinearlyDominant`). -/
def IsCutGoodCentre (p : ℕ) (w : Valuation L Γ₀) (t : L) (f : L[X]) (a : L) : Prop :=
  ∀ s : ℕ → ℕ → L, (∀ j ∈ Icc 1 f.natDegree, s j 0 = (hasseDeriv j f).eval a) →
    (∀ j ∈ Icc 1 f.natDegree, ∀ i < j.factorization p, s j (i + 1) ^ p = s j i) →
    ∀ n ∈ (Icc 1 f.natDegree).image (fun j => ordCompl[p] j),
      ∀ n' ∈ (Icc 1 f.natDegree).image (fun j => ordCompl[p] j), n ≠ n' →
        frobeniusReducedCoeff p f s n ≠ 0 → frobeniusReducedCoeff p f s n' ≠ 0 →
          w (frobeniusReducedCoeff p f s n) * w (t - a) ^ n ≠
            w (frobeniusReducedCoeff p f s n') * w (t - a) ^ n'

/-- The Frobenius reduced coefficients commute with a field homomorphism. -/
theorem frobeniusReducedCoeff_map {K : Type*} [Field K] (p : ℕ) (φ : K →+* L) (f : K[X])
    (s : ℕ → ℕ → K) (n : ℕ) :
    frobeniusReducedCoeff p (f.map φ) (fun j i => φ (s j i)) n =
      φ (frobeniusReducedCoeff p f s n) := by
  simp only [frobeniusReducedCoeff, natDegree_map, map_sum]

/-- **The hypothesis `hdist` of kernel 10 from a good centre.** Let `K ⊆ L` and `f ∈ K[X]`, and let the image of `a ∈ K` be a good centre of the image of `f` in `L[X]`. Then for each family `s` of iterated `p`-th roots in `K` of the Taylor coefficients of `f` at `a`, the nonzero values `w (b_q) * w (t - a) ^ q` are pairwise different. -/
theorem IsCutGoodCentre.frobeniusReducedCoeff_ne {K : Type*} [Field K] [Algebra K L] {p : ℕ}
    {w : Valuation L Γ₀} {t : L} {f : K[X]} {a : K}
    (h : IsCutGoodCentre p w t (f.map (algebraMap K L)) (algebraMap K L a)) (s : ℕ → ℕ → K)
    (hs0 : ∀ j ∈ Icc 1 f.natDegree, s j 0 = (hasseDeriv j f).eval a)
    (hs : ∀ j ∈ Icc 1 f.natDegree, ∀ i < j.factorization p, s j (i + 1) ^ p = s j i) :
    ∀ n ∈ (Icc 1 f.natDegree).image (fun j => ordCompl[p] j),
      ∀ n' ∈ (Icc 1 f.natDegree).image (fun j => ordCompl[p] j), n ≠ n' →
        frobeniusReducedCoeff p f s n ≠ 0 → frobeniusReducedCoeff p f s n' ≠ 0 →
          w (algebraMap K L (frobeniusReducedCoeff p f s n)) * w (t - algebraMap K L a) ^ n ≠
            w (algebraMap K L (frobeniusReducedCoeff p f s n')) *
              w (t - algebraMap K L a) ^ n' := by
  intro n hn n' hn' hnn' h0 h0'
  have hs0' : ∀ j ∈ Icc 1 (f.map (algebraMap K L)).natDegree,
      (fun j i => algebraMap K L (s j i)) j 0 =
        (hasseDeriv j (f.map (algebraMap K L))).eval (algebraMap K L a) := by
    intro j hj
    rw [natDegree_map] at hj
    show algebraMap K L (s j 0) = _
    rw [hasseDeriv_map, eval_map, eval₂_hom, hs0 j hj]
  have hs' : ∀ j ∈ Icc 1 (f.map (algebraMap K L)).natDegree, ∀ i < j.factorization p,
      (fun j i => algebraMap K L (s j i)) j (i + 1) ^ p =
        (fun j i => algebraMap K L (s j i)) j i := by
    intro j hj i hi
    rw [natDegree_map] at hj
    simp only [← map_pow, hs j hj i hi]
  have hne : ∀ m, frobeniusReducedCoeff p f s m ≠ 0 →
      frobeniusReducedCoeff p (f.map (algebraMap K L)) (fun j i => algebraMap K L (s j i)) m ≠
        0 := fun m hm => by
    rw [frobeniusReducedCoeff_map, ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]
    exact hm
  have h' := h _ hs0' hs' n (by rwa [natDegree_map]) n' (by rwa [natDegree_map]) hnn'
    (hne n h0) (hne n' h0')
  rwa [frobeniusReducedCoeff_map, frobeniusReducedCoeff_map] at h'

end GoodCentre

/-! ### The components over the radical base -/

/-- **The component `y ^ a R_a`.** For a family `y` in `Ω` and polynomials `R_a ∈ B[X]` indexed by the exponents `a`, this is the polynomial `y ^ a R_a ∈ Ω[X]`. -/
noncomputable def radicalComponent {B Ω : Type*} [CommRing B] [CommRing Ω] [Algebra B Ω]
    {r q : ℕ} (y : Fin r → Ω) (R : (Fin r → Fin q) → B[X]) (a : Fin r → Fin q) : Polynomial Ω :=
  C (∏ l, y l ^ (a l : ℕ)) * (R a).map (algebraMap B Ω)

/-! ### The named hypotheses -/

section Hypotheses

/-- **The good centre** (Volume 9, Definition 4.3.10 with Corollary 4.3.11 (3)). This is a named hypothesis. It is not proved. In the irrational case, let `s ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)`. Then some `a ∈ B` is a good centre of `g` in the cut form (`IsCutGoodCentre`), and some `c ∈ B` is nearer to `θ₀` than `a`. -/
def GoodCentreExists (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        (∀ ℓ : W.ValueGroup,
          ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) ℓ) →
        ∀ s ∈ L, ∀ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
          aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s) →
            ∃ a : henselization W.valuation (adjoin k (Set.range z)),
              (∃ c : henselization W.valuation (adjoin k (Set.range z)),
                W.valuation (θ₀ - algebraMap _ Ω c) < W.valuation (θ₀ - algebraMap _ Ω a)) ∧
              IsCutGoodCentre p W.valuation θ₀ (g.map (algebraMap _ Ω)) (algebraMap _ Ω a)

/-- **The component bound** (Volume 9, Corollary 4.3.11 (5)). This is a named hypothesis. It is not proved. In the irrational case, let `s ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)`, and let `y_i ^ (p ^ n) = z_i`. Let `g = F + ℘(∑_a y ^ a R_a)` with `R_a ∈ B[X]` and `F ∈ Ω[X]`, let `M(F) = {1}` in the cut form, and let `1 < w(F'(θ₀)) w(θ₀ - b)` for each `b ∈ B`. Then each component `C_a = y ^ a R_a` with `a ≠ 0` has the bound `hCw` of kernel 11 (`Singularity.isCutLinearlyDominant_of_negativeDescent`): for each `j ≥ 1` and each `b ∈ B` some `b₁ ∈ B` has `(w(C_a^[j](θ₀)) w(θ₀ - b₁) ^ j) ^ p ≤ w(F'(θ₀)) w(θ₀ - b)`. -/
def ComponentDistanceBound (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        (∀ ℓ : W.ValueGroup,
          ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) ℓ) →
        ∀ s ∈ L, ∀ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
          aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s) →
          ∀ (n : ℕ) (y : Fin r → Ω), (∀ i, y i ^ p ^ n = z i) →
          ∀ (R : (Fin r → Fin (p ^ n)) →
              (henselization W.valuation (adjoin k (Set.range z)))[X]) (F : Polynomial Ω),
            g.map (algebraMap _ Ω) =
              F + ((∑ a, radicalComponent y R a) ^ p - ∑ a, radicalComponent y R a) →
            IsCutLinearlyDominant W.valuation θ₀
              (Set.range (algebraMap (henselization W.valuation (adjoin k (Set.range z))) Ω)) F →
            (∀ b ∈ Set.range (algebraMap (henselization W.valuation (adjoin k (Set.range z))) Ω),
              1 < endpointWeight W.valuation θ₀ (W.valuation (θ₀ - b)) F 1) →
            ∀ a : Fin r → Fin (p ^ n), (∃ l, (a l : ℕ) ≠ 0) → ∀ j, 1 ≤ j →
              ∀ b ∈ Set.range (algebraMap (henselization W.valuation (adjoin k (Set.range z))) Ω),
                ∃ b₁ ∈ Set.range
                    (algebraMap (henselization W.valuation (adjoin k (Set.range z))) Ω),
                  endpointWeight W.valuation θ₀ (W.valuation (θ₀ - b₁)) (radicalComponent y R a)
                      j ^ p ≤
                    endpointWeight W.valuation θ₀ (W.valuation (θ₀ - b)) F 1

end Hypotheses

/-! ### The representative `f^0` -/

section Core

set_option maxHeartbeats 1600000 in
/-- **Steps 1 to 6 for one representative.** Let `θ₀` be a coordinate of `L` over `B = k(z)^h`, let `L(θ)/L` be a defect step, and let `g₀(θ₀) = ℘(θ) - ℘(s₀)` with `s₀ ∈ L` and `g₀ ∈ B[X]`. Let the cut of `B` be of distance type and tie free, let `g₀` have a good centre in `B`, and let the component bound hold for `g₀`. Then there are `c ∈ L` and `f^0 ∈ B[X]` with `f^0(θ₀) = ℘(θ - c)` and `M(f^0) = {1}` in the cut form. -/
theorem exists_isCutLinearlyDominant_of_goodCentre {k Ω : Type*} [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {W : ValuationSubring Ω} {r : ℕ} {z : Fin r → Ω} {L B : IntermediateField k Ω} {θ₀ θ : Ω}
    (hBdef : henselization W.valuation (adjoin k (Set.range z)) = B)
    (hz : HasFreeValues W z) (hC : IsCoordinate k W z L θ₀) (hD : IsDefectStep p k W L θ)
    (h1 : ∀ b ∈ B, b ≠ 0 → ∃ m : Fin r → ℤ, W.valuation b = W.valuation (laurentMonomial z m))
    (h5 : ∀ (n : ℕ) (y : Fin r → Ω), (∀ i, y i ^ p ^ n = z i) →
      IsAlgebraicallyMaximalIn (B ⊔ adjoin k (Set.range y) : IntermediateField k Ω) W.valuation)
    {s₀ : Ω} (hs₀ : s₀ ∈ L) {g₀ : B[X]} (hg₀ : aeval θ₀ g₀ = (θ ^ p - θ) - (s₀ ^ p - s₀))
    (hcut : IsDistanceCut W.valuation θ₀ (Set.range (algebraMap B Ω)))
    (htf : IsTieFreeCut W.valuation θ₀ (Set.range (algebraMap B Ω)))
    (hgood : ∃ a : B, (∃ c : B, W.valuation (θ₀ - algebraMap B Ω c) <
        W.valuation (θ₀ - algebraMap B Ω a)) ∧
      IsCutGoodCentre p W.valuation θ₀ (g₀.map (algebraMap B Ω)) (algebraMap B Ω a))
    (hcomp : ∀ (n : ℕ) (y : Fin r → Ω), (∀ i, y i ^ p ^ n = z i) →
      ∀ (R : (Fin r → Fin (p ^ n)) → B[X]) (F : Polynomial Ω),
        g₀.map (algebraMap B Ω) =
          F + ((∑ a, radicalComponent y R a) ^ p - ∑ a, radicalComponent y R a) →
        IsCutLinearlyDominant W.valuation θ₀ (Set.range (algebraMap B Ω)) F →
        (∀ b ∈ Set.range (algebraMap B Ω),
          1 < endpointWeight W.valuation θ₀ (W.valuation (θ₀ - b)) F 1) →
        ∀ a : Fin r → Fin (p ^ n), (∃ l, (a l : ℕ) ≠ 0) → ∀ j, 1 ≤ j →
          ∀ b ∈ Set.range (algebraMap B Ω), ∃ b₁ ∈ Set.range (algebraMap B Ω),
            endpointWeight W.valuation θ₀ (W.valuation (θ₀ - b₁)) (radicalComponent y R a)
                j ^ p ≤
              endpointWeight W.valuation θ₀ (W.valuation (θ₀ - b)) F 1) :
    ∃ c ∈ L, ∃ g : B[X], aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧
      IsCutLinearlyDominant W.valuation θ₀ (Set.range (algebraMap B Ω))
        (g.map (algebraMap B Ω)) := by
  classical
  -- The characteristic.
  have hp : p.Prime := Fact.out
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime hp
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have hz0 : ∀ i, z i ≠ 0 := fun i => hC.algebraicIndependent.ne_zero (some i)
  -- The base, the coordinate and the defect step.
  have hBL : B ≤ L := hBdef ▸ base_le_of_isCoordinate hC
  have hzB : ∀ i, z i ∈ B := fun i => hBdef ▸ mem_base i
  have hvalθ := value_of_isDefectStep hC hD
  have hresθ := residue_of_isDefectStep hC hD
  rw [hBdef] at hvalθ hresθ
  have hθ₀L : θ₀ ∈ L := hC.mem
  have hzL : θ ^ p - θ ∈ L := hD.artinSchreier
  -- The roots.
  set n := g₀.natDegree + 1 with hn
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (z i) (pow_pos hp.pos n)
  -- The fields.
  obtain ⟨Lθ, hLθ⟩ : ∃ Lθ : IntermediateField k Ω, L ⊔ adjoin k {θ} = Lθ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField k Ω, Lθ ⊔ adjoin k (Set.range y) = F := ⟨_, rfl⟩
  obtain ⟨KE, hKE⟩ : ∃ KE : IntermediateField k Ω, B ⊔ adjoin k (Set.range y) = KE := ⟨_, rfl⟩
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
  let zB : Fin r → B := fun i => ⟨z i, hzB i⟩
  let yE : Fin r → KE := fun i => ⟨y i, hyKE i⟩
  have hyE : ∀ i, yE i ^ p ^ n = algebraMap B KE (zB i) := fun i => Subtype.ext (hy i)
  -- The graded `p`-basis of `B` and the roots in `K_E`.
  let v := W.valuation.comap (algebraMap B Ω)
  have hvB : ∀ a b : B, v a ≤ v b ↔
      W.valuation (algebraMap B Ω a) ≤ W.valuation (algebraMap B Ω b) := fun _ _ => Iff.rfl
  have hB : GradedPBasis v p fun a : Fin r → Fin p => ∏ i, zB i ^ (a i : ℕ) :=
    gradedPBasis_henselization hBdef hz hz0
      (hC.algebraicIndependent.comp _ (Option.some_injective _)) h1 (fun _ => rfl) v hvB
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
  -- The values and the residues of `F`.
  have hLθval : ∀ c ∈ Lθ, c ≠ 0 → ∃ m, W.valuation c = W.valuation (laurentMonomial z m) := by
    intro c hc hc0
    obtain ⟨b, hb, hcb⟩ := hvalθ c (hLθ ▸ hc) hc0
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hcb
      exact hc0 hcb
    obtain ⟨m, hm⟩ := h1 b hb hb0
    exact ⟨m, hcb.trans hm⟩
  have hFpow : ∀ e ∈ F, e ^ p ^ n ∈ Lθ := fun e he =>
    pow_mem_of_mem_sup (by rintro _ ⟨i, rfl⟩; rw [hy i]; exact hBLθ (hzB i)) (hF ▸ he)
  have hvalF : ∀ e ∈ F, e ≠ 0 → ∃ m, W.valuation e = W.valuation (laurentMonomial y m) :=
    fun e he he0 => exists_valuation_eq_of_pow_mem hp.ne_zero hy hLθval (hFpow e he) he0
  have hlmKE : ∀ m, laurentMonomial y m ∈ KE := fun m =>
    prod_mem fun i _ => zpow_mem (hyKE i) _
  have hvalF' : ∀ u ∈ F, u ≠ 0 → ∃ c ∈ KE, W.valuation u = W.valuation c := fun u hu hu0 => by
    obtain ⟨m, hm⟩ := hvalF u hu hu0
    exact ⟨_, hlmKE m, hm⟩
  have hresF : ∀ u ∈ F, W.valuation u = 1 → ∃ d ∈ KE, W.valuation (u - d) < 1 :=
    fun u hu hu1 => exists_valuation_sub_lt_one_of_pow_mem (S := Lθ) (B := B) (E := KE)
      (fun c hc hc1 => hresθ c (hLθ ▸ hc) hc1)
      (fun b hb => by
        obtain ⟨d, hd⟩ := hroot ⟨b, hb⟩
        exact ⟨d, d.2, congrArg Subtype.val hd⟩)
      (hFpow u hu) hu1
  -- Lemma 4.2.30 (1) and Lemma A3.6 over `K_E` (step 2).
  have hmax : IsAlgebraicallyMaximalIn KE W.valuation := by
    have h := h5 n y hy
    rw [hKE] at h
    exact h
  have hLEF : L ⊔ adjoin k (Set.range y) ≤ F := hF ▸ sup_le_sup_right hLLθ _
  have hθLE : θ ∉ L ⊔ adjoin k (Set.range y) := fun h =>
    hD.not_mem (mem_of_mem_sup_of_artinSchreier (n := n)
      (by rintro _ ⟨i, rfl⟩; rw [hy i]; exact hBL (hzB i)) hzL h)
  have h5' : ∀ e ∈ KE, ∀ x ∈ L ⊔ adjoin k (Set.range y), θ ^ p - θ ≠ e + (x ^ p - x) :=
    fun e he x hx => artinSchreier_ne_of_isAlgebraicallyMaximalIn hmax hKEP hLEF
      (hLθF hθLθ) hθLE hvalF' hresF he hx
  have hT' : ∀ t ∈ Set.range y, IsIntegral L t := by
    rintro _ ⟨i, rfl⟩
    refine IsIntegral.of_pow (pow_pos hp.pos n) ?_
    rw [hy i]
    exact isIntegral_algebraMap (x := (⟨z i, hBL (hzB i)⟩ : L))
  have hA : ∀ x ∈ L ⊔ adjoin k (Set.range y), ∀ e ∈ KE,
      1 ≤ W.valuation ((θ ^ p - θ) - (x ^ p - x) - e) := fun x hx e he =>
    one_le_valuation_of_not_mem_add (isHenselianIn_of_isCoordinate hC) hT' hKEP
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
    calc g₀.natDegree < n + 1 := by omega
      _ < p ^ (n + 1) := Nat.lt_pow_self hp.one_lt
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
      R = fun a => ∑ j ∈ q.support, monomial j (β (q.coeff j) a) := ⟨_, rfl⟩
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
  have hCw := hcomp n y hy R FΩ hdec hFdom hN
  obtain ⟨hdom, -⟩ := isCutLinearlyDominant_of_negativeDescent hcut.nonempty htf hf₀ hFdom hN
    fun a ha => hCw a (hDa a ha)
  exact ⟨_, hcL, _, hf0, hdom⟩

end Core

/-! ### The reduction of the irrational case -/

/-- **An odd dominant representative from a good centre** (Volume 9, Theorem 4.4.4, the proof, Case 1, for `λ ∉ QΓ`). `GoodCentreExists p r` and `ComponentDistanceBound p r` imply `Singularity.T1CaseOneIrrational.OddDominantRepresentative p r`, with the first alternative `J = 1`. The other inputs are proved: the representative `g₀` (`Singularity.T1DominanceInputs.polynomialRepresentative_holds`), the values of `B` (`Singularity.T1DominanceInputs.baseValues_holds`), the algebraic maximality of `K_E` (`Singularity.T1DominanceInputs.rootFieldMaximal_holds`), and the cut of distance type, tie free (`Singularity.isDistanceCut_of_comap_eq`, `Singularity.isTieFreeCut_of_comap_eq`). -/
theorem oddDominantRepresentative_of_goodCentreExists {p r : ℕ}
    (hG : GoodCentreExists.{u} p r) (hB : ComponentDistanceBound.{u} p r) :
    OddDominantRepresentative.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD hirr
  have : Fact p.Prime := ⟨prime_of_isDefectStep hD⟩
  obtain ⟨s₀, hs₀, g₀, hg₀⟩ :=
    T1DominanceInputs.polynomialRepresentative_holds p r k K Ω V W hS z L θ₀ θ hz hC hD
  obtain ⟨c, hc, g, hg, hdom⟩ := exists_isCutLinearlyDominant_of_goodCentre rfl hz hC hD
    (T1DominanceInputs.baseValues_holds p r k K Ω V W hS z L θ₀ θ hz hC hD)
    (T1DominanceInputs.rootFieldMaximal_holds p r k K Ω V W hS z L θ₀ θ hz hC hD) hs₀ hg₀
    (isDistanceCut_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq hirr)
    (isTieFreeCut_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq hirr)
    (hG k K Ω V W hS z L θ₀ θ hz hC hD hirr s₀ hs₀ g₀ hg₀)
    (hB k K Ω V W hS z L θ₀ θ hz hC hD hirr s₀ hs₀ g₀ hg₀)
  obtain ⟨J, hJ, hJ0, hdomJ, hJ1⟩ := hdom.exists_oddDominant
  exact ⟨c, hc, g, hg, J, hJ, hJ0, hdomJ, Or.inl hJ1⟩

/-- **The irrational case from a good centre.** `GoodCentreExists p r` and `ComponentDistanceBound p r` imply `Singularity.T1CaseOne.CaseOneIrrational p r`. -/
theorem caseOneIrrational_of_goodCentreExists {p r : ℕ} (hG : GoodCentreExists.{u} p r)
    (hB : ComponentDistanceBound.{u} p r) : T1CaseOne.CaseOneIrrational.{u} p r :=
  caseOneIrrational_of_oddDominantRepresentative
    (oddDominantRepresentative_of_goodCentreExists hG hB)

/-- **Target T1 from a good centre.** For a prime `p`, the hypotheses `GoodCentreExists p r`, `ComponentDistanceBound p r` and `Singularity.T1CaseOne.CaseOneRational p r` give the statement of Target T1 for the rational rank `r` (`Singularity.LocalUniformizationDefectOneFinitelyGenerated`). This is not a proof of Target T1, because the three hypotheses are not proved. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_goodCentreExists (p r : ℕ)
    [Fact p.Prime] (hG : GoodCentreExists.{u} p r) (hB : ComponentDistanceBound.{u} p r)
    (hR : T1CaseOne.CaseOneRational.{u} p r) :
    LocalUniformizationDefectOneFinitelyGenerated.{u} p r :=
  localUniformizationDefectOneFinitelyGenerated_of_oddDominantRepresentative p r
    (oddDominantRepresentative_of_goodCentreExists hG hB) hR

end Singularity.T1CaseOneOddDominant
