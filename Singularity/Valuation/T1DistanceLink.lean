/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DistanceDominantIndex
import Singularity.Valuation.TranscendentalDistance

/-!
# The distance formula gives hypotheses of the dominant index theorem

This file is part of the Lean proof of Target T1 (milestone S10). It connects Level 1 of the Lean plan (`Singularity.Valuation.TranscendentalDistance`, Lemmas A3.1 and A3.2) to Level 2b (`Singularity.Valuation.T1DistanceFrobenius`, `Singularity.Valuation.T1DistanceZero` and `Singularity.Valuation.T1DistanceDominantIndex`, kernels 10, 12 and 13). Level 2b takes some facts of Level 1 as hypotheses. This file proves three of them from the Level 1 results, with the approximation type `Singularity.IsTranscendentalPseudoLimit` as the hypothesis.

## The setting

Let `W` be a valuation subring of a field `F` that contains `K`, and let `t ∈ F` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type. The endpoint `ℓ` of Level 2b is a lower bound of the values `w (t - a)` with `a ∈ K` (`hℓ`). In additive notation this says that the distance `λ` of `t` from `K` is at least the additive endpoint. If `ℓ` is the infimum, it is the endpoint of the handbook. The weights of Level 2b are computed with the valuation `W.valuation`, so the value group with zero is `W.ValueGroup`.

## Main results

* `Singularity.exists_pow_of_top_of_lt`: a combinatorial step. If all weights are at most `1`, the weight of `J ≥ 2` is `1`, and the weight of `J` is smaller than the weight of each `1 ≤ i < J` with `p ∤ C(J, i)`, then `J = p ^ (b + 1)`.
* `Singularity.IsTranscendentalPseudoLimit.endpointWeight_lt_of_not_dvd_choose`: Lemma A3.2 for the weights of Level 2b. If `i < j`, `p ∤ C(j, i)` and `f_j ≠ 0`, the weight of `j` is smaller than the weight of `i`.
* `Singularity.IsTranscendentalPseudoLimit.exists_pow_of_top`: a top dominant index `J ≥ 2` of a polynomial over `K` with distance `0` is a power of `p`. This is the field `exists_pow_of_top` of `Singularity.ZeroDistanceData` (Lemma 4.2.27 of the handbook).
* `Singularity.ZeroDistanceData.of_transcendental` and `Singularity.ZeroDistanceData.of_transcendental_map`: the hypotheses of the zero distance case without the field `exists_pow_of_top`.
* `Singularity.exists_isLinearlyDominant_of_zeroDistance_of_transcendental`: kernel 12 without the hypothesis `exists_pow_of_top`.
* `Singularity.exists_dominantIndex_one_of_descent_of_transcendental`: kernel 13 without the hypothesis `exists_pow_of_top`.
* `Singularity.IsTranscendentalPseudoLimit.endpointWeight_pow_le_of_cut`: the bound `hCw` on the weights of a component, from Lemma A3.1 and a lower bound of the distance of the component.
* `Singularity.exists_dominantIndex_one_of_descent_of_cut`: kernel 13 without `exists_pow_of_top` and with `hCw` replaced by that lower bound.
* `Singularity.IsTranscendentalPseudoLimit.eventually_frobeniusReducedCoeff_ne`: the hypothesis `hdist` of kernel 10 holds at the centre `c n` for each large `n`.
* `Singularity.IsTranscendentalPseudoLimit.eventually_exists_frobeniusReducedCoeff_ne_zero`: if some centre has a nonzero reduced coefficient, then the centre `c n` has one for each large `n`.
* `Singularity.IsTranscendentalPseudoLimit.exists_frobeniusReduction`: kernel 10 without the hypothesis `hdist`. There are a centre `a ∈ K` and `r ∈ K[X]` such that `f - (r ^ p - r)` has `M = {1}`.

## The proof

For `exists_pow_of_top`: if `J` is not a power of `p`, then `J = p ^ e q` with `p ∤ q` and `q > 1`, and `p ∤ C(J, p ^ e)` by the theorem of Lucas (`Singularity.exists_pow_lt_not_dvd_choose`). Lemma A3.2 (`Singularity.IsTranscendentalPseudoLimit.exists_valuation_hasseDeriv_mul_pow_lt`) gives `a₀ ∈ K` with `β_J * w (t - a₀) ^ (J - p ^ e) < β_{p ^ e}`. Since `ℓ ≤ w (t - a₀)`, the weight of `J` is smaller than the weight of `p ^ e`, which is at most `1`. This contradicts the weight `1` of `J`.

For `hCw`: the distance of `C(t)` is at least `μ' / p` in additive notation. In cut form, for each `r` with `m < r ^ p` some `b ∈ K` has `w (C(t) - b) < r`, where `m` is the weight of the index `1` of `F`. Lemma A3.1 (`Singularity.IsTranscendentalPseudoLimit.exists_taylorMax_lt`) bounds each weight of `C` by the distance of `C(t)`. So the `p`-th power of each weight is at most `m`.

For `hdist`: let `b_q(a)` be the reduced coefficient of the exponent `q` at the centre `a`. With `E = deg f`, the Frobenius identity gives `b_q(a) ^ (p ^ E) = G_q(a)` for the polynomial `G_q = ∑_k (f_k) ^ (p ^ (E - v_p(k)))` over `K` (`Singularity.frobeniusReducedCoeff_pow_eq`). This is Section 13 of the proof of A3. The transcendental type makes the values `w (G_q(c n))` constant from some index on, so the values `w (b_q(c n))` are constant from some index on. Two lines `B γ ^ q` and `B' γ ^ q'` with `q ≠ q'` cross at most once (`Singularity.mul_pow_ne_mul_pow_of_eq`), and the values `w (t - c n)` decrease strictly. So for each large `n` the nonzero values `w (b_q(c n)) w (t - c n) ^ q` are pairwise different.

## Hypotheses that the file does not prove

* `hℓ`: the endpoint `ℓ` is at most each value `w (t - a)`. This is the definition of the endpoint as an infimum. The existence of the infimum in the rank one value group is not proved here.
* `hRep`: each representative is the image of a polynomial over `K`. In Target T1 the representatives are polynomials over `K` by definition (Theorem A3). Lemma A3.2 is a statement about polynomials over `K`, because its proof uses that the distance of `f_i(t)` from `K` is not attained. So this hypothesis cannot be removed.
* The other fields of `Singularity.ZeroDistanceData`: `not_forall_lt_one` (Level 1 with Hensel's lemma, Level 3), `peel_mem` (the definition of a representative) and `exists_valuation_eq_pow_of_top` (the Hahn representative, Level 3).
* `hcut`: the distance of each component `C_a(t)` from `K_E` is at least `μ' / p`. This is Lemmas A3.15 and A3.16 of the proof of T1. Their proofs use the Artin-Schreier endpoint over `K_E` (Level 0) and the decomposition of `K_E` into value cosets, which needs the Hahn representative (Level 3). Lemma A3.1 alone does not give a lower bound of a distance, so `hCw` does not follow from Level 1 alone.
* `hne` of kernel 10: some centre has a nonzero reduced coefficient. In the proof of T1 this follows from Lemma A3.6, because a constant representative gives an Artin-Schreier generator in `K_E`. That needs Hensel's lemma (Level 3).
* `hm`, `htie` and the existence of `F`, `S` and `C_a` in kernel 13 (Levels 2a and 3).
* The approximation type itself (Lemma A2) is a hypothesis of Level 1.

Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Lemma 4.2.27, Definition 4.3.10 and Theorem 4.4.4.
* E. Lucas, "Théorie des fonctions numériques simplement périodiques", Amer. J. Math. 1 (1878), for the congruence of binomial coefficients.
-/

open Finset Polynomial

namespace Singularity

section Top

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation L Γ₀)

/-- **A top index is a power of `p`.** Let `J ≥ 2`, let all weights of `f` be at most `1`, and let the weight of `J` be `1`. Assume that the weight of `J` is smaller than the weight of each index `1 ≤ i < J` with `p ∤ C(J, i)`. Then `J = p ^ (b + 1)` for some `b`. -/
theorem exists_pow_of_top_of_lt {p : ℕ} (hp : p.Prime) {t : L} {ℓ : Γ₀} {f : L[X]} {J : ℕ}
    (hJ : 2 ≤ J) (hf : ∀ j, 1 ≤ j → endpointWeight w t ℓ f j ≤ 1)
    (hJ1 : endpointWeight w t ℓ f J = 1)
    (hlt : ∀ i, 1 ≤ i → i < J → ¬ p ∣ J.choose i →
      endpointWeight w t ℓ f J < endpointWeight w t ℓ f i) :
    ∃ b, J = p ^ (b + 1) := by
  by_cases hpow : ∃ a, J = p ^ a
  · obtain ⟨a, rfl⟩ := hpow
    cases a with
    | zero => rw [pow_zero] at hJ; omega
    | succ b => exact ⟨b, rfl⟩
  · obtain ⟨e, he, hd⟩ := exists_pow_lt_not_dvd_choose hp (by omega) hpow
    have h1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
    have h := hlt (p ^ e) h1 he hd
    rw [hJ1] at h
    exact (lt_irrefl 1 (h.trans_le (hf _ h1))).elim

end Top

section Lucas

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : ValuationSubring F} {t : F}
  {ℓ : W.ValueGroup}

/-- The weight of a polynomial over `K` at `t` is `w(f_j(t)) * ℓ ^ j`. -/
theorem endpointWeight_map_algebraMap (g : K[X]) (j : ℕ) :
    endpointWeight W.valuation t ℓ (g.map (algebraMap K F)) j =
      W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ j := by
  rw [endpointWeight, hasseDeriv_map, eval_map_algebraMap]

namespace IsTranscendentalPseudoLimit

variable {c : ℕ → K} (hT : IsTranscendentalPseudoLimit W c t)
include hT

/-- **Lemma A3.2 for the endpoint weights.** Let `K` have characteristic `p`, let `ℓ ≠ 0` be at most each value `w (t - a)` with `a ∈ K`, let `i < j` with `p ∤ C(j, i)`, and let `f_j ≠ 0`. Then the weight of `j` is smaller than the weight of `i`. In additive notation, `β_i + iλ < β_j + jλ`. -/
theorem endpointWeight_lt_of_not_dvd_choose {p : ℕ} [CharP K p] (hp : p.Prime) (hℓ0 : ℓ ≠ 0)
    (hℓ : ∀ a : K, ℓ ≤ W.valuation (t - algebraMap K F a)) (g : K[X]) {i j : ℕ} (hij : i < j)
    (hd : ¬ p ∣ j.choose i) (hj : hasseDeriv j g ≠ 0) :
    endpointWeight W.valuation t ℓ (g.map (algebraMap K F)) j <
      endpointWeight W.valuation t ℓ (g.map (algebraMap K F)) i := by
  obtain ⟨a₀, ha₀⟩ := hT.exists_valuation_hasseDeriv_mul_pow_lt hp g hij hd hj
  rw [endpointWeight_map_algebraMap, endpointWeight_map_algebraMap]
  have h1 : W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ (j - i) <
      W.valuation (aeval t (hasseDeriv i g)) :=
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le (hℓ a₀) _) _) ha₀
  calc W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ j
      = W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ (j - i) * ℓ ^ i := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]
    _ < W.valuation (aeval t (hasseDeriv i g)) * ℓ ^ i :=
        mul_lt_mul_of_pos_right h1 (zero_lt_iff.mpr (pow_ne_zero _ hℓ0))

/-- **A top dominant index is a power of `p`** (Lemma 4.2.27 of the handbook). Let `K` have characteristic `p`, and let `ℓ ≠ 0` be at most each value `w (t - a)` with `a ∈ K`. Let `g` be a polynomial over `K` whose weights at `t` are at most `1`, and let the weight of an index `J ≥ 2` be `1`. Then `J = p ^ (b + 1)` for some `b`. This is the field `exists_pow_of_top` of `Singularity.ZeroDistanceData` for a polynomial over `K`. The hypothesis that the weights after `J` are smaller than `1` is not necessary. -/
theorem exists_pow_of_top {p : ℕ} [CharP K p] (hp : p.Prime) (hℓ0 : ℓ ≠ 0)
    (hℓ : ∀ a : K, ℓ ≤ W.valuation (t - algebraMap K F a)) (g : K[X]) {J : ℕ} (hJ : 2 ≤ J)
    (hf : ∀ j, 1 ≤ j → endpointWeight W.valuation t ℓ (g.map (algebraMap K F)) j ≤ 1)
    (hJ1 : endpointWeight W.valuation t ℓ (g.map (algebraMap K F)) J = 1) :
    ∃ b, J = p ^ (b + 1) := by
  refine exists_pow_of_top_of_lt W.valuation hp hJ hf hJ1 fun i _ hiJ hd => ?_
  refine hT.endpointWeight_lt_of_not_dvd_choose hp hℓ0 hℓ g hiJ hd fun h0 => ?_
  rw [endpointWeight_map_algebraMap, h0, map_zero, map_zero, zero_mul] at hJ1
  exact zero_ne_one hJ1

/-- **The bound on the weights of a component (`hCw`).** Let `ℓ` be at most each value `w (t - a)` with `a ∈ K`, let `g` be a polynomial over `K`, and let `n ≠ 0`. Assume that for each `r` with `m < r ^ n` some `b ∈ K` has `w (g(t) - b) < r`. In additive notation, the distance of `g(t)` from `K` is at least `μ / n`, where `μ` corresponds to `m`. Then the `n`-th power of each weight of `g` with an index `i ≥ 1` is at most `m`.

The proof uses Lemma A3.1: each weight is at most the distance of `g(t)` in additive notation. -/
theorem endpointWeight_pow_le_of_cut (hℓ : ∀ a : K, ℓ ≤ W.valuation (t - algebraMap K F a))
    (g : K[X]) {m : W.ValueGroup} {n : ℕ} (hn : n ≠ 0)
    (hcut : ∀ r : W.ValueGroup, m < r ^ n →
      ∃ b : K, W.valuation (aeval t g - algebraMap K F b) < r) {i : ℕ} (hi : 1 ≤ i) :
    endpointWeight W.valuation t ℓ (g.map (algebraMap K F)) i ^ n ≤ m := by
  rw [endpointWeight_map_algebraMap]
  set x := W.valuation (aeval t (hasseDeriv i g)) * ℓ ^ i with hx
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb⟩ := hcut x hlt
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at hlt
    exact absurd hlt (not_lt.mpr zero_le)
  have hgi : hasseDeriv i g ≠ 0 := by
    intro h
    apply hx0
    rw [hx, h, map_zero, map_zero, zero_mul]
  have hid : i ≤ g.natDegree := by
    by_contra h
    exact hgi (hasseDeriv_eq_zero_of_lt_natDegree g i (not_le.mp h))
  obtain ⟨a, ha⟩ := hT.exists_taylorMax_lt g (by omega) b
  have h1 : x ≤ taylorMax W t g (W.valuation (t - algebraMap K F a)) :=
    (mul_le_mul_right (pow_le_pow_left₀ zero_le (hℓ a) i) _).trans
      (le_taylorMax g _ (mem_Icc.mpr ⟨hi, hid⟩))
  exact lt_irrefl x (h1.trans_lt (ha.trans hb))

end IsTranscendentalPseudoLimit

end Lucas

section ZeroData

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : ValuationSubring F} {t : F}
  {ℓ : W.ValueGroup} {c : ℕ → K} {v : Valuation K W.ValueGroup} {p : ℕ} [Fact p.Prime]
  [CharP K p]

/-- **The zero distance data from the distance formula.** Let `t` be a limit of a pseudo Cauchy sequence in `K` of transcendental type, let `ℓ ≠ 0` be at most each value `w (t - a)` with `a ∈ K`, and let each representative be the image of a polynomial over `K`. Then the hypotheses `Singularity.ZeroDistanceData` hold if the three fields other than `exists_pow_of_top` hold. The field `exists_pow_of_top` follows from Lemma A3.2.

The hypothesis `hRep` is necessary for this proof, because Lemma A3.2 is a statement about polynomials over `K`. In Target T1 the representatives are polynomials over `K` by definition. -/
theorem ZeroDistanceData.of_transcendental (hT : IsTranscendentalPseudoLimit W c t)
    (hℓ0 : ℓ ≠ 0) (hℓ : ∀ a : K, ℓ ≤ W.valuation (t - algebraMap K F a)) {Rep : Set F[X]}
    (hRep : ∀ f ∈ Rep, ∃ g : K[X], f = g.map (algebraMap K F))
    (hpos : ∀ f ∈ Rep, ¬ ∀ j, 1 ≤ j → endpointWeight W.valuation t ℓ f j < 1)
    (hpeel : ∀ f ∈ Rep, ∀ (b : ℕ) (δ : K), artinSchreierPeel p b (algebraMap K F δ) f ∈ Rep)
    (h2b : ∀ f ∈ Rep, ∀ J, 2 ≤ J → (∀ j, 1 ≤ j → endpointWeight W.valuation t ℓ f j ≤ 1) →
      endpointWeight W.valuation t ℓ f J = 1 →
      (∀ j, J < j → endpointWeight W.valuation t ℓ f j < 1) →
      ∃ y : K, W.valuation ((hasseDeriv J f).eval t) = v y ^ p) :
    ZeroDistanceData v W.valuation p t ℓ Rep where
  not_forall_lt_one := hpos
  peel_mem := hpeel
  exists_pow_of_top := by
    intro f hf J hJ hf1 hJ1 _
    obtain ⟨g, rfl⟩ := hRep f hf
    exact hT.exists_pow_of_top (Fact.out : p.Prime) hℓ0 hℓ g hJ hf1 hJ1
  exists_valuation_eq_pow_of_top := h2b

variable {ι : Type*} [Fintype ι] {x : ι → K}

/-- **The zero distance case without `exists_pow_of_top` (kernel 12).** This is `Singularity.exists_isLinearlyDominant_of_zeroDistance`, where the hypothesis that a top dominant index is a power of `p` is replaced by Lemma A3.2. Let `x` be a graded `p`-basis of `K`, let `F` with the valuation of `W` be immediate over `K`, and let `t` be a limit of a pseudo Cauchy sequence in `K` of transcendental type. Let `ℓ ≠ 0` be at most each value `w (t - a)` with `a ∈ K`, and let each representative be the image of a polynomial over `K`. If some representative `f` has all its weights at most `1`, then some representative `g` has `M(g) = {1}`, and the weight of the index `1` of `g` is `1`.

The hypotheses `hpos`, `hpeel` and `h2b` are the other fields of `Singularity.ZeroDistanceData`, and they are not proved here. -/
theorem exists_isLinearlyDominant_of_zeroDistance_of_transcendental (hB : GradedPBasis v p x)
    (hL : ImmediateOver v W.valuation) (hT : IsTranscendentalPseudoLimit W c t) (hℓ0 : ℓ ≠ 0)
    (hℓ : ∀ a : K, ℓ ≤ W.valuation (t - algebraMap K F a)) {Rep : Set F[X]}
    (hRep : ∀ f ∈ Rep, ∃ g : K[X], f = g.map (algebraMap K F))
    (hpos : ∀ f ∈ Rep, ¬ ∀ j, 1 ≤ j → endpointWeight W.valuation t ℓ f j < 1)
    (hpeel : ∀ f ∈ Rep, ∀ (b : ℕ) (δ : K), artinSchreierPeel p b (algebraMap K F δ) f ∈ Rep)
    (h2b : ∀ f ∈ Rep, ∀ J, 2 ≤ J → (∀ j, 1 ≤ j → endpointWeight W.valuation t ℓ f j ≤ 1) →
      endpointWeight W.valuation t ℓ f J = 1 →
      (∀ j, J < j → endpointWeight W.valuation t ℓ f j < 1) →
      ∃ y : K, W.valuation ((hasseDeriv J f).eval t) = v y ^ p)
    {f : F[X]} (hf : f ∈ Rep) (hf1 : ∀ j, 1 ≤ j → endpointWeight W.valuation t ℓ f j ≤ 1) :
    ∃ g ∈ Rep, IsLinearlyDominant W.valuation t ℓ g ∧ endpointWeight W.valuation t ℓ g 1 = 1 :=
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  exists_isLinearlyDominant_of_zeroDistance hB hL hℓ0
    (ZeroDistanceData.of_transcendental hT hℓ0 hℓ hRep hpos hpeel h2b) hf hf1

end ZeroData

section Descent

variable {K N M G ι : Type*} [Field K] [Field N] [Field M] [Algebra K N] [Algebra N M]
  [Algebra K M] [IsScalarTower K N M] [Zero G] [Fintype ι] {W : ValuationSubring M}
  {v : Valuation K W.ValueGroup} {wN : Valuation N W.ValueGroup} {c : ℕ → K} {t : N}
  {ℓ : W.ValueGroup} {p : ℕ} [Fact p.Prime] [CharP K p] {x : ι → K}

/-- **The zero distance data from the distance formula, through an extension.** Let `M` be an extension of `N` with the valuation of `W`, which extends `wN`. Let the image of `t` in `M` be a limit of a pseudo Cauchy sequence in `K` of transcendental type, let `ℓ ≠ 0` be at most each value `w (t - a)` with `a ∈ K`, and let each representative be the image of a polynomial over `K`. Then the hypotheses `Singularity.ZeroDistanceData` for `wN` hold if the three fields other than `exists_pow_of_top` hold. -/
theorem ZeroDistanceData.of_transcendental_map
    (hNM : ∀ y : N, W.valuation (algebraMap N M y) = wN y)
    (hT : IsTranscendentalPseudoLimit W c (algebraMap N M t)) (hℓ0 : ℓ ≠ 0)
    (hℓ : ∀ a : K, ℓ ≤ W.valuation (algebraMap N M t - algebraMap K M a)) {Rep : Set N[X]}
    (hRep : ∀ f ∈ Rep, ∃ g : K[X], f = g.map (algebraMap K N))
    (hpos : ∀ f ∈ Rep, ¬ ∀ j, 1 ≤ j → endpointWeight wN t ℓ f j < 1)
    (hpeel : ∀ f ∈ Rep, ∀ (b : ℕ) (δ : K), artinSchreierPeel p b (algebraMap K N δ) f ∈ Rep)
    (h2b : ∀ f ∈ Rep, ∀ J, 2 ≤ J → (∀ j, 1 ≤ j → endpointWeight wN t ℓ f j ≤ 1) →
      endpointWeight wN t ℓ f J = 1 → (∀ j, J < j → endpointWeight wN t ℓ f j < 1) →
      ∃ y : K, wN ((hasseDeriv J f).eval t) = v y ^ p) :
    ZeroDistanceData v wN p t ℓ Rep where
  not_forall_lt_one := hpos
  peel_mem := hpeel
  exists_pow_of_top := by
    intro f hf J hJ hf1 hJ1 _
    obtain ⟨g, rfl⟩ := hRep f hf
    have hw : ∀ j, endpointWeight wN t ℓ (g.map (algebraMap K N)) j =
        endpointWeight W.valuation (algebraMap N M t) ℓ (g.map (algebraMap K M)) j := by
      intro j
      rw [← endpointWeight_map hNM, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    simp only [hw] at hf1 hJ1
    exact hT.exists_pow_of_top (Fact.out : p.Prime) hℓ0 hℓ g hJ hf1 hJ1
  exists_valuation_eq_pow_of_top := h2b

/-- **DI from the descent without `exists_pow_of_top` (kernel 13).** This is `Singularity.exists_dominantIndex_one_of_descent` with the valuation `W.valuation` on `M`, where the hypothesis that a top dominant index is a power of `p` is replaced by Lemma A3.2. The image of `t` in `M` is a limit of a pseudo Cauchy sequence in `K` of transcendental type, `ℓ ≠ 0` is at most each value `w (t - a)` with `a ∈ K`, and each representative is the image of a polynomial over `K`. Then some representative `g` has `M(g) = {1}`, and the weight of the index `1` of `g` is at least `1`.

The hypotheses `hpos`, `hpeel` and `h2b` are the other fields of `Singularity.ZeroDistanceData`. The hypotheses `hm`, `hCw` and `htie` are the hypotheses of kernel 13. They are not proved here. -/
theorem exists_dominantIndex_one_of_descent_of_transcendental (hB : GradedPBasis v p x)
    (hL : ImmediateOver v wN) (hNM : ∀ y : N, W.valuation (algebraMap N M y) = wN y)
    {V : G → AddSubmonoid M} (hV : IsValueGrading W.valuation V)
    (hV0 : ∀ y : N, algebraMap N M y ∈ V 0)
    (hT : IsTranscendentalPseudoLimit W c (algebraMap N M t)) (hℓ0 : ℓ ≠ 0)
    (hℓ : ∀ a : K, ℓ ≤ W.valuation (algebraMap N M t - algebraMap K M a)) {Rep : Set N[X]}
    (hRep : ∀ f ∈ Rep, ∃ g : K[X], f = g.map (algebraMap K N))
    (hpos : ∀ f ∈ Rep, ¬ ∀ j, 1 ≤ j → endpointWeight wN t ℓ f j < 1)
    (hpeel : ∀ f ∈ Rep, ∀ (b : ℕ) (δ : K), artinSchreierPeel p b (algebraMap K N δ) f ∈ Rep)
    (h2b : ∀ f ∈ Rep, ∀ J, 2 ≤ J → (∀ j, 1 ≤ j → endpointWeight wN t ℓ f j ≤ 1) →
      endpointWeight wN t ℓ f J = 1 → (∀ j, J < j → endpointWeight wN t ℓ f j < 1) →
      ∃ y : K, wN ((hasseDeriv J f).eval t) = v y ^ p)
    {f₀ : N[X]} (hf₀Rep : f₀ ∈ Rep) {F : M[X]} {S : Finset G} (hS : (0 : G) ∉ S)
    {C : G → M[X]} (hC : ∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a)
    (hf₀ : f₀.map (algebraMap N M) = F + ∑ a ∈ S, (C a ^ p - C a))
    (hF : IsLinearlyDominant W.valuation (algebraMap N M t) ℓ F)
    (hm : 1 ≤ endpointWeight W.valuation (algebraMap N M t) ℓ F 1)
    (hCw : ∀ a ∈ S, ∀ i, 1 ≤ i → endpointWeight W.valuation (algebraMap N M t) ℓ (C a) i ^ p ≤
      endpointWeight W.valuation (algebraMap N M t) ℓ F 1)
    (htie : ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight wN t ℓ f₀ j ≤ endpointWeight wN t ℓ f₀ 1) →
      endpointWeight wN t ℓ f₀ J = endpointWeight wN t ℓ f₀ 1 →
      ∃ y ∈ V 0, wN ((hasseDeriv J f₀).eval t) = W.valuation y ^ p) :
    ∃ g ∈ Rep, IsLinearlyDominant wN t ℓ g ∧ 1 ≤ endpointWeight wN t ℓ g 1 :=
  haveI : CharP N p := charP_of_injective_algebraMap (algebraMap K N).injective p
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  exists_dominantIndex_one_of_descent hB hL hNM hV hV0 hℓ0
    (ZeroDistanceData.of_transcendental_map hNM hT hℓ0 hℓ hRep hpos hpeel h2b) hf₀Rep hS hC hf₀
    hF hm hCw htie

/-- **DI from the descent without `exists_pow_of_top` and `hCw` (kernel 13).** This is `Singularity.exists_dominantIndex_one_of_descent_of_transcendental`, where the bound `hCw` on the weights of the components is replaced by a lower bound of the distance of each component. Let `E` be a field in `M` (in Target T1, the radical base `K_E`), let the image of `t` be a limit of a pseudo Cauchy sequence in `E` of transcendental type, and let `ℓ` be at most each value `w (t - e)` with `e ∈ E`. Let each component `C_a` be the image of a polynomial `D_a` over `E`. Assume that for each `r` with `m < r ^ p` some `b ∈ E` has `w (D_a(t) - b) < r`, where `m` is the weight of the index `1` of `F`. In additive notation, the distance of `C_a(t)` from `E` is at least `μ' / p`.

The lower bound `hcut` is Lemmas A3.15 and A3.16 of the proof of T1. Its proof needs the Artin-Schreier endpoint over `K_E` and the decomposition of `K_E` into value cosets with the Hahn representative (Level 3), so it is a hypothesis here. Lemma A3.1 then gives `hCw` (`Singularity.IsTranscendentalPseudoLimit.endpointWeight_pow_le_of_cut`). -/
theorem exists_dominantIndex_one_of_descent_of_cut {E : Type*} [Field E] [Algebra E M]
    (hB : GradedPBasis v p x)
    (hL : ImmediateOver v wN) (hNM : ∀ y : N, W.valuation (algebraMap N M y) = wN y)
    {V : G → AddSubmonoid M} (hV : IsValueGrading W.valuation V)
    (hV0 : ∀ y : N, algebraMap N M y ∈ V 0)
    (hT : IsTranscendentalPseudoLimit W c (algebraMap N M t)) (hℓ0 : ℓ ≠ 0)
    (hℓ : ∀ a : K, ℓ ≤ W.valuation (algebraMap N M t - algebraMap K M a)) {cE : ℕ → E}
    (hTE : IsTranscendentalPseudoLimit W cE (algebraMap N M t))
    (hℓE : ∀ e : E, ℓ ≤ W.valuation (algebraMap N M t - algebraMap E M e)) {Rep : Set N[X]}
    (hRep : ∀ f ∈ Rep, ∃ g : K[X], f = g.map (algebraMap K N))
    (hpos : ∀ f ∈ Rep, ¬ ∀ j, 1 ≤ j → endpointWeight wN t ℓ f j < 1)
    (hpeel : ∀ f ∈ Rep, ∀ (b : ℕ) (δ : K), artinSchreierPeel p b (algebraMap K N δ) f ∈ Rep)
    (h2b : ∀ f ∈ Rep, ∀ J, 2 ≤ J → (∀ j, 1 ≤ j → endpointWeight wN t ℓ f j ≤ 1) →
      endpointWeight wN t ℓ f J = 1 → (∀ j, J < j → endpointWeight wN t ℓ f j < 1) →
      ∃ y : K, wN ((hasseDeriv J f).eval t) = v y ^ p)
    {f₀ : N[X]} (hf₀Rep : f₀ ∈ Rep) {F : M[X]} {S : Finset G} (hS : (0 : G) ∉ S)
    {C : G → M[X]} (hC : ∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a)
    (hf₀ : f₀.map (algebraMap N M) = F + ∑ a ∈ S, (C a ^ p - C a))
    (hF : IsLinearlyDominant W.valuation (algebraMap N M t) ℓ F)
    (hm : 1 ≤ endpointWeight W.valuation (algebraMap N M t) ℓ F 1) {D : G → E[X]}
    (hD : ∀ a ∈ S, C a = (D a).map (algebraMap E M))
    (hcut : ∀ a ∈ S, ∀ r : W.ValueGroup,
      endpointWeight W.valuation (algebraMap N M t) ℓ F 1 < r ^ p →
      ∃ b : E, W.valuation (aeval (algebraMap N M t) (D a) - algebraMap E M b) < r)
    (htie : ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight wN t ℓ f₀ j ≤ endpointWeight wN t ℓ f₀ 1) →
      endpointWeight wN t ℓ f₀ J = endpointWeight wN t ℓ f₀ 1 →
      ∃ y ∈ V 0, wN ((hasseDeriv J f₀).eval t) = W.valuation y ^ p) :
    ∃ g ∈ Rep, IsLinearlyDominant wN t ℓ g ∧ 1 ≤ endpointWeight wN t ℓ g 1 := by
  refine exists_dominantIndex_one_of_descent_of_transcendental hB hL hNM hV hV0 hT hℓ0 hℓ hRep
    hpos hpeel h2b hf₀Rep hS hC hf₀ hF hm (fun a ha i hi => ?_) htie
  rw [hD a ha]
  exact hTE.endpointWeight_pow_le_of_cut hℓE (D a) (Fact.out : p.Prime).ne_zero (hcut a ha) hi

end Descent

section Order

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Two lines cross at most once.** Let `q ≠ q'`, `B ≠ 0`, `B' ≠ 0`, `γ' ≠ 0` and `γ' < γ`. If `B * γ ^ q = B' * γ ^ q'`, then `B * γ' ^ q ≠ B' * γ' ^ q'`. -/
theorem mul_pow_ne_mul_pow_of_eq {B B' γ γ' : Γ₀} {q q' : ℕ} (hqq : q ≠ q') (hB : B ≠ 0)
    (hB' : B' ≠ 0) (hγ' : γ' ≠ 0) (hlt : γ' < γ) (h : B * γ ^ q = B' * γ ^ q') :
    B * γ' ^ q ≠ B' * γ' ^ q' := by
  rcases lt_or_gt_of_ne hqq with hq | hq
  · exact (mul_pow_lt_mul_pow_of_le hq hB hγ' hlt h.ge).ne'
  · exact (mul_pow_lt_mul_pow_of_le hq hB' hγ' hlt h.le).ne

/-- The map `x ↦ x ^ n` with `n ≠ 0` is injective on a linearly ordered group with zero. -/
theorem eq_of_pow_eq_pow_of_ne_zero {x y : Γ₀} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (pow_lt_pow_left₀ hxy zero_le hn).ne
  · exact hxy
  · exact absurd h (pow_lt_pow_left₀ hxy zero_le hn).ne'

end Order

section Invariant

variable {K : Type*} [Field K] {p : ℕ}

/-- **The invariant polynomial of a reduced coefficient.** For the exponent `q` and `E`, the polynomial `G_q = ∑_k (f_k) ^ (p ^ (E - v_p(k)))`, where the sum is over the indices `1 ≤ k ≤ deg f` with `k = p ^ v_p(k) q`. Its value at `a` is `b_q(a) ^ (p ^ E)` (`Singularity.frobeniusReducedCoeff_pow_eq`). This is the polynomial `G_q` of Section 13 of the proof of A3. -/
noncomputable def frobeniusInvariant (p : ℕ) (f : K[X]) (E q : ℕ) : K[X] :=
  ∑ k ∈ Icc 1 f.natDegree with ordCompl[p] k = q, hasseDeriv k f ^ p ^ (E - k.factorization p)

/-- An iterated root family satisfies `s k i ^ (p ^ i) = s k 0` for each `i ≤ v_p(k)`. -/
theorem rootFamily_pow_eq {s : ℕ → ℕ → K} {k : ℕ}
    (hs : ∀ i < k.factorization p, s k (i + 1) ^ p = s k i) :
    ∀ i ≤ k.factorization p, s k i ^ p ^ i = s k 0 := by
  intro i
  induction i with
  | zero => intro _; rw [pow_zero, pow_one]
  | succ i ih =>
    intro hi
    rw [pow_succ', pow_mul, hs i (by omega), ih (by omega)]

variable [Fact p.Prime] [CharP K p]

/-- **The Frobenius identity for a reduced coefficient.** Let `s` be a family of iterated `p`-th roots of the Taylor coefficients of `f` at `a`, and let `v_p(k) ≤ E` for each `1 ≤ k ≤ deg f`. Then the reduced coefficient `b_q` of the exponent `q` satisfies `b_q ^ (p ^ E) = G_q(a)`. -/
theorem frobeniusReducedCoeff_pow_eq (f : K[X]) (s : ℕ → ℕ → K) (a : K)
    (hs0 : ∀ k ∈ Icc 1 f.natDegree, s k 0 = (hasseDeriv k f).eval a)
    (hs : ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s k (i + 1) ^ p = s k i)
    {E : ℕ} (hE : ∀ k ∈ Icc 1 f.natDegree, k.factorization p ≤ E) (q : ℕ) :
    frobeniusReducedCoeff p f s q ^ p ^ E = (frobeniusInvariant p f E q).eval a := by
  rw [frobeniusReducedCoeff, sum_pow_char_pow, frobeniusInvariant, eval_finsetSum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := (mem_filter.mp hk).1
  rw [eval_pow, ← hs0 k hk', ← rootFamily_pow_eq (hs k hk') (k.factorization p) le_rfl,
    ← pow_mul, ← pow_add, Nat.add_sub_of_le (hE k hk')]

omit [Fact p.Prime] [CharP K p] in
/-- Each index `1 ≤ k ≤ deg f` has `v_p(k) ≤ deg f`. -/
theorem factorization_le_natDegree (f : K[X]) :
    ∀ k ∈ Icc 1 f.natDegree, k.factorization p ≤ f.natDegree := fun k hk =>
  ((Nat.factorization_lt p (by have := (mem_Icc.mp hk).1; omega)).trans_le
    (mem_Icc.mp hk).2).le

end Invariant

section Reduction

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : ValuationSubring F} {t : F}
  {c : ℕ → K} {p : ℕ} [Fact p.Prime] [CharP K p]

namespace IsTranscendentalPseudoLimit

variable (hT : IsTranscendentalPseudoLimit W c t)
include hT

/-- **The values of a reduced coefficient are constant near the endpoint.** Let `s a` be a family of iterated `p`-th roots of the Taylor coefficients of `f` at `a` for each `a ∈ K`. Then for each exponent `q` the values `w (b_q(c n))` are constant from some index on. -/
theorem exists_valuation_frobeniusReducedCoeff_eq (f : K[X]) (s : K → ℕ → ℕ → K)
    (hs0 : ∀ a, ∀ k ∈ Icc 1 f.natDegree, s a k 0 = (hasseDeriv k f).eval a)
    (hs : ∀ a, ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s a k (i + 1) ^ p = s a k i)
    (q : ℕ) : ∃ N, ∀ n, N ≤ n →
      W.valuation (algebraMap K F (frobeniusReducedCoeff p f (s (c n)) q)) =
        W.valuation (algebraMap K F (frobeniusReducedCoeff p f (s (c N)) q)) := by
  have hb : ∀ a, frobeniusReducedCoeff p f (s a) q ^ p ^ f.natDegree =
      (frobeniusInvariant p f f.natDegree q).eval a := fun a =>
    frobeniusReducedCoeff_pow_eq f (s a) a (hs0 a) (hs a) (factorization_le_natDegree f) q
  obtain ⟨N, hN⟩ := hT.exists_valuation_eval_eq (frobeniusInvariant p f f.natDegree q)
  refine ⟨N, fun n hn => eq_of_pow_eq_pow_of_ne_zero (n := p ^ f.natDegree)
    (pow_ne_zero f.natDegree (Fact.out : p.Prime).ne_zero) ?_⟩
  rw [← map_pow W.valuation, ← map_pow W.valuation, ← map_pow (algebraMap K F),
    ← map_pow (algebraMap K F), hb, hb]
  exact hN n hn

/-- **Different values of the reduced terms near the endpoint (`hdist` of kernel 10).** Let `s a` be a family of iterated `p`-th roots of the Taylor coefficients of `f` at `a` for each `a ∈ K`. Then for each large `n`, at the centre `c n`, the nonzero values `w (b_q) * w (t - c n) ^ q` of the reduced terms are pairwise different. This is the hypothesis `hdist` of `Singularity.exists_frobeniusReduction_isLinearlyDominant` at the centre `c n`. -/
theorem eventually_frobeniusReducedCoeff_ne (f : K[X]) (s : K → ℕ → ℕ → K)
    (hs0 : ∀ a, ∀ k ∈ Icc 1 f.natDegree, s a k 0 = (hasseDeriv k f).eval a)
    (hs : ∀ a, ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s a k (i + 1) ^ p = s a k i) :
    ∀ᶠ n in Filter.atTop, ∀ q ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
      ∀ q' ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k), q ≠ q' →
      frobeniusReducedCoeff p f (s (c n)) q ≠ 0 → frobeniusReducedCoeff p f (s (c n)) q' ≠ 0 →
      W.valuation (algebraMap K F (frobeniusReducedCoeff p f (s (c n)) q)) *
          W.valuation (t - algebraMap K F (c n)) ^ q ≠
        W.valuation (algebraMap K F (frobeniusReducedCoeff p f (s (c n)) q')) *
          W.valuation (t - algebraMap K F (c n)) ^ q' := by
  refine (Filter.eventually_all_finset _).2 fun q _ =>
    (Filter.eventually_all_finset _).2 fun q' _ => ?_
  by_cases hqq : q = q'
  · exact Filter.Eventually.of_forall fun _ h => absurd hqq h
  obtain ⟨N₁, h₁⟩ := hT.exists_valuation_frobeniusReducedCoeff_eq f s hs0 hs q
  obtain ⟨N₂, h₂⟩ := hT.exists_valuation_frobeniusReducedCoeff_eq f s hs0 hs q'
  have hv0 : ∀ y : K, y ≠ 0 → W.valuation (algebraMap K F y) ≠ 0 := fun y hy => by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap K F).injective]
    exact hy
  -- After `max N₁ N₂` the two values are constant, so the two lines cross at most once.
  have hone : ∀ n₀ n, max N₁ N₂ ≤ n₀ → n₀ < n →
      frobeniusReducedCoeff p f (s (c n₀)) q ≠ 0 → frobeniusReducedCoeff p f (s (c n₀)) q' ≠ 0 →
      W.valuation (algebraMap K F (frobeniusReducedCoeff p f (s (c n₀)) q)) *
          W.valuation (t - algebraMap K F (c n₀)) ^ q =
        W.valuation (algebraMap K F (frobeniusReducedCoeff p f (s (c n₀)) q')) *
          W.valuation (t - algebraMap K F (c n₀)) ^ q' →
      W.valuation (algebraMap K F (frobeniusReducedCoeff p f (s (c n)) q)) *
          W.valuation (t - algebraMap K F (c n)) ^ q ≠
        W.valuation (algebraMap K F (frobeniusReducedCoeff p f (s (c n)) q')) *
          W.valuation (t - algebraMap K F (c n)) ^ q' := by
    intro n₀ n hn₀ hn hb hb' heq₀
    have hN₁ : N₁ ≤ n₀ := le_of_max_le_left hn₀
    have hN₂ : N₂ ≤ n₀ := le_of_max_le_right hn₀
    rw [h₁ n (hN₁.trans hn.le), h₂ n (hN₂.trans hn.le), ← h₁ n₀ hN₁, ← h₂ n₀ hN₂]
    exact mul_pow_ne_mul_pow_of_eq hqq (hv0 _ hb) (hv0 _ hb') (hT.valuation_sub_ne_zero (c n))
      (hT.strictAnti hn) heq₀
  by_cases hbad : ∃ n₀, max N₁ N₂ ≤ n₀ ∧ frobeniusReducedCoeff p f (s (c n₀)) q ≠ 0 ∧
      frobeniusReducedCoeff p f (s (c n₀)) q' ≠ 0 ∧
      W.valuation (algebraMap K F (frobeniusReducedCoeff p f (s (c n₀)) q)) *
          W.valuation (t - algebraMap K F (c n₀)) ^ q =
        W.valuation (algebraMap K F (frobeniusReducedCoeff p f (s (c n₀)) q')) *
          W.valuation (t - algebraMap K F (c n₀)) ^ q'
  · obtain ⟨n₀, hn₀, hb, hb', heq₀⟩ := hbad
    exact Filter.eventually_atTop.mpr
      ⟨n₀ + 1, fun n hn _ _ _ => hone n₀ n hn₀ (by omega) hb hb' heq₀⟩
  · push Not at hbad
    exact Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn _ hb hb' => hbad n hn hb hb'⟩

/-- **A nonzero reduced coefficient near the endpoint (`hne` of kernel 10).** Let `s a` be a family of iterated `p`-th roots of the Taylor coefficients of `f` at `a` for each `a ∈ K`, and assume that at some centre `a` some reduced coefficient is nonzero. Then for each large `n`, at the centre `c n`, some reduced coefficient is nonzero.

The proof: `b_q(a) ^ (p ^ E) = G_q(a)`, so `G_q ≠ 0`. The values `w (G_q(c n))` are constant from some index on. If this constant were `0`, then `G_q` would have the infinitely many different roots `c n`. -/
theorem eventually_exists_frobeniusReducedCoeff_ne_zero (f : K[X]) (s : K → ℕ → ℕ → K)
    (hs0 : ∀ a, ∀ k ∈ Icc 1 f.natDegree, s a k 0 = (hasseDeriv k f).eval a)
    (hs : ∀ a, ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s a k (i + 1) ^ p = s a k i)
    (hne : ∃ a, ∃ q ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
      frobeniusReducedCoeff p f (s a) q ≠ 0) :
    ∀ᶠ n in Filter.atTop, ∃ q ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
      frobeniusReducedCoeff p f (s (c n)) q ≠ 0 := by
  obtain ⟨a, q, hq, hb⟩ := hne
  have hpE : p ^ f.natDegree ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hb' : ∀ a, frobeniusReducedCoeff p f (s a) q ^ p ^ f.natDegree =
      (frobeniusInvariant p f f.natDegree q).eval a := fun a =>
    frobeniusReducedCoeff_pow_eq f (s a) a (hs0 a) (hs a) (factorization_le_natDegree f) q
  have hG : frobeniusInvariant p f f.natDegree q ≠ 0 := by
    intro h
    apply hb
    have h' := hb' a
    rw [h, eval_zero] at h'
    exact (pow_eq_zero_iff hpE).mp h'
  obtain ⟨N, hN⟩ := hT.exists_valuation_eval_eq (frobeniusInvariant p f f.natDegree q)
  have hN0 : (frobeniusInvariant p f f.natDegree q).eval (c N) ≠ 0 := by
    intro h0
    apply hG
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinj : Function.Injective fun n => c (N + n) := fun i j hij => by
      have hij' : c (N + i) = c (N + j) := hij
      have := hT.strictAnti.injective
        (congrArg (fun y => W.valuation (t - algebraMap K F y)) hij')
      omega
    refine Set.infinite_of_injective_forall_mem hinj fun n => ?_
    have h' := hN (N + n) (by omega)
    rw [h0, map_zero, map_zero, Valuation.zero_iff,
      map_eq_zero_iff _ (algebraMap K F).injective] at h'
    exact h'
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ⟨q, hq, fun h => hN0 ?_⟩⟩
  have h' := hN n hn
  rw [← hb' (c n), h, zero_pow hpE, map_zero, map_zero, eq_comm, Valuation.zero_iff,
    map_eq_zero_iff _ (algebraMap K F).injective] at h'
  exact h'

/-- **The Frobenius reduction without `hdist` (kernel 10).** Let `K` have characteristic `p`, let `t` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type, and let `ℓ ≠ 0` be at most each value `w (t - a)` with `a ∈ K`. Let `s a` be a family of iterated `p`-th roots of the Taylor coefficients of `f` at `a` for each `a ∈ K`, and assume that at some centre some reduced coefficient is nonzero. Then there are a centre `a ∈ K` with `ℓ < w (t - a)` and `r ∈ K[X]` such that `f - (r ^ p - r)` has `M = {1}`: the weight of each `j ≥ 2` is strictly smaller than the weight of `1`.

The centre is `c n` for a large `n`. This is `Singularity.exists_frobeniusReduction_isLinearlyDominant`, where the hypothesis `hdist` is proved by `Singularity.IsTranscendentalPseudoLimit.eventually_frobeniusReducedCoeff_ne`. -/
theorem exists_frobeniusReduction {ℓ : W.ValueGroup} (hℓ0 : ℓ ≠ 0)
    (hℓ : ∀ a : K, ℓ ≤ W.valuation (t - algebraMap K F a)) (f : K[X]) (s : K → ℕ → ℕ → K)
    (hs0 : ∀ a, ∀ k ∈ Icc 1 f.natDegree, s a k 0 = (hasseDeriv k f).eval a)
    (hs : ∀ a, ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s a k (i + 1) ^ p = s a k i)
    (hne : ∃ a, ∃ q ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
      frobeniusReducedCoeff p f (s a) q ≠ 0) :
    ∃ a : K, ℓ < W.valuation (t - algebraMap K F a) ∧
      ∃ r : K[X], IsLinearlyDominant W.valuation t ℓ ((f - (r ^ p - r)).map (algebraMap K F)) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  obtain ⟨n, hn1, hn2⟩ := ((hT.eventually_frobeniusReducedCoeff_ne f s hs0 hs).and
    (hT.eventually_exists_frobeniusReducedCoeff_ne_zero f s hs0 hs hne)).exists
  have hℓa : ℓ < W.valuation (t - algebraMap K F (c n)) :=
    (hℓ (c (n + 1))).trans_lt (hT.strictAnti (Nat.lt_succ_self n))
  exact ⟨c n, hℓa, exists_frobeniusReduction_isLinearlyDominant W.valuation f (c n) t (s (c n))
    (hs0 (c n)) (hs (c n)) hℓ0 hℓa hn2 hn1⟩

end IsTranscendentalPseudoLimit

end Reduction

end Singularity
