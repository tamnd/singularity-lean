/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3PowerSeriesEmbedding
import Singularity.Valuation.T3PolynomialLineTransport
import Singularity.Valuation.T3MinorDerivation
import Singularity.Valuation.DerivationDistance
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# The line over the power series ring `k[[ζ]]`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D9 of the plan for (UP_m) when the value group is not finitely generated (box C9 of the blueprint L2). It proves Corollary A7.6, part 4, of the research note A7 for the ring `A = k[[ζ]]` of Lemma 6.12.3 of the handbook. The file `Singularity/Valuation/T3PolynomialLineTransport.lean` proves part 4 for the ring `k[ζ]`. This file goes from `k[ζ]` to `k[[ζ]]` by continuity.

## The setting

The field `K` is a complete valued field of rank one over a field `k`, with `v (c) ≤ 1` for `c ∈ k`. The family `ζ` is positive: `v (ζ_i) < 1` for each `i`. The ring `k[[ζ]]` is the image of the embedding `ε : k[[Y]] → K` of Lemma 6.12.3 (`Singularity.T3PowerSeriesEmbedding.powerSeriesRing`).

## Main results

* `apply_embedding`: let `D` be a derivation of `K` over `k` with `v (D x) ≤ C v (x)`, and let `D (ζ_l) = ε (g_l)`. Then `D (ε f) = ε (Σ_l g_l ∂f/∂Y_l)` for each `f ∈ k[[Y]]`.
* `apply_mem_powerSeriesRing`, `apply_mem_powerSeriesRing_of_mem_adjoin`: if `D (ζ_l) ∈ k[[ζ]]` (for example `D (ζ_l) ∈ k[ζ]`) for each `l`, then `D (k[[ζ]]) ⊆ k[[ζ]]`.
* `exists_valuation_apply_le`: if `K` has characteristic `p` and a finite `p`-basis, then each derivation `D` of `K` satisfies `v (D x) ≤ C v (x)` for some `C`.
* `minorDerivation_mem_powerSeriesRing`: Corollary A7.6, part 3, the claim `D'(A) ⊆ A` for `A = k[[ζ]]`. The minor derivation `D'` of polynomials `c'_i ∈ k[ζ]` maps `k[[ζ]]` into itself.
* `exists_conj_powerSeries_line`, `exists_conj_powerSeries_line_of_mem_adjoin`: Corollary A7.6, part 4, for `A = k[[ζ]]`. Put `ψ = φ⁻¹` and `D = ψ ∘ D' ∘ φ`. Then `ψ ∘ ζ` is a positive rational coordinate system, `k[[ψ ∘ ζ]] = ψ(k[[ζ]])`, `D ≠ 0` kills `E`, and `D (k[[ψ ∘ ζ]]) ⊆ k[[ψ ∘ ζ]]`.

## The proof

For a polynomial `q`, the formula `D (ε q) = ε (Σ_l g_l ∂q/∂Y_l)` follows by induction on `q`, with the rule of Leibniz on both sides. For a series `f`, let `q` be the truncation of `f` at degree `N`. Then `f - q` has order at least `N + 1`, and each `g_l ∂(f - q)/∂Y_l` has order at least `N`. So the difference of the two sides of the formula has a value at most `max(C, 1) q^N`, where `q < 1` is the largest value of the `ζ_i`. This is true for each `N`, so the difference is `0`.

For the bound on `D`, write `x = Σ_β n_β ξ^β` with `n_β ∈ K^p`. A derivation kills `K^p`, so `D x = Σ_β n_β D(ξ^β)`. The coordinates satisfy `v (n_β) ≤ C v (x)` (`T3CompletionDegree.exists_valuation_coeff_le`).

For part 4, `ψ(k[[ζ]]) = k[[ψ ∘ ζ]]` is `T3PowerSeriesEmbedding.map_powerSeriesRing`, and `D (ψ a) = ψ (D' a)`.

## The scope of the result

* The equivalence (i) ⇔ (ii) of Corollary A7.7 is about the ideal `J` of A1. It is not in this file.
* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Lemma 6.12.3 and Section 7.2 (Lemma 7.2.7).
* The research notes on Target T3: A7 (Corollary A7.6, parts 3 and 4), R4 (R4.1, part 3), and the blueprint L2, box C9.
-/

open scoped NNReal

open MvPowerSeries

namespace Singularity

namespace T3PowerSeriesLine

open T3PowerSeriesEmbedding

/-! ### The derivative of the embedding -/

section Deriv

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Valued K ℝ≥0]
  [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K] {σ : Type*} [Fintype σ]
  (hk : ∀ c : k, Valued.v (algebraMap k K c) ≤ 1) (ζ : σ → K)
  (hζ : ∀ i, Valued.v (ζ i) < 1)

/-- **The derivative of `ε` on polynomials.** Let `D` be a derivation of `K` over `k` with `D (ζ_l) = ε (g_l)`. Then `D (ε q) = ε (Σ_l g_l ∂q/∂Y_l)` for each polynomial `q`. -/
theorem apply_embedding_coe (D : Derivation k K K) (g : σ → MvPowerSeries σ k)
    (hg : ∀ l, embedding hk ζ hζ (g l) = D (ζ l)) (q : MvPolynomial σ k) :
    D (embedding hk ζ hζ (q : MvPowerSeries σ k)) =
      embedding hk ζ hζ (∑ l, g l * pderiv l (q : MvPowerSeries σ k)) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.coe_C, c_eq_algebraMap, AlgHom.commutes, Derivation.map_algebraMap]
    simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, map_zero]
  | add p q hp hq =>
    rw [MvPolynomial.coe_add, map_add, map_add, hp, hq, ← map_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_add, mul_add]
  | mul_X q i hq =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, Derivation.leibniz, embedding_X, hq]
    have h1 : ∑ l, g l * ((q : MvPowerSeries σ k) * pderiv l (X i)) =
        g i * (q : MvPowerSeries σ k) := by
      rw [Finset.sum_eq_single i (fun l _ hl => by rw [pderiv_X_of_ne (Ne.symm hl), mul_zero,
        mul_zero]) (fun h => absurd (Finset.mem_univ i) h), pderiv_X_self, mul_one]
    have h2 : ∑ l, g l * (X i * pderiv l (q : MvPowerSeries σ k)) =
        X i * ∑ l, g l * pderiv l (q : MvPowerSeries σ k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [h1, h2, map_add, map_mul, map_mul, embedding_X, hg i]
    ring

include hk hζ in
/-- **The derivative of `ε`.** Let `D` be a derivation of `K` over `k` with `v (D x) ≤ C v (x)` for each `x`, and let `D (ζ_l) = ε (g_l)`. Then `D (ε f) = ε (Σ_l g_l ∂f/∂Y_l)` for each `f ∈ k[[Y]]`. -/
theorem apply_embedding (D : Derivation k K K) {C : ℝ≥0}
    (hD : ∀ x, Valued.v (D x) ≤ C * Valued.v x) (g : σ → MvPowerSeries σ k)
    (hg : ∀ l, embedding hk ζ hζ (g l) = D (ζ l)) (f : MvPowerSeries σ k) :
    D (embedding hk ζ hζ f) = embedding hk ζ hζ (∑ l, g l * pderiv l f) := by
  classical
  set M : ℝ≥0 := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have key : ∀ N : ℕ, Valued.v (D (embedding hk ζ hζ f) -
      embedding hk ζ hζ (∑ l, g l * pderiv l f)) ≤ M * bound ζ ^ N := by
    intro N
    let c : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N
    let q : MvPolynomial σ k := trunc' k c f
    set h := f - (q : MvPowerSeries σ k) with hh
    have hcoef : ∀ d : σ →₀ ℕ, Finsupp.degree d < N + 1 → coeff d h = 0 := by
      intro d hd
      have hdc : d ≤ c := fun i => by
        change d i ≤ N
        exact Nat.lt_succ_iff.mp ((Finsupp.le_degree i d).trans_lt hd)
      rw [hh, map_sub, MvPolynomial.coeff_coe, coeff_trunc', ite_eq_left hdc,
        sub_self]
    have hord : ((N + 1 : ℕ) : ℕ∞) ≤ h.order := nat_le_order hcoef
    have hder : ∑ l, g l * pderiv l h ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ N := by
      refine Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ ?_
      refine mem_maximalIdeal_pow_iff.mpr (nat_le_order fun d hd => ?_)
      rw [coeff_pderiv, hcoef, zero_mul]
      rw [map_add, Finsupp.degree_single]
      omega
    have h1 : Valued.v (D (embedding hk ζ hζ h)) ≤ C * bound ζ ^ N :=
      (hD _).trans (mul_le_mul' le_rfl ((valuation_embedding_le_of_le_order hk ζ hζ hord).trans
        (pow_le_pow_of_le_one (by positivity) (bound_lt_one ζ hζ).le (Nat.le_succ N))))
    have h2 : Valued.v (embedding hk ζ hζ (∑ l, g l * pderiv l h)) ≤ bound ζ ^ N :=
      valuation_embedding_le hk ζ hζ hder
    have hpoly := apply_embedding_coe hk ζ hζ D g hg q
    have heq : D (embedding hk ζ hζ f) - embedding hk ζ hζ (∑ l, g l * pderiv l f) =
        D (embedding hk ζ hζ h) - embedding hk ζ hζ (∑ l, g l * pderiv l h) := by
      have hf : f = h + (q : MvPowerSeries σ k) := by rw [hh, sub_add_cancel]
      conv_lhs => rw [hf]
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      rw [hpoly]
      ring
    rw [heq]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · exact h1.trans (mul_le_mul' (le_max_left C 1) le_rfl)
    · exact h2.trans (le_mul_of_one_le_left (by positivity) (le_max_right C 1))
  set z := D (embedding hk ζ hζ f) - embedding hk ζ hζ (∑ l, g l * pderiv l f)
  have hz : Valued.v z = 0 := by
    by_contra hne
    have hpos : 0 < Valued.v z / M := div_pos (pos_iff_ne_zero.mpr hne) hM
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hpos (bound_lt_one ζ hζ)
    rw [lt_div_iff₀ hM, mul_comm] at hN
    exact absurd (key N) (not_le.mpr hN)
  exact sub_eq_zero.mp ((Valuation.zero_iff _).mp hz)

include hk hζ in
/-- **A bounded derivation keeps `k[[ζ]]`.** Let `D` be a derivation of `K` over `k` with `v (D x) ≤ C v (x)` for each `x`, and with `D (ζ_l) ∈ k[[ζ]]` for each `l`. Then `D (k[[ζ]]) ⊆ k[[ζ]]`. -/
theorem apply_mem_powerSeriesRing (D : Derivation k K K) {C : ℝ≥0}
    (hD : ∀ x, Valued.v (D x) ≤ C * Valued.v x)
    (hDζ : ∀ l, D (ζ l) ∈ powerSeriesRing hk ζ hζ) {x : K}
    (hx : x ∈ powerSeriesRing hk ζ hζ) : D x ∈ powerSeriesRing hk ζ hζ := by
  choose g hg using hDζ
  obtain ⟨f, rfl⟩ := hx
  exact ⟨_, (apply_embedding hk ζ hζ D hD g hg f).symm⟩

/-- **`k[ζ] ⊆ k[[ζ]]`.** -/
theorem adjoin_le_powerSeriesRing :
    Algebra.adjoin k (Set.range ζ) ≤ powerSeriesRing hk ζ hζ := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨X i, embedding_X hk ζ hζ i⟩

include hk hζ in
/-- **A bounded derivation with polynomial values keeps `k[[ζ]]`.** If `v (D x) ≤ C v (x)` for each `x` and `D (ζ_l) ∈ k[ζ]` for each `l`, then `D (k[[ζ]]) ⊆ k[[ζ]]`. -/
theorem apply_mem_powerSeriesRing_of_mem_adjoin (D : Derivation k K K) {C : ℝ≥0}
    (hD : ∀ x, Valued.v (D x) ≤ C * Valued.v x)
    (hDζ : ∀ l, D (ζ l) ∈ Algebra.adjoin k (Set.range ζ)) {x : K}
    (hx : x ∈ powerSeriesRing hk ζ hζ) : D x ∈ powerSeriesRing hk ζ hζ :=
  apply_mem_powerSeriesRing hk ζ hζ D hD (fun l => adjoin_le_powerSeriesRing hk ζ hζ (hDζ l)) hx

end Deriv

/-! ### A derivation is bounded -/

section Bounded

open T3RationalComplete

variable {K : Type*} [Field K] [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CompleteSpace K]

/-- **A derivation is bounded.** Volume 9, Lemma 7.2.7, of the handbook, the equivalence of norms. Let `K` be a complete valued field of rank one and characteristic `p` with a finite `p`-basis `ξ`. Then each derivation `D` of `K` satisfies `v (D x) ≤ C v (x)` for some `C` and each `x`. -/
theorem exists_valuation_apply_le {R : Type*} [CommRing R] [Algebra R K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {ξ : ι → K} (hξ : IsPBasisFamily p ξ) (D : Derivation R K K) :
    ∃ C : ℝ≥0, ∀ x, Valued.v (D x) ≤ C * Valued.v x := by
  obtain ⟨C, hC⟩ := T3CompletionDegree.exists_valuation_coeff_le hξ.1
  refine ⟨C * ∑ β, Valued.v (D (pmon p ξ β)), fun x => ?_⟩
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun (pthPowers K p)).mp (hξ.2 x)
  have hx : x = ∑ β, (n β : K) * pmon p ξ β := by
    rw [← hn]
    rfl
  have hDx : D x = ∑ β, (n β : K) * D (pmon p ξ β) := by
    rw [hx, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    obtain ⟨y, hy⟩ := T3InseparableBase.mem_pthPowers_iff.mp (n β).2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hy,
      derivation_apply_pow_char_eq_zero p D y, mul_zero, add_zero]
  rw [hDx]
  refine Valuation.map_sum_le _ fun β _ => ?_
  rw [map_mul]
  have h1 := hC (fun β => (n β : K)) (fun β => (n β).2) β
  rw [← hx] at h1
  calc Valued.v (n β : K) * Valued.v (D (pmon p ξ β))
      ≤ (C * Valued.v x) * ∑ β, Valued.v (D (pmon p ξ β)) :=
        mul_le_mul' h1 (Finset.single_le_sum (f := fun β => Valued.v (D (pmon p ξ β)))
          (fun _ _ => by positivity) (Finset.mem_univ β))
    _ = C * (∑ β, Valued.v (D (pmon p ξ β))) * Valued.v x := by ring

end Bounded

/-! ### Corollary A7.6, parts 3 and 4, for `k[[ζ]]` -/

section Line

open T3RationalComplete T3PolynomialLine

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Valued K ℝ≥0]
  [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K] {p : ℕ} [hp : Fact p.Prime]
  [CharP K p] (hk : ∀ c : k, Valued.v (algebraMap k K c) ≤ 1)

include hk in
/-- **A derivation with polynomial values keeps `k[[ζ]]`.** Research note R4, R4.1, part 3. Let `K` have characteristic `p` and a finite `p`-basis `ξ`, let `ζ` be a positive family, and let `D` be a derivation of `K` over `k` with `D (ζ_l) ∈ k[ζ]` for each `l`. Then `D (k[[ζ]]) ⊆ k[[ζ]]`. -/
theorem apply_mem_powerSeriesRing_of_isPBasisFamily {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ξ : ι → K} (hξ : IsPBasisFamily p ξ) {σ : Type*} [Fintype σ] (ζ : σ → K)
    (hζ : ∀ i, Valued.v (ζ i) < 1) (D : Derivation k K K)
    (hDζ : ∀ l, D (ζ l) ∈ Algebra.adjoin k (Set.range ζ)) {x : K}
    (hx : x ∈ powerSeriesRing hk ζ hζ) : D x ∈ powerSeriesRing hk ζ hζ := by
  obtain ⟨C, hC⟩ := exists_valuation_apply_le hξ D
  exact apply_mem_powerSeriesRing_of_mem_adjoin hk ζ hζ D hC hDζ hx

include hk in
/-- **Corollary A7.6, part 3, the claim `D'(A) ⊆ A` for `A = k[[ζ]]`.** Let `K` have characteristic `p` and a finite `p`-basis `ξ`, let `ζ_0, ..., ζ_m` be a positive family, and let `d_0, ..., d_m` be derivations of `K` over `k` with `d_l (ζ_j) = 1` if `j = l` and `0` otherwise. If each `c'_i` is in `k[ζ]`, then the minor derivation `D' = Σ_l (-1)^l det(M^(l)) d_l` maps `k[[ζ]]` into itself. -/
theorem minorDerivation_mem_powerSeriesRing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ξ : ι → K} (hξ : IsPBasisFamily p ξ) {m : ℕ} (ζ : Fin (m + 1) → K)
    (hζ : ∀ i, Valued.v (ζ i) < 1) (d : Fin (m + 1) → Derivation k K K) (c : Fin m → K)
    (hd : ∀ l j, d l (ζ j) = if j = l then 1 else 0)
    (hc : ∀ i, c i ∈ Algebra.adjoin k (Set.range ζ)) {x : K}
    (hx : x ∈ powerSeriesRing hk ζ hζ) :
    T3MinorDerivation.minorDerivation d c x ∈ powerSeriesRing hk ζ hζ :=
  apply_mem_powerSeriesRing_of_isPBasisFamily hk hξ ζ hζ _
    (fun l => T3MinorDerivation.minorDerivation_apply_mem_adjoin c hd hc l) hx

omit [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K] in
/-- **`ψ ∘ ζ` is positive.** An automorphism `φ` of `K` that keeps the values maps a positive family `ζ` to the positive family `φ⁻¹ ∘ ζ`. -/
theorem valuation_symm_lt_one (φ : K ≃ₐ[k] K) (hv : ∀ x, Valued.v (φ x) = Valued.v x)
    {σ : Type*} {ζ : σ → K} (hζ : ∀ i, Valued.v (ζ i) < 1) (i : σ) :
    Valued.v (φ.symm (ζ i)) < 1 := by
  rw [← hv (φ.symm (ζ i)), AlgEquiv.apply_symm_apply]
  exact hζ i

include hk in
/-- **Corollary A7.6, part 4, for `A = k[[ζ]]`.** Research note A7, Corollary A7.6, part 4. Let `φ` be an automorphism of `K` over `k` that keeps the values, let `ζ` be a positive rational coordinate system of `K`, and let `E` be an intermediate field of `K` over `k`. Let `D' ≠ 0` be a derivation that kills `E' = φ(E)` with `D'(k[[ζ]]) ⊆ k[[ζ]]`. Put `ψ = φ⁻¹` and `D = ψ ∘ D' ∘ φ`. Then `ψ ∘ ζ` is a positive rational coordinate system with `k[[ψ ∘ ζ]] = ψ(k[[ζ]])`, `D ≠ 0` kills `E`, and `D(k[[ψ ∘ ζ]]) ⊆ k[[ψ ∘ ζ]]`. -/
theorem exists_conj_powerSeries_line (φ : K ≃ₐ[k] K) (hv : ∀ x, Valued.v (φ x) = Valued.v x)
    (D' : Derivation k K K) {m : ℕ} {ζ : Fin (m + 1) → K}
    (hζr : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    (hζ : ∀ i, Valued.v (ζ i) < 1) (E : IntermediateField k K) (hD'0 : D' ≠ 0)
    (hD'E : ∀ e ∈ E.map (φ : K →ₐ[k] K), D' e = 0)
    (hD'A : ∀ f ∈ powerSeriesRing hk ζ hζ, D' f ∈ powerSeriesRing hk ζ hζ) :
    IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ (φ.symm ∘ ζ) ∧
      (powerSeriesRing hk ζ hζ).map (φ.symm : K →ₐ[k] K) =
        powerSeriesRing hk (fun i => φ.symm (ζ i)) (valuation_symm_lt_one φ hv hζ) ∧
      conjDerivation φ D' ≠ 0 ∧ (∀ e ∈ E, conjDerivation φ D' e = 0) ∧
      ∀ f ∈ powerSeriesRing hk (fun i => φ.symm (ζ i)) (valuation_symm_lt_one φ hv hζ),
        conjDerivation φ D' f ∈
          powerSeriesRing hk (fun i => φ.symm (ζ i)) (valuation_symm_lt_one φ hv hζ) := by
  have hvs : ∀ x, Valued.v (φ.symm x) = Valued.v x := fun x => by
    rw [← hv (φ.symm x), AlgEquiv.apply_symm_apply]
  have hmap := map_powerSeriesRing hk ζ hζ φ.symm hvs hk (valuation_symm_lt_one φ hv hζ)
  refine ⟨hζr.map_algEquiv φ.symm hvs, hmap, (conjDerivation_ne_zero_iff φ D').mpr hD'0,
    (conjDerivation_apply_eq_zero_iff φ D' E).mpr hD'E, fun f hf => ?_⟩
  rw [← hmap] at hf ⊢
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hf
  refine Subalgebra.mem_map.mpr ⟨D' a, hD'A a ha, ?_⟩
  change φ.symm (D' a) = φ.symm (D' (φ (φ.symm a)))
  rw [AlgEquiv.apply_symm_apply]

include hk in
/-- **Corollary A7.6, part 4, for `A = k[[ζ]]`, from the polynomial values.** The form of `exists_conj_powerSeries_line` with the hypothesis `D'(ζ_l) ∈ k[ζ]` of the file `T3PolynomialLineTransport` in the place of `D'(k[[ζ]]) ⊆ k[[ζ]]`. The field `K` has characteristic `p` and a finite `p`-basis `ξ`. Then `D'` maps `k[[ζ]]` into itself by continuity (`apply_mem_powerSeriesRing_of_isPBasisFamily`), and the claims of `exists_conj_powerSeries_line` hold. -/
theorem exists_conj_powerSeries_line_of_mem_adjoin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ξ : ι → K} (hξ : IsPBasisFamily p ξ) (φ : K ≃ₐ[k] K)
    (hv : ∀ x, Valued.v (φ x) = Valued.v x) (D' : Derivation k K K) {m : ℕ}
    {ζ : Fin (m + 1) → K} (hζr : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    (hζ : ∀ i, Valued.v (ζ i) < 1) (E : IntermediateField k K) (hD'0 : D' ≠ 0)
    (hD'E : ∀ e ∈ E.map (φ : K →ₐ[k] K), D' e = 0)
    (hD'ζ : ∀ l, D' (ζ l) ∈ Algebra.adjoin k (Set.range ζ)) :
    IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ (φ.symm ∘ ζ) ∧
      (powerSeriesRing hk ζ hζ).map (φ.symm : K →ₐ[k] K) =
        powerSeriesRing hk (fun i => φ.symm (ζ i)) (valuation_symm_lt_one φ hv hζ) ∧
      conjDerivation φ D' ≠ 0 ∧ (∀ e ∈ E, conjDerivation φ D' e = 0) ∧
      ∀ f ∈ powerSeriesRing hk (fun i => φ.symm (ζ i)) (valuation_symm_lt_one φ hv hζ),
        conjDerivation φ D' f ∈
          powerSeriesRing hk (fun i => φ.symm (ζ i)) (valuation_symm_lt_one φ hv hζ) :=
  exists_conj_powerSeries_line hk φ hv D' hζr hζ E hD'0 hD'E
    fun _ hf => apply_mem_powerSeriesRing_of_isPBasisFamily hk hξ ζ hζ D' hD'ζ hf

end Line

end T3PowerSeriesLine

end Singularity
