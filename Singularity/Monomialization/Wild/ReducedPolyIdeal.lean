/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.ReducedFactorization
import Singularity.Monomialization.Wild.ReducedPoly

/-!
# The reduced polynomial with the error in the ideal

Part 2 of item O3b of the plan for Statement M, for the second claim after Statement 16.5.6 of
Volume 10 of the handbook. In the setting of `exists_reducedPoly_of_comp`, suppose that the
expansion of the first claim has its error in the ideal `(x_1, ..., x_r)^N` of a ring `T` of
elements of absolute value at most `1` (`exists_residueSection_ideal`). Then for every order `N`
there are `ψ'_N` and `L` with the properties of `exists_reducedPoly_of_comp` and the exact identity

  `φ(u) ζ^L = φ_{n_0} u^{n_0} (ψ'_N(ζ) + ζ^L ∑_{|ν| = N} s_ν x^ν)`,

with `s_ν = ∑_n t_{n,ν} M_n`, every `t_{n,ν}` in `T` and every `M_n = u^{n - n_0} x^{β_n}` of
absolute value at most `1`. The polynomial `ψ'_N` depends on `N`.

The identity gives the monomial form of `ψ(U)` only in charts where `N` is large compared with
the exponents of `ψ'_N(ζ)` (`isMonomial_of_eq_mul_add_sum`, with the order of
`exists_div_mem_absVal_lt_one`). A form with one `ψ'` for all charts does not follow, since these
exponents are not bounded over the charts; it is the named input `HasReducedFactorization` of the
charts up and down.

## Main results

* `exists_sum_antidiagonalTuple_of_le`: a sum `∑_{|ν| = N'} s_ν x^ν` with `N ≤ N'` is a sum
  `∑_{|μ| = N} s'_μ x^μ` with the `s'_μ` in any ring containing the `s_ν` and the `x_i`.
* `exists_reducedPoly_of_comp_ideal`: the reduced polynomial of order `N` with the exact identity.
* `isMonomial_of_eq_mul_add_sum`: in a chart in which `ζ` is a unit, `P` and `β` are monomials,
  the `s_ν` are in the ring and every `x^ν / β` with `|ν| = N` is in the maximal ideal,
  `ψU ζ^L = P (β + ζ^L ∑_{|ν| = N} s_ν x^ν)` makes `ψU` a monomial.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal Finset

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Regroup

variable {n : ℕ} (x : Fin n → HahnSeries ℝ κ) {T : Subalgebra k (HahnSeries ℝ κ)}

/-- Multiplying `x^μ` by `x_i` adds `1` to the exponent of `x_i`. -/
theorem prod_pow_add_single_eq (μ : Fin n → ℕ) (i : Fin n) :
    ∏ j, x j ^ (μ + Pi.single i 1 : Fin n → ℕ) j = x i * ∏ j, x j ^ μ j := by
  classical
  simp only [Pi.add_apply, pow_add, prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [prod_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (mem_univ i) h)]
  simp

/-- A sum `∑_{|ν| = N + 1} s_ν x^ν` is a sum `∑_{|μ| = N} s'_μ x^μ`, with the `s'_μ` in any
subalgebra containing the `s_ν` and the `x_i`. -/
theorem exists_sum_antidiagonalTuple_succ (hx : ∀ i, x i ∈ T) {N : ℕ}
    (s : (Fin n → ℕ) → HahnSeries ℝ κ) (hs : ∀ ν, s ν ∈ T) :
    ∃ s' : (Fin n → ℕ) → HahnSeries ℝ κ, (∀ μ, s' μ ∈ T) ∧
      ∑ ν ∈ Nat.antidiagonalTuple n (N + 1), s ν * ∏ i, x i ^ ν i =
        ∑ μ ∈ Nat.antidiagonalTuple n N, s' μ * ∏ i, x i ^ μ i := by
  classical
  let w : (Fin n → ℕ) → HahnSeries ℝ κ := fun ν =>
    if h : ∃ i, ν i ≠ 0 then x h.choose else 1
  let π : (Fin n → ℕ) → Fin n → ℕ := fun ν =>
    if h : ∃ i, ν i ≠ 0 then ν - Pi.single h.choose 1 else ν
  have hwT : ∀ ν, w ν ∈ T := fun ν => by
    simp only [w]
    split_ifs
    exacts [hx _, T.one_mem]
  have hsplit : ∀ ν ∈ Nat.antidiagonalTuple n (N + 1),
      π ν ∈ Nat.antidiagonalTuple n N ∧ ∏ i, x i ^ ν i = w ν * ∏ i, x i ^ π ν i := by
    intro ν hν
    have hsum := Nat.mem_antidiagonalTuple.1 hν
    have h : ∃ i, ν i ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hsum
    have hi := h.choose_spec
    have hν' : ν = π ν + Pi.single h.choose 1 := by
      funext j
      simp only [π, dite_eq_left h, Pi.add_apply, Pi.sub_apply]
      by_cases hj : j = h.choose
      · subst hj
        simp only [Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hj]
    refine ⟨?_, ?_⟩
    · rw [Nat.mem_antidiagonalTuple]
      have h2 : ∑ i, ν i = ∑ i, π ν i + 1 := by
        conv_lhs => rw [hν']
        simp [sum_add_distrib]
      omega
    · conv_lhs => rw [hν']
      rw [prod_pow_add_single_eq]
      simp only [w, dite_eq_left h]
  refine ⟨fun μ => ∑ ν ∈ (Nat.antidiagonalTuple n (N + 1)).filter (fun ν => π ν = μ),
    s ν * w ν, fun μ => T.sum_mem fun ν _ => T.mul_mem (hs ν) (hwT ν), ?_⟩
  rw [← sum_fiberwise_of_maps_to (fun ν hν => (hsplit ν hν).1)]
  refine sum_congr rfl fun μ _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun ν hν => ?_
  obtain ⟨hνA, hνμ⟩ := mem_filter.1 hν
  rw [(hsplit ν hνA).2, hνμ]
  ring

/-- A sum `∑_{|ν| = N'} s_ν x^ν` with `N ≤ N'` is a sum `∑_{|μ| = N} s'_μ x^μ`, with the `s'_μ`
in any subalgebra containing the `s_ν` and the `x_i`. -/
theorem exists_sum_antidiagonalTuple_of_le (hx : ∀ i, x i ∈ T) {N N' : ℕ} (hNN' : N ≤ N')
    (s : (Fin n → ℕ) → HahnSeries ℝ κ) (hs : ∀ ν, s ν ∈ T) :
    ∃ s' : (Fin n → ℕ) → HahnSeries ℝ κ, (∀ μ, s' μ ∈ T) ∧
      ∑ ν ∈ Nat.antidiagonalTuple n N', s ν * ∏ i, x i ^ ν i =
        ∑ μ ∈ Nat.antidiagonalTuple n N, s' μ * ∏ i, x i ^ μ i := by
  induction N', hNN' using Nat.le_induction generalizing s with
  | base => exact ⟨s, hs, rfl⟩
  | succ N' _ ih =>
    obtain ⟨s₁, hs₁, he₁⟩ := exists_sum_antidiagonalTuple_succ x hx s hs
    obtain ⟨s', hs', he'⟩ := ih s₁ hs₁
    exact ⟨s', hs', he₁.trans he'⟩

end Regroup

section Reduced

variable [IsAlgClosed (HahnSeries ℝ κ)] {l : IntermediateField k (HahnSeries ℝ κ)}
  {C : Chart k κ} {u θ₁ : HahnSeries ℝ κ} {g : Fin C.r → ℤ} {e : ℕ} {m : Fin C.r}
  {φ : Polynomial l}

/-- **The reduced polynomial of order `N`** (item O3b part 2), over the field `l'` of an exchange
as in `exists_reducedPoly_of_comp_exact_of_exchange`. In the setting of
`exists_reducedPoly_of_comp`, let the expansion of the first claim have its error in the ideal
`(x_1, ..., x_r)^N` of a subalgebra `T` of elements of absolute value at most `1` containing the
`x_i`. Then for every `N` and `ε > 0` there are `ψ'` and `L` with the conclusions of
`exists_reducedPoly_of_comp` and the exact identity
`φ(u) ζ^L = φ_{n_0} u^{n_0} (ψ'(ζ) + ζ^L ∑_{|ν| = N} (∑_n t_{n,ν} M_n) x^ν)`, with every
`t_{n,ν} ∈ T` and every `M_n = u^{n - n_0} x^{β_n}` of absolute value at most `1`. -/
theorem exists_reducedPoly_of_comp_ideal_of_exchange (hC : IsMonomialChart l C) (hu : u ≠ 0)
    (he : 0 < e) (hker : ∀ b, absVal (adjMonomial C u b) = 1 ↔ ∃ t : ℤ, b = t • ((e : ℤ), -g))
    {l' : IntermediateField k (HahnSeries ℝ κ)} (hSl : ∀ x ∈ sectionRing C θ₁, x ∈ l')
    (ex : ℤ × (Fin C.r → ℤ) → ℤ)
    (hexl : ∀ b, adjMonomial C u b * adjMonomial C u ((e : ℤ), -g) ^ (-ex b) ∈ l')
    (hex : ∀ j : ℤ, ex (j • ((e : ℤ), -g)) = j) (hφ0 : φ ≠ 0)
    (hφ : ∀ n ∈ φ.support, Charts.IsMonomial C (φ.coeff n : HahnSeries ℝ κ))
    (hφu : (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u ≠ 0) (hθ₁ : absVal θ₁ ≤ 1)
    {T : Subalgebra k (HahnSeries ℝ κ)} (hT : ∀ y ∈ T, absVal y ≤ 1) (hzT : ∀ i, C.z i ∈ T)
    (hexp : ∀ f ∈ C.ring, ∀ N : ℕ,
      ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
        ∃ s : (Fin C.r → ℕ) → HahnSeries ℝ κ, (∀ ν, s ν ∈ T) ∧
          f = MvPolynomial.eval C.z c +
            ∑ ν ∈ Nat.antidiagonalTuple C.r N, s ν * ∏ i, C.z i ^ ν i)
    (N : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (ψ' : Polynomial l') (L : ℕ), ψ' ≠ 0 ∧
      (∀ j, absVal (ψ'.coeff j : HahnSeries ℝ κ) ≤ 1) ∧
      (∀ j, residue (ψ'.coeff j : HahnSeries ℝ κ) =
        (X ^ L * residualPoly C φ u g e).coeff j) ∧
      (∃ E : HahnSeries ℝ κ, absVal E < ε ∧
        (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u * adjMonomial C u ((e : ℤ), -g) ^ L =
          (φ.coeff (leastDominant φ u) : HahnSeries ℝ κ) * u ^ leastDominant φ u *
            (ψ'.map (algebraMap _ (HahnSeries ℝ κ))).eval (adjMonomial C u ((e : ℤ), -g)) *
              (1 + E)) ∧
      Multiset.card ((ψ'.map (algebraMap _ (HahnSeries ℝ κ))).roots.filter
          fun τ => absVal (τ - adjMonomial C u ((e : ℤ), -g)) < 1) =
        (residualPoly C φ u g e).rootMultiplicity (residue (adjMonomial C u ((e : ℤ), -g))) ∧
      ∃ (M : ℕ → HahnSeries ℝ κ) (t : ℕ → (Fin C.r → ℕ) → HahnSeries ℝ κ),
        (∀ n ∈ φ.support, absVal (M n) ≤ 1 ∧
          ∃ β : Fin C.r → ℤ, M n = adjMonomial C u ((n : ℤ) - leastDominant φ u, β)) ∧
        (∀ n ν, t n ν ∈ T) ∧
        (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u * adjMonomial C u ((e : ℤ), -g) ^ L =
          (φ.coeff (leastDominant φ u) : HahnSeries ℝ κ) * u ^ leastDominant φ u *
            ((ψ'.map (algebraMap _ (HahnSeries ℝ κ))).eval (adjMonomial C u ((e : ℤ), -g)) +
              adjMonomial C u ((e : ℤ), -g) ^ L *
                ∑ ν ∈ Nat.antidiagonalTuple C.r N,
                  (∑ n ∈ φ.support, t n ν * M n) * ∏ i, C.z i ^ ν i) := by
  classical
  have hz : ∀ i, absVal (C.z i) < 1 := hC.toIsRegularLocalChart.absVal_z_lt_one
  set ρ : ℝ≥0 := Finset.univ.sup fun i => absVal (C.z i)
  have hρ : ∀ i, absVal (C.z i) ≤ ρ := fun i => Finset.le_sup (f := fun i => absVal (C.z i))
    (Finset.mem_univ i)
  have hρ1 : ρ < 1 := (Finset.sup_lt_iff (by simp)).2 fun i _ => hz i
  have hexp' : ∀ f ∈ C.ring, ∀ ε : ℝ≥0, 0 < ε →
      ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
        absVal (f - MvPolynomial.eval C.z c) < ε ∧
        ∃ s : (Fin C.r → ℕ) → HahnSeries ℝ κ, (∀ ν, s ν ∈ T) ∧
          f - MvPolynomial.eval C.z c =
            ∑ ν ∈ Nat.antidiagonalTuple C.r N, s ν * ∏ i, C.z i ^ ν i := by
    intro f hf ε hε
    obtain ⟨K, hK⟩ := NNReal.exists_pow_lt_of_lt_one hε hρ1
    obtain ⟨c, hc, s, hs, hfe⟩ := hexp f hf (max N K)
    obtain ⟨s', hs', hss'⟩ := exists_sum_antidiagonalTuple_of_le C.z hzT (le_max_left N K) s hs
    refine ⟨c, hc, ?_, s', hs', by rw [hfe, add_sub_cancel_left, hss']⟩
    rw [hfe, add_sub_cancel_left]
    refine lt_of_le_of_lt ?_
      ((pow_le_pow_of_le_one zero_le hρ1.le (le_max_right N K)).trans_lt hK)
    refine absVal.map_sum_le fun ν hν => ?_
    rw [map_mul, map_prod]
    refine (mul_le_of_le_one_left zero_le (hT _ (hs ν))).trans ?_
    calc ∏ i, absVal (C.z i ^ ν i) ≤ ∏ i, ρ ^ ν i :=
          Finset.prod_le_prod fun i _ => by
            rw [map_pow]; exact pow_le_pow_left₀ zero_le (hρ i) _
      _ = ρ ^ ∑ i, ν i := Finset.prod_pow_eq_pow_sum _ _ _
      _ = ρ ^ max N K := by rw [Nat.mem_antidiagonalTuple.1 hν]
  obtain ⟨ψ', L, h0, h1, h2, h3, h4, f, c, M, -, hcQ, hM, hid⟩ :=
    exists_reducedPoly_of_comp_exact_of_exchange hC hu he hker hSl ex hexl hex hφ0 hφ hφu hθ₁
      (fun f c => ∃ s : (Fin C.r → ℕ) → HahnSeries ℝ κ, (∀ ν, s ν ∈ T) ∧
        f - MvPolynomial.eval C.z c =
          ∑ ν ∈ Nat.antidiagonalTuple C.r N, s ν * ∏ i, C.z i ^ ν i) hexp' hε
  choose t ht hte using hcQ
  refine ⟨ψ', L, h0, h1, h2, h3, h4, M, t, hM, ht, ?_⟩
  have hs : ∑ n ∈ φ.support, (f n - MvPolynomial.eval C.z (c n)) * M n =
      ∑ ν ∈ Nat.antidiagonalTuple C.r N, (∑ n ∈ φ.support, t n ν * M n) * ∏ i, C.z i ^ ν i := by
    simp only [hte, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun ν _ => sum_congr rfl fun n _ => by ring
  rw [hid, hs]

/-- **The reduced polynomial of order `N`** (item O3b part 2) for the exchanged field of a Bezout
pair, `exists_reducedPoly_of_comp_ideal_of_exchange` for `l' = exchangedFieldOut`. In the setting of
`exists_reducedPoly_of_comp`, let the expansion of the first claim have its error in the ideal
`(x_1, ..., x_r)^N` of a subalgebra `T` of elements of absolute value at most `1` containing the
`x_i`. Then for every `N` and `ε > 0` there are `ψ'` and `L` with the conclusions of
`exists_reducedPoly_of_comp` and the exact identity
`φ(u) ζ^L = φ_{n_0} u^{n_0} (ψ'(ζ) + ζ^L ∑_{|ν| = N} (∑_n t_{n,ν} M_n) x^ν)`, with every
`t_{n,ν} ∈ T` and every `M_n = u^{n - n_0} x^{β_n}` of absolute value at most `1`. -/
theorem exists_reducedPoly_of_comp_ideal (hC : IsMonomialChart l C) (hu : u ≠ 0) (he : 0 < e)
    (hker : ∀ b, absVal (adjMonomial C u b) = 1 ↔ ∃ t : ℤ, b = t • ((e : ℤ), -g))
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1) (hφ0 : φ ≠ 0)
    (hφ : ∀ n ∈ φ.support, Charts.IsMonomial C (φ.coeff n : HahnSeries ℝ κ))
    (hφu : (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u ≠ 0) (hθ₁ : absVal θ₁ ≤ 1)
    {T : Subalgebra k (HahnSeries ℝ κ)} (hT : ∀ y ∈ T, absVal y ≤ 1) (hzT : ∀ i, C.z i ∈ T)
    (hexp : ∀ f ∈ C.ring, ∀ N : ℕ,
      ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
        ∃ s : (Fin C.r → ℕ) → HahnSeries ℝ κ, (∀ ν, s ν ∈ T) ∧
          f = MvPolynomial.eval C.z c +
            ∑ ν ∈ Nat.antidiagonalTuple C.r N, s ν * ∏ i, C.z i ^ ν i)
    (N : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (ψ' : Polynomial (exchangedFieldOut C u g e m θ₁)) (L : ℕ), ψ' ≠ 0 ∧
      (∀ j, absVal (ψ'.coeff j : HahnSeries ℝ κ) ≤ 1) ∧
      (∀ j, residue (ψ'.coeff j : HahnSeries ℝ κ) =
        (X ^ L * residualPoly C φ u g e).coeff j) ∧
      (∃ E : HahnSeries ℝ κ, absVal E < ε ∧
        (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u * adjMonomial C u ((e : ℤ), -g) ^ L =
          (φ.coeff (leastDominant φ u) : HahnSeries ℝ κ) * u ^ leastDominant φ u *
            (ψ'.map (algebraMap _ (HahnSeries ℝ κ))).eval (adjMonomial C u ((e : ℤ), -g)) *
              (1 + E)) ∧
      Multiset.card ((ψ'.map (algebraMap _ (HahnSeries ℝ κ))).roots.filter
          fun τ => absVal (τ - adjMonomial C u ((e : ℤ), -g)) < 1) =
        (residualPoly C φ u g e).rootMultiplicity (residue (adjMonomial C u ((e : ℤ), -g))) ∧
      ∃ (M : ℕ → HahnSeries ℝ κ) (t : ℕ → (Fin C.r → ℕ) → HahnSeries ℝ κ),
        (∀ n ∈ φ.support, absVal (M n) ≤ 1 ∧
          ∃ β : Fin C.r → ℤ, M n = adjMonomial C u ((n : ℤ) - leastDominant φ u, β)) ∧
        (∀ n ν, t n ν ∈ T) ∧
        (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u * adjMonomial C u ((e : ℤ), -g) ^ L =
          (φ.coeff (leastDominant φ u) : HahnSeries ℝ κ) * u ^ leastDominant φ u *
            ((ψ'.map (algebraMap _ (HahnSeries ℝ κ))).eval (adjMonomial C u ((e : ℤ), -g)) +
              adjMonomial C u ((e : ℤ), -g) ^ L *
                ∑ ν ∈ Nat.antidiagonalTuple C.r N,
                  (∑ n ∈ φ.support, t n ν * M n) * ∏ i, C.z i ^ ν i) :=
  exists_reducedPoly_of_comp_ideal_of_exchange hC hu he hker
    (fun _ => mem_exchangedFieldOut_of_mem_sectionRing) (fun b => exchangedExp g e m b.1 b.2)
    (adjMonomial_mul_zpow_mem_exchangedFieldOut hC.z_ne_zero hu hAB) (exchangedExp_zsmul hAB)
    hφ0 hφ hφu hθ₁ hT hzT hexp N hε

end Reduced

section Monomial

variable {F : IntermediateField k (HahnSeries ℝ κ)} {D : Chart k κ}

/-- **The monomial step at order `N`.** If `ψU ζ^L = P (β + ζ^L ∑_{|ν| = N} s_ν x^ν)` in a regular
local chart `D` in which `ζ` is a unit, `P` and `β` are monomials, the `s_ν` lie in `R_D`, and
every `x^ν / β` with `|ν| = N` lies in `R_D` with absolute value less than `1` (as given by
`exists_div_mem_absVal_lt_one` for `N` large), then `ψU` is a monomial of `D`. -/
theorem isMonomial_of_eq_mul_add_sum (hD : IsRegularLocalChart F D) {ψU P β ζ : HahnSeries ℝ κ}
    {L n N : ℕ} {x : Fin n → HahnSeries ℝ κ} {s : (Fin n → ℕ) → HahnSeries ℝ κ}
    (hfac : ψU * ζ ^ L =
      P * (β + ζ ^ L * ∑ ν ∈ Nat.antidiagonalTuple n N, s ν * ∏ i, x i ^ ν i))
    (hζ : IsUnitIn D.ring ζ) (hP : Charts.IsMonomial D P) (hβ : Charts.IsMonomial D β)
    (hs : ∀ ν ∈ Nat.antidiagonalTuple n N, s ν ∈ D.ring)
    (hx : ∀ ν ∈ Nat.antidiagonalTuple n N,
      (∏ i, x i ^ ν i) / β ∈ D.ring ∧ absVal ((∏ i, x i ^ ν i) / β) < 1) :
    Charts.IsMonomial D ψU := by
  have hA := hD.model.2.2.2
  have hζ1 : absVal ζ = 1 := ((isUnitIn_localRing_iff hA).1 hζ).2
  have heq : (ζ ^ L * ∑ ν ∈ Nat.antidiagonalTuple n N, s ν * ∏ i, x i ^ ν i) / β =
      ∑ ν ∈ Nat.antidiagonalTuple n N, ζ ^ L * s ν * ((∏ i, x i ^ ν i) / β) := by
    rw [mul_sum, sum_div]
    exact sum_congr rfl fun ν _ => by ring
  refine isMonomial_of_eq_mul_add hD hfac hζ hP hβ ?_ ?_
  · rw [heq]
    exact sum_mem fun ν hν => mul_mem (mul_mem (pow_mem hζ.1 L) (hs ν hν)) (hx ν hν).1
  · rw [heq]
    refine absVal.map_sum_lt one_ne_zero fun ν hν => ?_
    rw [map_mul, map_mul, map_pow, hζ1, one_pow, one_mul]
    exact (mul_le_of_le_one_left zero_le (absVal_le_one_of_mem_localRing hA (hs ν hν))).trans_lt
      (hx ν hν).2

end Monomial

end Singularity.Monomialization
