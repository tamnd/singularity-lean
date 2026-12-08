/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Singularity.Algebra.HilbertSamuelDegree
import Singularity.Algebra.Regular
import Singularity.Monomialization.Valuation.Abhyankar
import Singularity.Valuation.CompositeValuation

/-!
# Abhyankar's inequality, the local form

Theorem 4.3.2 of Volume 10 of the handbook, Step 3 of the proof. Let `(R, 𝔪)` be a Noetherian local domain with fraction field `K`, and let `v` be a valuation of `K` that dominates `R`. Then `rr(v) + trdeg_{R/𝔪} κ_v ≤ dim R` [Abh56, Theorem 1].

The proof follows the book. Take `γ_1, ..., γ_r` in `Γ_v`, independent over `ℤ`, and `β_1, ..., β_s` in `κ_v`, algebraically independent over `R/𝔪`. There are two cases.

* Case B: each nonzero `z ∈ R` has `v(𝔪^N) > v(z)` for some `N`. Write `γ_i = v(g_i)` and `β_j` the residue of `b_j ∈ O_v`, and clear the denominators of the `g_i` and `b_j` with one `D ∈ R`. For each `n`, this gives `(n + 1)^(r + s)` monomials `e_κ` in `R`. The values `v(e_κ)` depend only on the exponents of the `g_i`, and two monomials of the same value differ by a unit of `O_v` whose residue is a monomial in the `β_j`. The monomials of the same value stay independent modulo a deep power of `𝔪`, and those of distinct values form a chain. So `ℓ(R / 𝔪^(c n)) ≥ (n + 1)^(r + s)` for a fixed `c`, and the degree of the Hilbert-Samuel polynomial gives `r + s ≤ dim R`.
* Case A: some nonzero `z ∈ R` has `v(z) < v(𝔪^N)` for all `N`. The elements of this kind form a prime `𝔮` of `R` with `0 < 𝔮 < 𝔪`. The valuation `v` splits into a coarsening `w` that dominates `R_𝔮` and a valuation `v̄` of `κ_w` that dominates `R / 𝔮`. Induction on the dimension, applied to `R_𝔮` and `R / 𝔮`, gives the inequality, since `ht 𝔮 + dim R / 𝔮 ≤ dim R`.

## Main results

* `Singularity.Monomialization.card_le_length_quotient`: a chain of elements of `R`, ordered by value, gives a lower bound on a length.
* `Singularity.Monomialization.natCast_le_ringKrullDim_of_pow_le_length`: if `ℓ(R / 𝔪^(c n)) ≥ (n + 1)^k` for all `n ≥ 1`, then `k ≤ dim R`.
* `Singularity.Monomialization.natCast_add_le_ringKrullDim_of_forall_exists`, `Singularity.Monomialization.rank_add_trdeg_le_of_forall_exists`: Case B.
* `Singularity.Monomialization.rank_add_trdeg_le_of_exists`: Case A, from the inequality in lower dimension.
* `Singularity.Monomialization.rank_add_trdeg_le_of_ringKrullDim_le`: the induction on the dimension, `rk Γ_v + trdeg_{R/𝔪} κ_v ≤ n` when `dim R ≤ n`.
* `Singularity.Monomialization.exists_valuationRationalRank_add_trdeg_le_ringKrullDim`: Theorem 4.3.2, the local form.

## References

* [Abh56] S. Abhyankar, *On the valuations centered in a local domain*, Theorem 1.
* [AM69] M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Theorem 11.14.
-/

open IsLocalRing Filter Polynomial Module

universe u

namespace Singularity.Monomialization

section Chain

variable {R : Type*} [CommRing R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Let `v` be a valuation on `R` and `J` an ideal with `v(a) < g` on `J`. Then `v(a) < g^(n + 1)` on `J^(n + 1)`. -/
theorem valuation_lt_pow_of_mem_pow (v : Valuation R Γ₀) {J : Ideal R} {g : Γ₀}
    (hJ : ∀ a ∈ J, v a < g) : ∀ n : ℕ, ∀ a ∈ J ^ (n + 1), v a < g ^ (n + 1)
  | 0 => by simpa using hJ
  | n + 1 => fun a ha => by
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => v.map_add_lt hx hy)
    have h1 := valuation_lt_pow_of_mem_pow v hJ n x hx
    have h2 := hJ y hy
    have hg : g ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h2)
    rw [map_mul, pow_succ _ (n + 1)]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1 h2.le zero_le (zero_lt_iff.mpr hg)

/-- **The chain of values.** Let `v` be a valuation on `R` with `v ≤ 1`, let `e_t` for `t ∈ T` be elements of `R` with `v(e_t) ≠ 0`, and let `I` be an ideal. Assume that `v(e_t - y - w) ≥ v(e_t)` for each `w ∈ I` and each `y` in the ideal of the `e_{t'}` with `t' ≠ t` of the same value. Then `|T| ≤ ℓ(R / I)`. For the proof, add to `I` an element `e_t` of least value, and use induction on `T`. -/
theorem card_le_length_quotient (v : Valuation R Γ₀) (hv : ∀ a, v a ≤ 1) {ι : Type*}
    [DecidableEq ι] (e : ι → R) (T : Finset ι) : ∀ (I : Ideal R), (∀ t ∈ T, v (e t) ≠ 0) →
    (∀ t ∈ T, ∀ w ∈ I, ∀ y ∈ Ideal.span (e '' {t' | t' ∈ T ∧ t' ≠ t ∧ v (e t') = v (e t)}),
      v (e t) ≤ v (e t - y - w)) →
    (T.card : ℕ∞) ≤ Module.length R (R ⧸ I) := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro I h0 h
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  obtain ⟨t₀, ht₀, hmin⟩ := T.exists_min_image (fun t => v (e t)) hT
  set I' := I ⊔ Ideal.span {e t₀}
  have hlt : I < I' := by
    refine lt_of_le_of_ne le_sup_left fun hI => h0 t₀ ht₀ ?_
    have hmem : e t₀ ∈ I := hI ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have := h t₀ ht₀ (e t₀) hmem 0 (Submodule.zero_mem _)
    rwa [sub_zero, sub_self, map_zero, le_zero_iff] at this
  have hIH := ih (T.erase t₀) (Finset.erase_ssubset ht₀) I'
    (fun t ht => h0 t (Finset.mem_of_mem_erase ht)) ?_
  · rw [← Finset.card_erase_add_one ht₀, Nat.cast_add, Nat.cast_one, Module.length_quotient]
    rw [Module.length_quotient] at hIH
    exact (add_le_add hIH le_rfl).trans (Order.coheight_add_one_le hlt)
  intro t ht w' hw' y hy
  obtain ⟨htt₀, htT⟩ := Finset.mem_erase.mp ht
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hw'
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hsub : e '' {t' | t' ∈ T.erase t₀ ∧ t' ≠ t ∧ v (e t') = v (e t)} ⊆
      e '' {t' | t' ∈ T ∧ t' ≠ t ∧ v (e t') = v (e t)} :=
    Set.image_mono fun t' ⟨h1, h2, h3⟩ => ⟨Finset.mem_of_mem_erase h1, h2, h3⟩
  by_cases heq : v (e t₀) = v (e t)
  · have hy' : y + a * e t₀ ∈ Ideal.span (e '' {t' | t' ∈ T ∧ t' ≠ t ∧ v (e t') = v (e t)}) :=
      Ideal.add_mem _ (Ideal.span_mono hsub hy)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t₀, ⟨ht₀, Ne.symm htt₀, heq⟩, rfl⟩))
    have := h t htT w hw _ hy'
    rwa [show e t - y - (w + a * e t₀) = e t - (y + a * e t₀) - w by ring]
  · have hlt' : v (e t₀) < v (e t) := lt_of_le_of_ne (hmin t htT) heq
    have h1 := h t htT w hw y (Ideal.span_mono hsub hy)
    have h2 : v (a * e t₀) < v (e t - y - w) := by
      rw [map_mul]
      calc v a * v (e t₀) ≤ v (e t₀) := mul_le_of_le_one_left' (hv a)
        _ < v (e t) := hlt'
        _ ≤ _ := h1
    rw [show e t - y - (w + a * e t₀) = (e t - y - w) - a * e t₀ by ring,
      Valuation.map_sub_eq_of_lt_left _ h2]
    exact h1

/-- Let `v ≤ 1` be a valuation on `R` and `J` an ideal with `v(a) ≤ g` on `J`. Then `v(a) ≤ g^N` on `J^N`. -/
theorem valuation_le_pow_of_mem_pow (v : Valuation R Γ₀) (hv : ∀ a, v a ≤ 1) {J : Ideal R}
    {g : Γ₀} (hJ : ∀ a ∈ J, v a ≤ g) : ∀ N : ℕ, ∀ a ∈ J ^ N, v a ≤ g ^ N
  | 0 => fun a _ => by simpa using hv a
  | N + 1 => fun a ha => by
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · rw [map_mul, pow_succ]
      exact mul_le_mul' (valuation_le_pow_of_mem_pow v hv hJ N x hx) (hJ y hy)
    · exact (v.map_add x y).trans (max_le hx hy)


end Chain

section Growth

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

open Singularity.Algebra in
/-- **The growth of the lengths.** Let `(R, 𝔪)` be a Noetherian local ring and let `c ≥ 1`. If `ℓ(R / 𝔪^(c n)) ≥ (n + 1)^k` for all `n ≥ 1`, then `k ≤ dim R`. The Hilbert-Samuel function of `𝔪^c` is eventually a polynomial of degree `dim R`, and `n^k` is not bounded by a polynomial of smaller degree. -/
theorem natCast_le_ringKrullDim_of_pow_le_length {c k : ℕ} (hc : 1 ≤ c)
    (h : ∀ n, 1 ≤ n → (((n + 1) ^ k : ℕ) : ℕ∞) ≤ Module.length R (R ⧸ maximalIdeal R ^ (c * n))) :
    (k : WithBot ℕ∞) ≤ ringKrullDim R := by
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast R
  rw [hd]
  by_contra hlt
  have hdk : d < k := by exact_mod_cast not_le.mp hlt
  have hpoly := (isEventuallyPolynomial_hilbertSamuel_iff_ringKrullDim_le (I := maximalIdeal R ^ c)
    (k := c) le_rfl (Ideal.pow_le_self (by omega)) d).mpr hd.le
  have hle : ∀ᶠ n : ℕ in atTop,
      (1 : ℤ) * (n : ℤ) ^ k ≤ ((hilbertSamuel (maximalIdeal R ^ c) R n).toNat : ℤ) := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hne := length_quotient_sup_pow_ne_top (maximalIdeal R) ⊥ (c * n)
    rw [bot_sup_eq] at hne
    have h2 := h n hn
    rw [← ENat.natCast_toNat hne, Nat.cast_le] at h2
    rw [hilbertSamuel_self_eq_length, ← pow_mul, one_mul]
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ n) k).trans h2
  obtain ⟨P, hP, hPe⟩ := (isEventuallyPolynomial_mul_pow 1 k).of_le hpoly
    (Eventually.of_forall fun n => by positivity) hle
  have hPX : (X ^ k : ℚ[X]) = P := eq_of_eventually_eval_eq (hPe.mono fun n hn => by
    rw [← hn]
    simp)
  rw [← hPX, degree_X_pow] at hP
  have : k < d + 1 := by exact_mod_cast hP
  omega

end Growth

section CaseB

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (V : ValuationSubring K)
  [Algebra R V] [IsScalarTower R V K] [IsLocalHom (algebraMap R V)]

omit [IsDomain R] in
/-- **Case B of Step 3.** Let `(R, 𝔪)` be a Noetherian local domain with fraction field `K`, and let `v` be a valuation of `K` that dominates `R`. Assume that each nonzero `z ∈ R` has `v(𝔪^N) > v(z)` for some `N`. Let `γ_1, ..., γ_r` in `Γ_v` be independent over `ℤ`, and `β_1, ..., β_s` in `κ_v` be algebraically independent over `R/𝔪`. Then `r + s ≤ dim R`. -/
theorem natCast_add_le_ringKrullDim_of_forall_exists
    (hB : ∀ z : R, z ≠ 0 → ∃ N : ℕ, ∀ w ∈ maximalIdeal R ^ N,
      V.valuation (algebraMap R K w) < V.valuation (algebraMap R K z))
    {ι σ : Type*} [Fintype ι] [Fintype σ] (γ : ι → V.ValueGroupˣ)
    (hγ : LinearIndependent ℤ (fun i => Additive.ofMul (γ i)))
    (β : σ → ResidueField V) (hβ : AlgebraicIndependent (ResidueField R) β) :
    ((Fintype.card ι + Fintype.card σ : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
  classical
  -- Elements `g_i` of `K` of value `γ_i`, and units `b_j` of `O_v` of residue `β_j`.
  choose g hg using fun i => V.valuation_surjective (γ i : V.ValueGroup)
  choose b hb using fun j => residue_surjective (R := V) (β j)
  have hbu : ∀ j, IsUnit (b j) := fun j =>
    (residue_ne_zero_iff_isUnit (b j)).mp (by rw [hb]; exact hβ.ne_zero j)
  have hvb : ∀ j, V.valuation (b j : K) = 1 := fun j => (V.valuation_eq_one_iff (b j)).mp (hbu j)
  have hg0 : ∀ i, g i ≠ 0 := fun i h => (γ i).ne_zero (by rw [← hg i, h, map_zero])
  have hb0 : ∀ j, (b j : K) ≠ 0 := fun j h => by simpa [h] using hvb j
  -- A common denominator `D`, with `G_k = D f_k`.
  set f : ι ⊕ σ → K := Sum.elim g fun j => (b j : K)
  have hf0 : ∀ k, f k ≠ 0 := by
    rintro (i | j)
    exacts [hg0 i, hb0 j]
  obtain ⟨⟨D, hD⟩, hDf⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ f
  choose G hG using fun k => RingHom.mem_rangeS.mp (hDf k (Finset.mem_univ k))
  have hd0 : algebraMap R K D ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hD
  have hGd : ∀ k, algebraMap R K (G k) = algebraMap R K D * f k := fun k => by
    rw [hG k, Algebra.smul_def]
  -- The valuation `w` of `R`, with `w ≤ 1`.
  set w : Valuation R V.ValueGroup := V.valuation.comap (algebraMap R K)
  have hw : ∀ a, w a = V.valuation (algebraMap R K a) := fun a => rfl
  have hw1 : ∀ a, w a ≤ 1 := fun a => by
    rw [hw, IsScalarTower.algebraMap_apply R V K]
    exact V.valuation_le_one _
  -- The element `z = ∏ G_k D` and the exponent `N` of the hypothesis.
  set z : R := ∏ k, G k * D
  have hz0 : z ≠ 0 := by
    intro h
    have : algebraMap R K z = 0 := by rw [h, map_zero]
    simp only [z, map_prod, map_mul, hGd] at this
    exact Finset.prod_ne_zero_iff.mpr (fun k _ => mul_ne_zero (mul_ne_zero hd0 (hf0 k)) hd0) this
  obtain ⟨N, hN⟩ := hB z hz0
  refine natCast_le_ringKrullDim_of_pow_le_length (c := N + 1) (by omega) fun n hn => ?_
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  -- The monomials `e_κ` and their values.
  set e : (ι ⊕ σ → Fin (n + 2)) → R := fun κ => ∏ k, G k ^ (κ k : ℕ) * D ^ (n + 1 - κ k)
  have hpow : ∀ (x : K) (a : Fin (n + 2)), (algebraMap R K D * x) ^ (a : ℕ) *
      algebraMap R K D ^ (n + 1 - a) = algebraMap R K D ^ (n + 1) * x ^ (a : ℕ) := by
    intro x a
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.isLt)]
  have he : ∀ κ, algebraMap R K (e κ) = (∏ _k : ι ⊕ σ, algebraMap R K D ^ (n + 1)) *
      ((∏ i, g i ^ (κ (.inl i) : ℕ)) * ∏ j, (b j : K) ^ (κ (.inr j) : ℕ)) := fun κ => by
    simp only [e, map_prod, map_mul, map_pow, hGd, hpow]
    simp only [Finset.prod_mul_distrib, Fintype.prod_sum_type]
    rfl
  set C := V.valuation (∏ _k : ι ⊕ σ, algebraMap R K D ^ (n + 1))
  have hC : C ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hd0
  have hve : ∀ κ, w (e κ) = C * ((∏ i, γ i ^ (κ (.inl i) : ℕ) : V.ValueGroupˣ) : V.ValueGroup) :=
    fun κ => by
      have h1 : V.valuation (∏ i, g i ^ (κ (.inl i) : ℕ)) =
          ((∏ i, γ i ^ (κ (.inl i) : ℕ) : V.ValueGroupˣ) : V.ValueGroup) := by
        simp only [map_prod, map_pow, hg, Units.coe_prod, Units.val_pow_eq_pow_val]
      have h2 : V.valuation (∏ j, (b j : K) ^ (κ (.inr j) : ℕ)) = 1 := by
        simp only [map_prod, map_pow, hvb, one_pow, Finset.prod_const_one]
      rw [hw, he, map_mul, map_mul, h1, h2, mul_one]
  have hinj : ∀ κ κ', w (e κ) = w (e κ') → ∀ i, κ (.inl i) = κ' (.inl i) := by
    intro κ κ' hκ i
    rw [hve, hve] at hκ
    have h1 := Units.val_injective (mul_left_cancel₀ hC hκ)
    have h2 := injective_prod_pow_of_linearIndependent hγ
      (a₁ := Finsupp.equivFunOnFinite.symm fun i => (κ (.inl i) : ℕ))
      (a₂ := Finsupp.equivFunOnFinite.symm fun i => (κ' (.inl i) : ℕ)) (by
        simp only [Finsupp.prod_fintype _ _ (fun i => pow_zero _),
          Finsupp.coe_equivFunOnFinite_symm]
        exact h1)
    exact Fin.ext (by simpa using DFunLike.congr_fun h2 i)
  -- Two combinations of monomials of the same value differ by a unit of `O_v`.
  have hkey : ∀ κ (l : (ι ⊕ σ → Fin (n + 2)) →₀ R), l κ = 1 →
      (∀ κ' ∈ l.support, ∀ i, κ' (.inl i) = κ (.inl i)) →
      w (Finsupp.linearCombination R e l) = w (e κ) := by
    intro κ l hl hsupp
    set S : V := ∑ κ' ∈ l.support, algebraMap R V (l κ') * ∏ j, b j ^ (κ' (.inr j) : ℕ)
    have hSK : (S : K) = ∑ κ' ∈ l.support,
        algebraMap R K (l κ') * ∏ j, (b j : K) ^ (κ' (.inr j) : ℕ) := by
      change V.subtype S = _
      simp only [S, map_sum, map_mul, map_prod, map_pow, IsScalarTower.algebraMap_apply R V K]
      rfl
    have hS : algebraMap R K (Finsupp.linearCombination R e l) =
        (∏ _k : ι ⊕ σ, algebraMap R K D ^ (n + 1)) *
          (∏ i, g i ^ (κ (.inl i) : ℕ)) * (S : K) := by
      rw [hSK, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ' hκ' => ?_
      rw [smul_eq_mul, map_mul, he κ']
      simp only [hsupp κ' hκ']
      ring
    have hSu : IsUnit S := by
      rw [← residue_ne_zero_iff_isUnit]
      set P : MvPolynomial σ (ResidueField R) := ∑ κ' ∈ l.support,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (κ' (.inr j) : ℕ))
          (residue R (l κ'))
      have hPS : MvPolynomial.aeval β P = residue V S := by
        simp only [P, S, map_sum, map_mul, map_prod, map_pow, MvPolynomial.aeval_monomial, hb,
          ResidueField.algebraMap_residue]
        refine Finset.sum_congr rfl fun κ' _ => ?_
        rw [Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
        simp
      have hP1 : P.coeff (Finsupp.equivFunOnFinite.symm fun j => (κ (.inr j) : ℕ)) = 1 := by
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single κ]
        · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, hl, map_one]
        · intro κ' hκ' hne
          rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
          intro heq
          exfalso
          apply hne
          funext k
          rcases k with i | j
          · exact hsupp κ' hκ' i
          · exact Fin.ext (by simpa using DFunLike.congr_fun heq j)
        · intro h
          exact absurd (Finsupp.mem_support_iff.mpr (by rw [hl]; exact one_ne_zero)) h
      have hP : P ≠ 0 := by
        intro hP0
        rw [hP0] at hP1
        simp at hP1
      rw [← hPS]
      exact fun h => hP ((injective_iff_map_eq_zero _).mp hβ P h)
    rw [hw, hw, hS, he κ, map_mul, map_mul, map_mul, map_mul, (V.valuation_eq_one_iff S).mp hSu,
      map_prod (V.valuation) (fun j => (b j : K) ^ (κ (.inr j) : ℕ))]
    simp [hvb]
  -- The cofactor of `e_κ` in `z^(n + 1)`.
  have hcof : ∀ κ, e κ * ∏ k, G k ^ (n + 1 - κ k) * D ^ (κ k : ℕ) = z ^ (n + 1) := by
    intro κ
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hle := Nat.lt_succ_iff.mp (κ k).isLt
    calc G k ^ (κ k : ℕ) * D ^ (n + 1 - κ k) * (G k ^ (n + 1 - κ k) * D ^ (κ k : ℕ))
        = G k ^ ((κ k : ℕ) + (n + 1 - κ k)) * D ^ ((κ k : ℕ) + (n + 1 - κ k)) := by ring
      _ = (G k * D) ^ (n + 1) := by rw [Nat.add_sub_of_le hle, mul_pow]
  -- The elements of `𝔪^((N + 1)(n + 1))` have value less than each `w(e_κ)`.
  have hdeep : ∀ κ, ∀ a ∈ maximalIdeal R ^ ((N + 1) * (n + 1)), w a < w (e κ) := by
    intro κ a ha
    have hmem : a ∈ (maximalIdeal R ^ N) ^ (n + 1) := by
      rw [← pow_mul]
      exact Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (Nat.le_succ N)) ha
    refine lt_of_lt_of_le (valuation_lt_pow_of_mem_pow w (g := w z) (fun a ha => hN a ha) n a hmem) ?_
    rw [← map_pow, ← hcof κ, map_mul]
    exact mul_le_of_le_one_right' (hw1 _)
  have hcard : (Finset.univ : Finset (ι ⊕ σ → Fin (n + 2))).card =
      (n + 1 + 1) ^ (Fintype.card ι + Fintype.card σ) := by
    simp [Finset.card_univ, Fintype.card_sum]
  rw [← hcard]
  refine card_le_length_quotient w hw1 e Finset.univ _ (fun κ _ => ?_) (fun κ _ a ha y hy => ?_)
  · rw [hve]
    exact mul_ne_zero hC (Units.ne_zero _)
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).mp hy
  have hlκ : l κ = 0 := (Finsupp.mem_supported' R l).mp hl κ fun h => h.2.1 rfl
  have hsub : Finsupp.linearCombination R e (Finsupp.single κ 1 - l) =
      e κ - Finsupp.linearCombination R e l := by
    rw [map_sub, Finsupp.linearCombination_single, one_smul]
  have h1 := hkey κ (Finsupp.single κ 1 - l) (by simp [hlκ]) (by
    intro κ' hκ' i
    by_cases hκκ' : κ' = κ
    · rw [hκκ']
    have hlκ' : l κ' ≠ 0 := by
      intro h0
      apply Finsupp.mem_support_iff.mp hκ'
      simp [Ne.symm hκκ', h0]
    have hmem : κ' ∈ {t' | t' ∈ Finset.univ ∧ t' ≠ κ ∧ w (e t') = w (e κ)} := by
      by_contra hn
      exact hlκ' ((Finsupp.mem_supported' R l).mp hl κ' hn)
    exact hinj κ' κ hmem.2.2 i)
  rw [hsub] at h1
  rw [Valuation.map_sub_eq_of_lt_left _ (h1 ▸ hdeep κ a ha), h1]

omit [IsDomain R] in
/-- **Case B of Step 3, with cardinals.** Under the hypothesis of Case B, if `dim R ≤ n`, then `rk Γ_v + trdeg_{R/𝔪} κ_v ≤ n`, with the rank over `ℤ`. A linearly independent set and an algebraically independent set are finite, by `Singularity.Monomialization.natCast_add_le_ringKrullDim_of_forall_exists`, and their sizes add up to at most `n`. -/
theorem rank_add_trdeg_le_of_forall_exists
    (hB : ∀ z : R, z ≠ 0 → ∃ N : ℕ, ∀ w ∈ maximalIdeal R ^ N,
      V.valuation (algebraMap R K w) < V.valuation (algebraMap R K z))
    {n : ℕ} (hn : ringKrullDim R ≤ n) :
    Module.rank ℤ (Additive V.ValueGroupˣ) + Algebra.trdeg (ResidueField R) (ResidueField V) ≤ n := by
  have key : ∀ (s : Finset (Additive V.ValueGroupˣ)) (t : Finset (ResidueField V)),
      LinearIndepOn ℤ id (s : Set (Additive V.ValueGroupˣ)) →
      AlgebraicIndepOn (ResidueField R) id (t : Set (ResidueField V)) → s.card + t.card ≤ n := by
    intro s t hs ht
    have h := natCast_add_le_ringKrullDim_of_forall_exists V hB
      (fun i : s => Additive.toMul (i : Additive V.ValueGroupˣ)) hs
      (fun j : t => (j : ResidueField V)) ht
    rw [Fintype.card_coe, Fintype.card_coe] at h
    exact_mod_cast h.trans hn
  rw [Module.rank_def, Algebra.trdeg]
  refine Singularity.ciSup_add_ciSup_le_of_forall Cardinal.bddAbove_of_small
    Cardinal.bddAbove_of_small ?_
  rintro ⟨s, hs⟩ ⟨t, ht⟩
  change Cardinal.mk s + Cardinal.mk t ≤ _
  have hsfin : s.Finite := by
    by_contra hinf
    obtain ⟨s', hs's, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have h := key s' ∅ (hs.mono hs's) (AlgebraicIndependent.mono (by simp) ht)
    simp [hcard] at h
  have htfin : t.Finite := by
    by_contra hinf
    obtain ⟨t', ht't, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have h := key ∅ t' (hs.mono (by simp)) (AlgebraicIndependent.mono ht't ht)
    simp [hcard] at h
  obtain ⟨s', rfl⟩ := hsfin.exists_finset_coe
  obtain ⟨t', rfl⟩ := htfin.exists_finset_coe
  simp only [Finset.coe_sort_coe, Cardinal.mk_coe_finset]
  exact_mod_cast key s' t' hs ht

end CaseB

section Rank

open Cardinal

/-- For a subgroup `N` of a commutative group `G`, `rk G ≤ rk N + rk (G / N)`, with the ranks over `ℤ`. -/
theorem rank_le_rank_add_rank_quotient {G : Type*} [CommGroup G] (N : Subgroup G) :
    Module.rank ℤ (Additive G) ≤ Module.rank ℤ (Additive N) + Module.rank ℤ (Additive (G ⧸ N)) := by
  set f := (MonoidHom.toAdditive (QuotientGroup.mk' N)).toIntLinearMap
  set i := (MonoidHom.toAdditive N.subtype).toIntLinearMap
  have hker : LinearMap.ker f = LinearMap.range i := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx
      have hx' : Additive.toMul x ∈ N := (QuotientGroup.eq_one_iff _).mp hx
      exact ⟨Additive.ofMul ⟨_, hx'⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact (QuotientGroup.eq_one_iff _).mpr (Additive.toMul y).2
  have hi : Function.Injective i := N.subtype_injective
  rw [← LinearMap.rank_range_add_rank_ker f, hker, rank_range_of_injective i hi]
  exact (add_comm _ _).le.trans (add_le_add le_rfl (Submodule.rank_le _))

/-- Isomorphic groups have the same rank over `ℤ`. -/
theorem rank_eq_of_mulEquiv {G H : Type u} [CommGroup G] [CommGroup H] (e : G ≃* H) :
    Module.rank ℤ (Additive G) = Module.rank ℤ (Additive H) :=
  (MulEquiv.toAdditive e).toIntLinearEquiv.rank_eq

/-- The value group of the valuation ring of a valuation `v` of a field is the value group of `v`. -/
theorem nonempty_mulEquiv_valueGroup_valuationSubring {F : Type*} [Field F] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) :
    Nonempty (v.valuationSubring.ValueGroupˣ ≃* (v : F →*₀ Γ).valueGroup) := by
  set A := v.valuationSubring
  let a : Fˣ →* A.ValueGroupˣ := Units.map A.valuation.toMonoidWithZeroHom.toMonoidHom
  let b : Fˣ →* Γˣ := Units.map v.toMonoidWithZeroHom.toMonoidHom
  have ha : Function.Surjective a := by
    intro γ
    obtain ⟨x, hx⟩ := A.valuation_surjective γ
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact γ.ne_zero (by rw [← hx, map_zero])
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩
  have hker : a.ker = b.ker := by
    ext x
    have e1 : a x = 1 ↔ A.valuation (x : F) = 1 := Units.ext_iff
    have e2 : b x = 1 ↔ v (x : F) = 1 := Units.ext_iff
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, e1, e2]
    exact (Valuation.isEquiv_valuation_valuationSubring v).eq_one_iff_eq_one.symm
  have hrange : b.range = (v : F →*₀ Γ).valueGroup := by
    ext γ
    constructor
    · rintro ⟨x, rfl⟩
      exact MonoidWithZeroHom.mem_valueGroup _ ⟨(x : F), rfl⟩
    · intro hγ
      have h1 : (γ : Γ) ∈ Units.val '' ((v : F →*₀ Γ).valueGroup : Set Γˣ) := ⟨γ, hγ, rfl⟩
      rw [MonoidWithZeroHom.valueGroup_eq_range] at h1
      obtain ⟨⟨x, hx⟩, -⟩ := h1
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact γ.ne_zero (by rw [← hx]; exact map_zero v)
      exact ⟨Units.mk0 x hx0, Units.ext hx⟩
  exact ⟨((QuotientGroup.quotientKerEquivOfSurjective a ha).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker)).trans
      ((QuotientGroup.quotientKerEquivRange b).trans (MulEquiv.subgroupCongr hrange))⟩

/-- Let `f : R → S` be surjective and `g : A → B` injective, with `algebraMap S B ∘ f = g ∘ algebraMap R A`. Then `trdeg_R A ≤ trdeg_S B`. -/
theorem trdeg_le_trdeg_of_comp_eq {R S : Type*} {A B : Type u} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra S B] [Nontrivial S]
    (f : R →+* S) (g : A →+* B) (hf : Function.Surjective f) (hg : Function.Injective g)
    (h : (algebraMap S B).comp f = g.comp (algebraMap R A)) :
    Algebra.trdeg R A ≤ Algebra.trdeg S B := by
  rw [Algebra.trdeg]
  exact ciSup_le' fun s => (s.2.ringHom_of_comp_eq f g hf hg h).cardinalMk_le_trdeg

end Rank

section Extension

open Cardinal

/-- **The fundamental inequality for an extension.** Let `L → E` be a field extension, `O` a valuation ring of `E`, and `u` the valuation ring of the restriction of `v_O` to `L`. Then `rk Γ_O + trdeg_{κ_u} κ_O ≤ rk Γ_u + trdeg_L E`, with the ranks over `ℤ`. This is `Singularity.rank_int_valueGroup_map_add_trdeg_le` of Volume 3, with `rk Γ_O ≤ rk Γ_u + rk (Γ_O / Γ_u)`. -/
theorem rank_valueGroup_add_trdeg_le {L E : Type u} [Field L] [Field E] [Algebra L E]
    (O : ValuationSubring E) [(O.valuation.comap (algebraMap L E)).HasExtension O.valuation] :
    Module.rank ℤ (Additive O.ValueGroupˣ) +
        Algebra.trdeg (ResidueField (O.valuation.comap (algebraMap L E)).valuationSubring)
          (ResidueField O.valuation.valuationSubring) ≤
      Module.rank ℤ (Additive (O.valuation.comap (algebraMap L E)).valuationSubring.ValueGroupˣ) +
        Algebra.trdeg L E := by
  set vK := O.valuation.comap (algebraMap L E)
  set Hc := (vK : L →*₀ O.ValueGroup).valueGroup
  have h1 := rank_int_valueGroup_map_add_trdeg_le vK O.valuation
  simp only [Cardinal.lift_id] at h1
  have hvL : (O.valuation : E →*₀ O.ValueGroup).valueGroup = ⊤ :=
    eq_top_iff.mpr fun b _ => MonoidWithZeroHom.mem_valueGroup _ (O.valuation_surjective b.1)
  have hM : (O.valuation : E →*₀ O.ValueGroup).valueGroup.map (QuotientGroup.mk' Hc) = ⊤ := by
    rw [hvL, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
  rw [rank_eq_of_mulEquiv ((MulEquiv.subgroupCongr hM).trans Subgroup.topEquiv)] at h1
  obtain ⟨e⟩ := nonempty_mulEquiv_valueGroup_valuationSubring vK
  calc _ ≤ Module.rank ℤ (Additive Hc) + Module.rank ℤ (Additive (O.ValueGroupˣ ⧸ Hc)) +
        Algebra.trdeg (ResidueField vK.valuationSubring) (ResidueField O.valuation.valuationSubring) :=
        add_le_add (rank_le_rank_add_rank_quotient Hc) le_rfl
    _ = Module.rank ℤ (Additive vK.valuationSubring.ValueGroupˣ) +
        (Module.rank ℤ (Additive (O.ValueGroupˣ ⧸ Hc)) +
          Algebra.trdeg (ResidueField vK.valuationSubring)
            (ResidueField O.valuation.valuationSubring)) := by
        rw [rank_eq_of_mulEquiv e, add_assoc]
    _ ≤ _ := add_le_add le_rfl h1

end Extension

section CaseA

open Cardinal

/-- **Case A of Step 3.** Let `(R, 𝔪)` be a Noetherian local domain of dimension at most `n`, with fraction field `K`, and let `v` be a valuation of `K` that dominates `R`. Assume that some nonzero `z ∈ R` has `v(z) ≥ v(w)` for some `w ∈ 𝔪^N`, for each `N`, and that the inequality holds in dimension less than `n`. Then `rk Γ_v + trdeg_{R/𝔪} κ_v ≤ n`.

Let `δ` be the largest value of a generator of `𝔪`, so that `v ≤ δ^N` on `𝔪^N`. The coarsening `w` of `v` along the convex subgroup generated by `δ` has center a prime `𝔮` of `R` with `z ∈ 𝔮` and `𝔮 ≠ 𝔪`. Then `w` dominates `R_𝔮`, the valuation `v̄` induced by `v` on `κ_w` restricts to a valuation of `κ(𝔮)` that dominates `R / 𝔮`, and the inequality for `R_𝔮` and `R / 𝔮` gives the inequality for `R`. -/
theorem rank_add_trdeg_le_of_exists {n : ℕ}
    (IH : ∀ m < n, ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
      (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] (V : ValuationSubring K)
      [Algebra R V] [IsScalarTower R V K] [IsLocalHom (algebraMap R V)], ringKrullDim R ≤ m →
      Module.rank ℤ (Additive V.ValueGroupˣ) + Algebra.trdeg (ResidueField R) (ResidueField V) ≤ m)
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K] (V : ValuationSubring K)
    [Algebra R V] [IsScalarTower R V K] [IsLocalHom (algebraMap R V)] (hn : ringKrullDim R ≤ n)
    {z : R} (hz : z ≠ 0) (hA : ∀ N : ℕ, ∃ w ∈ maximalIdeal R ^ N,
      V.valuation (algebraMap R K z) ≤ V.valuation (algebraMap R K w)) :
    Module.rank ℤ (Additive V.ValueGroupˣ) + Algebra.trdeg (ResidueField R) (ResidueField V) ≤ n := by
  classical
  -- The valuation `w` of `R`, with `w ≤ 1`.
  set w : Valuation R V.ValueGroup := V.valuation.comap (algebraMap R K)
  have hw : ∀ a, w a = V.valuation (algebraMap R K a) := fun a => rfl
  have hcoe : ∀ r : R, ((algebraMap R V r : V) : K) = algebraMap R K r := fun r =>
    (IsScalarTower.algebraMap_apply R V K r).symm
  have hw1 : ∀ a, w a ≤ 1 := fun a => by
    rw [hw, ← hcoe]
    exact V.valuation_le_one _
  have hwz : w z ≠ 0 := by
    rw [hw, Ne, Valuation.zero_iff]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hz)
  -- `δ`, the largest value of a generator of `𝔪`.
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (maximalIdeal R) : (maximalIdeal R).FG)
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    obtain ⟨w₀, hw₀, hzw⟩ := hA 1
    rw [pow_one, ← hs, Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hw₀
    rw [hw₀, map_zero, map_zero, le_zero_iff] at hzw
    exact hwz hzw
  obtain ⟨a₀, ha₀s, hmax⟩ := s.exists_max_image w hsne
  have ha₀m : a₀ ∈ maximalIdeal R := hs ▸ Submodule.subset_span ha₀s
  have hδ : ∀ x ∈ maximalIdeal R, w x ≤ w a₀ := by
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hmax x hx
    | zero => rw [map_zero]; exact zero_le
    | add x y _ _ hx hy => exact (w.map_add x y).trans (max_le hx hy)
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left' (hw1 r)).trans hx
  have hzδ : ∀ N : ℕ, w z ≤ w a₀ ^ N := fun N => by
    obtain ⟨w₀, hw₀, hzw⟩ := hA N
    exact hzw.trans (valuation_le_pow_of_mem_pow w hw1 hδ N w₀ hw₀)
  have hδ0 : w a₀ ≠ 0 := fun h => hwz (le_zero_iff.mp (by simpa [h] using hzδ 1))
  have hδ1 : w a₀ < 1 := by
    have h1 : algebraMap R V a₀ ∈ maximalIdeal V := (mem_maximalIdeal _).mpr
      (mem_nonunits_iff.mpr fun hu => mem_nonunits_iff.mp ((mem_maximalIdeal _).mp ha₀m)
        ((isUnit_map_iff (algebraMap R V) a₀).mp hu))
    rw [hw, ← hcoe]
    exact (V.valuation_lt_one_iff _).mp h1
  set δ : V.ValueGroupˣ := Units.mk0 (w a₀) hδ0
  have hδu : δ < 1 := by
    rw [← Units.val_lt_val, Units.val_one]
    exact hδ1
  -- The coarsening `W` of `V` along the convex subgroup generated by `δ`.
  set P := idealOfSubgroup V (Subgroup.zpowers δ)
  set H := subgroupOfIdeal V P
  have hH : IsConvexSubgroup H := isConvexSubgroup_subgroupOfIdeal V P
  set W := coarsening V H
  have hVW : V ≤ W := le_coarsening V H
  have hWn : ∀ x : V, (x : K) ∈ W.nonunits ↔
      ∀ k : ℤ, V.valuation (x : K) < ((δ ^ k : V.ValueGroupˣ) : V.ValueGroup) := by
    intro x
    rw [mem_nonunits_coarsening_iff, ← mem_idealOfSubgroup V H x, idealOfSubgroup_subgroupOfIdeal,
      mem_idealOfSubgroup]
    constructor
    · intro h k
      exact h _ (Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩)
    · intro h g hg
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      exact h k
  have hzW : algebraMap R K z ∈ W.nonunits := by
    rw [← hcoe, hWn]
    intro k
    obtain ⟨N, hN⟩ : ∃ N : ℕ, k ≤ N := ⟨k.toNat, Int.self_le_toNat k⟩
    have h1 : w z < w a₀ ^ N := (hzδ (N + 1)).trans_lt (by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.mpr hδ0) N) hδ1)
    have h2 : ((δ ^ (N : ℤ) : V.ValueGroupˣ) : V.ValueGroup) ≤
        ((δ ^ k : V.ValueGroupˣ) : V.ValueGroup) :=
      Units.val_le_val.mpr ((zpow_right_strictAnti hδu).antitone hN)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0] at h2
    rw [hcoe]
    exact h1.trans_le h2
  have ha₀W : algebraMap R K a₀ ∉ W.nonunits := by
    rw [← hcoe, hWn]
    intro h
    have h1 := h 1
    rw [zpow_one, Units.val_mk0, hcoe] at h1
    exact lt_irrefl _ h1
  -- The center `𝔮` of `W` on `R`.
  set φ0 : R →+* W := (ValuationSubring.inclusion V W hVW).comp (algebraMap R V)
  have hφ0 : ∀ r, ((φ0 r : W) : K) = algebraMap R K r := hcoe
  set q := (maximalIdeal W).comap φ0
  have hq : ∀ r, r ∈ q ↔ algebraMap R K r ∈ W.nonunits := fun r => by
    rw [Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff, hφ0]
  have hzq : z ∈ q := (hq z).mpr hzW
  have ha₀q : a₀ ∉ q := fun h => ha₀W ((hq a₀).mp h)
  -- The dimensions of `R_𝔮` and `R / 𝔮`.
  set p : PrimeSpectrum R := ⟨q, inferInstance⟩
  have hp1 : (⊥ : PrimeSpectrum R) < p := by
    refine lt_of_le_of_ne bot_le fun h => hz ?_
    have h1 : z ∈ (⊥ : PrimeSpectrum R).asIdeal := by
      rw [h]
      exact hzq
    simpa using h1
  have hp2 : p < closedPoint R := by
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_le_of_ne (le_maximalIdeal p.isPrime.ne_top) fun h => ha₀q ?_
    change a₀ ∈ p.asIdeal
    rw [h]
    exact ha₀m
  have hhc : Order.height p + Order.coheight p ≤ n := by
    have h1 : ((Order.height p + Order.coheight p : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim R := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
      exact WithBot.coe_le_coe.mpr (le_iSup (fun a => Order.height a + Order.coheight a) p)
    exact_mod_cast h1.trans hn
  have hh1 : 1 ≤ Order.height p := le_add_self.trans (Order.height_add_one_le hp1)
  have hc1 : 1 ≤ Order.coheight p := le_add_self.trans (Order.coheight_add_one_le hp2)
  obtain ⟨a', ha'⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (le_self_add.trans hhc))
  obtain ⟨b', hb'⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (le_add_self.trans hhc))
  rw [← ha', ← hb'] at hhc
  rw [← ha'] at hh1
  rw [← hb'] at hc1
  have hab : a' + b' ≤ n := by exact_mod_cast hhc
  have ha1 : 1 ≤ a' := by exact_mod_cast hh1
  have hb1 : 1 ≤ b' := by exact_mod_cast hc1
  have hdimRq : ringKrullDim (Localization.AtPrime q) = a' := by
    have h2 : q.height = Order.height p := PrimeSpectrum.height_eq_orderHeight p
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q), h2, ← ha']
    norm_cast
  have hdimA : ringKrullDim (R ⧸ q) = b' := by
    have hset : PrimeSpectrum.zeroLocus (q : Set R) = Set.Ici p := by
      ext x
      rw [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, ← PrimeSpectrum.asIdeal_le_asIdeal]
      exact SetLike.coe_subset_coe
    rw [ringKrullDim_quotient, hset, ← Order.coheight_eq_krullDim_Ici, ← hb']
    norm_cast
  -- `W` dominates `R_𝔮`.
  have hunit : ∀ y : q.primeCompl, IsUnit (φ0 y) := by
    intro y
    by_contra h
    exact y.2 (Ideal.mem_comap.mpr ((mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h)))
  let φ : Localization.AtPrime q →+* W := IsLocalization.lift hunit
  have hφ : ∀ r, φ (algebraMap R (Localization.AtPrime q) r) = φ0 r := IsLocalization.lift_eq hunit
  let : Algebra (Localization.AtPrime q) W := φ.toAlgebra
  let : Algebra (Localization.AtPrime q) K := ((algebraMap W K).comp φ).toAlgebra
  have : IsScalarTower (Localization.AtPrime q) W K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R (Localization.AtPrime q) K := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R K r = ((φ (algebraMap R (Localization.AtPrime q) r) : W) : K)
    rw [hφ, hφ0]
  have : IsFractionRing (Localization.AtPrime q) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl _ _
  have : IsLocalHom (algebraMap (Localization.AtPrime q) W) := ⟨fun x hx => by
    obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
    rw [IsLocalization.AtPrime.isUnit_mk'_iff, Ideal.mem_primeCompl_iff]
    have h1 : φ (IsLocalization.mk' (Localization.AtPrime q) r t) * φ0 t = φ0 r := by
      rw [← hφ, ← hφ, ← map_mul, IsLocalization.mk'_spec]
    have h2 : IsUnit (φ0 r) := by
      rw [← h1]
      exact hx.mul (hunit t)
    intro hr
    exact mem_nonunits_iff.mp ((mem_maximalIdeal _).mp (Ideal.mem_comap.mp hr)) h2⟩
  have IH1 := IH a' (by omega) (Localization.AtPrime q) K W hdimRq.le
  -- The valuation `v̄` of `κ_W`, and its restriction `u` to `κ(𝔮)`.
  set O := ValuationSubring.reductionOfLE hVW
  have hkey : ∀ r : R, algebraMap (ResidueField (Localization.AtPrime q)) (ResidueField W)
      (algebraMap (R ⧸ q) (ResidueField (Localization.AtPrime q)) (Ideal.Quotient.mk q r)) =
        ((ValuationSubring.toReductionOfLE hVW (algebraMap R V r) : O) : ResidueField W) := by
    intro r
    have h1 : algebraMap (R ⧸ q) (ResidueField (Localization.AtPrime q)) (Ideal.Quotient.mk q r) =
        residue (Localization.AtPrime q) (algebraMap R (Localization.AtPrime q) r) := rfl
    rw [h1, ResidueField.algebraMap_residue, ValuationSubring.coe_toReductionOfLE_apply]
    change residue W (φ (algebraMap R (Localization.AtPrime q) r)) = _
    rw [hφ]
    rfl
  have : (O.valuation.comap (algebraMap (ResidueField (Localization.AtPrime q))
      (ResidueField W))).HasExtension O.valuation := ⟨Valuation.IsEquiv.refl⟩
  set u := (O.valuation.comap (algebraMap (ResidueField (Localization.AtPrime q))
      (ResidueField W))).valuationSubring
  have hmem : ∀ a : R ⧸ q, algebraMap (R ⧸ q) (ResidueField (Localization.AtPrime q)) a ∈ u := by
    intro a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, hkey]
    exact O.valuation_le_one _
  let ψ : R ⧸ q →+* u := (algebraMap (R ⧸ q) (ResidueField (Localization.AtPrime q))).codRestrict u hmem
  have : IsLocalRing (R ⧸ q) := IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  let : Algebra (R ⧸ q) u := ψ.toAlgebra
  have : IsScalarTower (R ⧸ q) u (ResidueField (Localization.AtPrime q)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalHom (algebraMap (R ⧸ q) u) := ⟨fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    by_contra hna
    have hr : ¬IsUnit r := fun hr => hna (hr.map _)
    have h1 : ((algebraMap R V r : V) : K) ∈ V.nonunits :=
      ValuationSubring.coe_mem_nonunits_iff.mpr ((mem_maximalIdeal _).mpr
        (mem_nonunits_iff.mpr fun hu => hr ((isUnit_map_iff (algebraMap R V) r).mp hu)))
    have h2 := (ValuationSubring.residue_mem_nonunits_reductionOfLE_iff hVW
      (ValuationSubring.inclusion V W hVW (algebraMap R V r))).mpr h1
    rw [ValuationSubring.mem_nonunits_iff] at h2
    have h3 := (u.valuation_eq_one_iff _).mp ha
    have h4 := (Valuation.isEquiv_valuation_valuationSubring _).eq_one_iff_eq_one.mpr h3
    change O.valuation.comap _ (algebraMap (R ⧸ q) (ResidueField (Localization.AtPrime q))
      (Ideal.Quotient.mk q r)) = 1 at h4
    rw [Valuation.comap_apply, hkey] at h4
    exact h2.ne h4⟩
  have IH2 := IH b' (by omega) (R ⧸ q) (ResidueField (Localization.AtPrime q)) u hdimA.le
  -- The extension `κ(𝔮) ⊆ κ_W`.
  have hext := rank_valueGroup_add_trdeg_le (L := ResidueField (Localization.AtPrime q))
    (E := ResidueField W) O
  -- The ranks: `rk Γ_v ≤ rk Γ_O + rk Γ_W`.
  obtain ⟨e1⟩ := nonempty_mulEquiv_valueGroup_coarsening V hH
  obtain ⟨e2⟩ := nonempty_mulEquiv_valueGroup_reductionOfLE_coarsening V hH
  have hrV := rank_le_rank_add_rank_quotient H
  rw [rank_eq_of_mulEquiv e1, ← rank_eq_of_mulEquiv e2] at hrV
  -- The residue fields: `trdeg_{R/𝔪} κ_v ≤ trdeg_{κ(R/𝔮)} κ_O`.
  let : Algebra (ResidueField (R ⧸ q)) (ResidueField O.valuation.valuationSubring) :=
    ((algebraMap (ResidueField u) (ResidueField O.valuation.valuationSubring)).comp
      (algebraMap (ResidueField (R ⧸ q)) (ResidueField u))).toAlgebra
  have : IsScalarTower (ResidueField (R ⧸ q)) (ResidueField u)
      (ResidueField O.valuation.valuationSubring) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htr := trdeg_add_eq (ResidueField (R ⧸ q)) (ResidueField u)
    (A := ResidueField O.valuation.valuationSubring)
  have : IsLocalHom (Ideal.Quotient.mk q) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hf : Function.Surjective (ResidueField.map (Ideal.Quotient.mk q)) := by
    intro y
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨residue R r, rfl⟩
  have hOX : O ≤ O.valuation.valuationSubring := O.valuationSubring_valuation.ge
  set ι := ValuationSubring.inclusion O O.valuation.valuationSubring hOX
  have : IsLocalHom ι := ⟨fun x hx => by
    have h1 := (ValuationSubring.valuation_eq_one_iff _ (ι x)).mp hx
    change O.valuation.valuationSubring.valuation (x : ResidueField W) = 1 at h1
    have hx0 : (x : ResidueField W) ≠ 0 := fun h => by
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    rw [ValuationSubring.valuation_eq_one_iff,
      ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ hx0]
    rw [ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem _ hx0,
      O.valuationSubring_valuation] at h1
    exact h1⟩
  set g := (ResidueField.map ι).comp (ValuationSubring.residueFieldEquivReductionOfLE hVW).toRingHom
  have hsq : (algebraMap (ResidueField (R ⧸ q)) (ResidueField O.valuation.valuationSubring)).comp
      (ResidueField.map (Ideal.Quotient.mk q)) = g.comp (algebraMap (ResidueField R) (ResidueField V)) := by
    refine RingHom.ext fun y => ?_
    obtain ⟨r, rfl⟩ := residue_surjective y
    change residue O.valuation.valuationSubring (algebraMap u O.valuation.valuationSubring
      (algebraMap (R ⧸ q) u (Ideal.Quotient.mk q r))) =
      residue O.valuation.valuationSubring (ι (ValuationSubring.toReductionOfLE hVW (algebraMap R V r)))
    exact congrArg _ (Subtype.ext (hkey r))
  have htRV := trdeg_le_trdeg_of_comp_eq _ g hf g.injective hsq
  -- The sum.
  calc _ ≤ (Module.rank ℤ (Additive O.ValueGroupˣ) + Module.rank ℤ (Additive W.ValueGroupˣ)) +
        (Algebra.trdeg (ResidueField (R ⧸ q)) (ResidueField u) +
          Algebra.trdeg (ResidueField u) (ResidueField O.valuation.valuationSubring)) :=
        add_le_add hrV (htRV.trans htr.ge)
    _ = (Module.rank ℤ (Additive O.ValueGroupˣ) +
          Algebra.trdeg (ResidueField u) (ResidueField O.valuation.valuationSubring)) +
        (Module.rank ℤ (Additive W.ValueGroupˣ) +
          Algebra.trdeg (ResidueField (R ⧸ q)) (ResidueField u)) := by ring
    _ ≤ (Module.rank ℤ (Additive u.ValueGroupˣ) +
          Algebra.trdeg (ResidueField (Localization.AtPrime q)) (ResidueField W)) +
        (Module.rank ℤ (Additive W.ValueGroupˣ) +
          Algebra.trdeg (ResidueField (R ⧸ q)) (ResidueField u)) := add_le_add hext le_rfl
    _ = (Module.rank ℤ (Additive W.ValueGroupˣ) +
          Algebra.trdeg (ResidueField (Localization.AtPrime q)) (ResidueField W)) +
        (Module.rank ℤ (Additive u.ValueGroupˣ) +
          Algebra.trdeg (ResidueField (R ⧸ q)) (ResidueField u)) := by ring
    _ ≤ a' + b' := add_le_add IH1 IH2
    _ ≤ n := by exact_mod_cast hab

end CaseA

section Main

open Cardinal

/-- **Step 3, the induction on the dimension.** Let `(R, 𝔪)` be a Noetherian local domain with `dim R ≤ n`, with fraction field `K`, and let `v` be a valuation of `K` that dominates `R`. Then `rk Γ_v + trdeg_{R/𝔪} κ_v ≤ n`, with the rank over `ℤ`. The proof is by strong induction on `n`. Case B is `Singularity.Monomialization.rank_add_trdeg_le_of_forall_exists`, and Case A is `Singularity.Monomialization.rank_add_trdeg_le_of_exists`. -/
theorem rank_add_trdeg_le_of_ringKrullDim_le {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K] [IsLocalHom (algebraMap R V)]
    {n : ℕ} (hn : ringKrullDim R ≤ n) :
    Module.rank ℤ (Additive V.ValueGroupˣ) + Algebra.trdeg (ResidueField R) (ResidueField V) ≤ n := by
  induction n using Nat.strong_induction_on generalizing R K with
  | _ n IH =>
  by_cases hB : ∀ z : R, z ≠ 0 → ∃ N : ℕ, ∀ w ∈ maximalIdeal R ^ N,
      V.valuation (algebraMap R K w) < V.valuation (algebraMap R K z)
  · exact rank_add_trdeg_le_of_forall_exists V hB hn
  · push Not at hB
    obtain ⟨z, hz, hA⟩ := hB
    exact rank_add_trdeg_le_of_exists (fun m hm R _ _ _ _ K _ _ _ V _ _ _ h => IH m hm V h) V hn
      hz hA

/-- **Theorem 4.3.2, the local form** [Abh56, Theorem 1]. Let `(R, 𝔪)` be a Noetherian local domain with fraction field `K`, and let `v` be a valuation of `K` that dominates `R`: the valuation ring `O_v` is an `R`-algebra, and `R → O_v` is a local map. Then `rr(v)` and `trdeg_{R/𝔪} κ_v` are finite and `rr(v) + trdeg_{R/𝔪} κ_v ≤ dim R`. -/
theorem exists_valuationRationalRank_add_trdeg_le_ringKrullDim (R : Type u) [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
    [IsLocalHom (algebraMap R V)] :
    ∃ r s : ℕ, valuationRationalRank V = r ∧
      Algebra.trdeg (ResidueField R) (ResidueField V) = s ∧
        ((r + s : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
  obtain ⟨d, hd⟩ := Singularity.Algebra.exists_ringKrullDim_eq_natCast R
  have h := rank_add_trdeg_le_of_ringKrullDim_le V hd.le
  have hr : Module.rank ℤ (Additive V.ValueGroupˣ) < ℵ₀ :=
    (le_self_add.trans h).trans_lt natCast_lt_aleph0
  have ht : Algebra.trdeg (ResidueField R) (ResidueField V) < ℵ₀ :=
    (le_add_self.trans h).trans_lt natCast_lt_aleph0
  refine ⟨(Module.rank ℤ (Additive V.ValueGroupˣ)).toNat,
    (Algebra.trdeg (ResidueField R) (ResidueField V)).toNat, ?_, (cast_toNat_of_lt_aleph0 ht).symm, ?_⟩
  · rw [valuationRationalRank, (TensorProduct.isBaseChange ℤ (Additive V.ValueGroupˣ) ℚ).rank_eq,
      cast_toNat_of_lt_aleph0 hr]
  · rw [← cast_toNat_of_lt_aleph0 hr, ← cast_toNat_of_lt_aleph0 ht] at h
    have h' : (Module.rank ℤ (Additive V.ValueGroupˣ)).toNat +
        (Algebra.trdeg (ResidueField R) (ResidueField V)).toNat ≤ d := by exact_mod_cast h
    rw [hd]
    exact_mod_cast h'

end Main

end Singularity.Monomialization
