/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.RationalFamily

/-!
# The absorbing block word for rational letters

Item P3 of Lemma AB (Statement C, Section 21.3 of Volume 10) for rational families of letters `A_0, …, A_{n-1}` with a common denominator `h` and `A_j(0) = 1`. The argument is that of `exists_absorbing`, which is the case `h = 1` (`isRatFamily_one_iff`). Two steps change.

* The block ideals are prime because the families are rational (`vanishingIdeal_isPrime_of_isRatFamily`).
* Propagation: if `I(G') ≤ I(G)` then `I(F G') ≤ I(F G)` for a rational family `F`. Clear the denominators of the coordinates of `F β * y` by a power of `h(β)`, expand in the monomials of `β`, and use density on the points where `h ≠ 0`.
-/

namespace Singularity.Charts.AbsorbingWord

open MvPolynomial

variable {K₀ κ T ι : Type*} [Field K₀] [Field κ] [Algebra K₀ κ] [Monoid T] {C : Coords K₀ κ T ι}

/-- Propagation for a rational family `F`: an inclusion of vanishing ideals passes to the
products with `F`. -/
theorem vanishingIdeal_prodFamily_le_rat [Infinite κ] {σ τ τ' : Type*}
    {h : MvPolynomial σ K₀} (hh : h ≠ 0) {F : (σ → κ) → T} (hF : IsRatFamily C h F)
    {G : (τ → κ) → T} {G' : (τ' → κ) → T} (hle : vanishingIdeal C G' ≤ vanishingIdeal C G) :
    vanishingIdeal C (prodFamily F G') ≤ vanishingIdeal C (prodFamily F G) := by
  obtain ⟨⟨P, k, hP⟩, -, hgood⟩ := hF
  intro f hf
  obtain ⟨m, Ψ, hΨ⟩ := exists_mul_pow_eq_aeval (κ := κ)
    (rename Sum.inl h : MvPolynomial (σ ⊕ (ℕ × ι)) K₀)
    (Sum.elim (fun c => rename Sum.inl (P c)) fun d => X (Sum.inr d)) (Sum.elim k 0)
    (bind₁ C.mulPoly f)
  have key : ∀ β : σ → κ, aeval β h ≠ 0 → ∀ y : T,
      aeval (C.coord (F β * y)) f * aeval β h ^ m =
        eval β (map (aeval (C.coord y)).toRingHom (sumAlgEquiv K₀ σ (ℕ × ι) Ψ)) := by
    intro β hβ y
    have hden : aeval (Sum.elim β (C.coord y)) (rename Sum.inl h) = aeval β h := by
      rw [aeval_rename, Sum.elim_comp_inl]
    have hx : ∀ i, Sum.elim (C.coord (F β)) (C.coord y) i *
        aeval (Sum.elim β (C.coord y)) (rename Sum.inl h) ^ Sum.elim k 0 i =
        aeval (Sum.elim β (C.coord y))
          (Sum.elim (fun c => rename Sum.inl (P c)) (fun d => X (Sum.inr d)) i) := by
      rw [hden]
      rintro (c | d)
      · simp only [Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
        exact hP β c hβ
      · simp
    have := hΨ _ _ hx
    rw [aeval_bind₁, hden, aeval_sumElim] at this
    rw [show C.coord (F β * y) = fun c => aeval (Sum.elim (C.coord (F β)) (C.coord y))
      (C.mulPoly c) from funext fun c => C.coord_mul _ _ c]
    exact this
  have hcoeff : ∀ e, (sumAlgEquiv K₀ σ (ℕ × ι) Ψ).coeff e ∈ vanishingIdeal C G' := by
    intro e β'
    have h0 : map (aeval (C.coord (G' β'))).toRingHom (sumAlgEquiv K₀ σ (ℕ × ι) Ψ) = 0 := by
      refine eq_zero_of_eval_eq_zero_of_ne (map_algebraMap_ne_zero hh) fun β hβ => ?_
      rw [eval_map_algebraMap] at hβ
      have hz := hf (Sum.elim β β')
      change aeval (C.coord (F β * G' β')) f = 0 at hz
      rw [← key β hβ, hz, zero_mul]
    simpa [coeff_map] using congrArg (fun p => p.coeff e) h0
  intro β
  change aeval (C.coord (F (β ∘ Sum.inl) * G (β ∘ Sum.inr))) f = 0
  obtain ⟨β₁, hβ₁, he⟩ := hgood (β ∘ Sum.inl)
  rw [← he]
  have hz : map (aeval (C.coord (G (β ∘ Sum.inr)))).toRingHom
      (sumAlgEquiv K₀ σ (ℕ × ι) Ψ) = 0 := by
    ext e
    simpa [coeff_map] using hle (hcoeff e) (β ∘ Sum.inr)
  have := key β₁ hβ₁ (G (β ∘ Sum.inr))
  rw [hz, map_zero] at this
  exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hβ₁)

/-- Equal rank at `m` and `m + 1` gives equal block ideals, for rational letters. -/
theorem vanishingIdeal_blockWord_eq_of_polyRank_le_rat [Infinite κ] [Finite ι]
    (hC : C.DegMul) {n : ℕ} {σ : Type*} {h : MvPolynomial σ K₀} (hh : h ≠ 0)
    {A : Fin n → (σ → κ) → T} (hA : ∀ j, IsRatFamily C h (A j)) (h0 : ∀ j, A j 0 = 1) {m : ℕ}
    (hrank : polyRank C (wordFamily A (blockWord n (m + 1))) ≤
      polyRank C (wordFamily A (blockWord n m))) :
    vanishingIdeal C (wordFamily A (blockWord n (m + 1))) =
      vanishingIdeal C (wordFamily A (blockWord n m)) := by
  have hle := vanishingIdeal_blockWord_succ_le (C := C) h0 m
  have hp := fun k => isRatFamily_wordFamily hC hA (blockWord n k)
  have := vanishingIdeal_isPrime_of_isRatFamily (wordDen_ne_zero hh _) (hp (m + 1))
  have := vanishingIdeal_isPrime_of_isRatFamily (wordDen_ne_zero hh _) (hp m)
  have := finiteType_quotient_vanishingIdeal (hp (m + 1)).2.1.choose_spec
  have hinj := injective_of_trdeg_le (Ideal.Quotient.factorₐ K₀ hle)
    (Ideal.Quotient.factor_surjective hle) hrank
  refine le_antisymm hle fun f hf => ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hinj
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hf

/-- One equality of consecutive block ideals gives equality for all later block words, for
rational letters. -/
theorem vanishingIdeal_blockWord_eq_of_eq_rat [Infinite κ] (hC : C.DegMul) {n : ℕ} {σ : Type*}
    {h : MvPolynomial σ K₀} (hh : h ≠ 0) {A : Fin n → (σ → κ) → T}
    (hA : ∀ j, IsRatFamily C h (A j)) {m : ℕ}
    (heq : vanishingIdeal C (wordFamily A (blockWord n (m + 1))) =
      vanishingIdeal C (wordFamily A (blockWord n m)))
    {m' : ℕ} (hm : m ≤ m') :
    vanishingIdeal C (wordFamily A (blockWord n m')) =
      vanishingIdeal C (wordFamily A (blockWord n m)) := by
  have hF := isRatFamily_wordFamily hC hA (List.finRange n)
  have hF0 := wordDen_ne_zero hh (List.finRange n).length
  have step : ∀ k, m ≤ k → vanishingIdeal C (wordFamily A (blockWord n (k + 1))) =
      vanishingIdeal C (wordFamily A (blockWord n k)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact heq
    | succ k _ ih =>
      rw [vanishingIdeal_blockWord_succ, vanishingIdeal_blockWord_succ (m := k)]
      exact le_antisymm (vanishingIdeal_prodFamily_le_rat hF0 hF ih.le)
        (vanishingIdeal_prodFamily_le_rat hF0 hF ih.ge)
  induction m', hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [step k hk, ih]

/-- P3 for rational letters: under a uniform rank bound `R`, some block word of length `m ≤ R` is
absorbing, and every word has τ-degree at most `m n d₀`. With `h = 1` this is
`exists_absorbing`. -/
theorem exists_absorbing_rat [Infinite κ] [Finite ι] (hC : C.DegMul) {n : ℕ} {σ : Type*}
    {h : MvPolynomial σ K₀} (hh : h ≠ 0) {A : Fin n → (σ → κ) → T}
    (hA : ∀ j, IsRatFamily C h (A j)) (h0 : ∀ j, A j 0 = 1) {d₀ : ℕ}
    (hd : ∀ j β, C.DegLE (A j β) d₀) {R : ℕ}
    (hR : ∀ w : List (Fin n), polyRank C (wordFamily A w) ≤ R) :
    ∃ m ≤ R, (∀ w : List (Fin n), ∀ β,
        ∀ f ∈ vanishingIdeal C (wordFamily A (blockWord n m)),
          aeval (C.coord (wordFamily A w β)) f = 0) ∧
      ∀ w : List (Fin n), ∀ β, C.DegLE (wordFamily A w β) (m * n * d₀) := by
  let I := fun k => vanishingIdeal C (wordFamily A (blockWord n k))
  let r := fun k => (polyRank C (wordFamily A (blockWord n k))).toNat
  have hr : ∀ k, polyRank C (wordFamily A (blockWord n k)) = r k := fun k =>
    (Cardinal.cast_toNat_of_lt_aleph0 ((hR _).trans_lt (Cardinal.natCast_lt_aleph0))).symm
  have hrR : r (R + 1) ≤ R := by exact_mod_cast (hr (R + 1)) ▸ hR (blockWord n (R + 1))
  obtain ⟨m, hmR, hm⟩ := exists_succ_le_of_le r hrR
  have heq := vanishingIdeal_blockWord_eq_of_polyRank_le_rat hC hh hA h0 (m := m)
    (by rw [hr, hr]; exact_mod_cast hm)
  have hanti : Antitone I := antitone_nat_of_succ_le (vanishingIdeal_blockWord_succ_le h0)
  have habs : ∀ w : List (Fin n), I m ≤ vanishingIdeal C (wordFamily A w) := by
    intro w
    refine le_trans ?_ (vanishingIdeal_blockWord_le h0 w)
    rcases le_total m w.length with hl | hl
    · exact (vanishingIdeal_blockWord_eq_of_eq_rat hC hh hA heq hl).ge
    · exact hanti hl
  refine ⟨m, hmR, fun w β f hf => habs w hf β, fun w β c hc => ?_⟩
  have hX : (X c : MvPolynomial (ℕ × ι) K₀) ∈ I m := fun β' => by
    rw [aeval_X]
    exact degLE_wordFamily hC hd _ β' c (by rwa [length_blockWord])
  simpa using habs w hX β

end Singularity.Charts.AbsorbingWord
