/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Singularity.Charts.Proof.BoundaryCocycle
import Singularity.Charts.Proof.PolyFamily
import Singularity.Charts.Proof.TrdegInjective

/-!
# The absorbing block word

Item P3 of Lemma AB (Statement C, Section 21.3 of Volume 10) bounds the τ-degree of every word in finitely many polynomial families of letters `A_0, …, A_{n-1}` with `A_j(0) = 1`, once the ranks of all words are bounded by `R`. Put `I_m` for the vanishing ideal of the block word `(0, …, n − 1)^m`.

* The ideals `I_m` decrease, so the ranks increase, and they are at most `R`; hence for some `m ≤ R` the ranks of `I_{m+1}` and `I_m` agree.
* Equal ranks give `I_{m+1} = I_m`: the quotient map from the coordinate algebra of the longer block word onto that of the shorter one is a surjection of domains of finite type with no drop in transcendence degree, hence injective.
* One equality propagates: if `I(G') ≤ I(G)` then `I(F G') ≤ I(F G)` for a polynomial family `F`, by expanding in the monomials of the parameters of `F`. Since the block word of length `m + 1` is the block `(0, …, n − 1)` followed by the block word of length `m`, all later ideals equal `I_m`.
* Every word of length `ℓ` has vanishing ideal containing `I_ℓ`, which contains `I_m`. So every value of every word is a zero of `I_m` (the block word is absorbing), and since the block word of length `m` has τ-degree at most `m n d₀`, every word does.

The file also gives the rank of a family as the transcendence degree of its coordinates at algebraically independent parameters, the quantity P2 bounds, and the bridge from cocycles: under a trivial action the cocycle at a positive word is the product of its letters.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.AbsorbingWord

open MvPolynomial

universe u v w

variable {K₀ : Type u} {κ : Type v} {T : Type*} {ι : Type w} [Field K₀] [Field κ] [Algebra K₀ κ]
  [Monoid T] {C : Coords K₀ κ T ι}

theorem vanishingIdeal_le_of_forall_exists {σ σ' : Type*} {F : (σ → κ) → T}
    {G : (σ' → κ) → T} (h : ∀ β, ∃ β', G β' = F β) :
    vanishingIdeal C G ≤ vanishingIdeal C F := by
  intro f hf β
  obtain ⟨β', hβ'⟩ := h β
  rw [← hβ']
  exact hf β'

/-- The product of two families, with disjoint parameters. -/
def prodFamily {σ τ : Type*} (F : (σ → κ) → T) (G : (τ → κ) → T) : (σ ⊕ τ → κ) → T :=
  fun β => F (β ∘ Sum.inl) * G (β ∘ Sum.inr)

theorem vanishingIdeal_append {n : ℕ} {σ : Type*} (A : Fin n → (σ → κ) → T)
    (u v : List (Fin n)) :
    vanishingIdeal C (wordFamily A (u ++ v)) =
      vanishingIdeal C (prodFamily (wordFamily A u) (wordFamily A v)) := by
  have h₁ : ∀ u : List (Fin n), ∀ β, ∃ β₁ β₂,
      wordFamily A (u ++ v) β = wordFamily A u β₁ * wordFamily A v β₂ := by
    intro u
    induction u with
    | nil => exact fun β => ⟨0, β, (one_mul _).symm⟩
    | cons j u ih =>
      intro β
      obtain ⟨β₁, β₂, h⟩ := ih fun p => β (p.1.succ, p.2)
      refine ⟨consParam j (fun s => β (⟨0, Nat.succ_pos _⟩, s)) β₁, β₂, ?_⟩
      rw [wordFamily_consParam, mul_assoc, ← h]
      rfl
  have h₂ : ∀ u : List (Fin n), ∀ β₁ β₂, ∃ β,
      wordFamily A (u ++ v) β = wordFamily A u β₁ * wordFamily A v β₂ := by
    intro u
    induction u with
    | nil => exact fun _ β₂ => ⟨β₂, (one_mul _).symm⟩
    | cons j u ih =>
      intro β₁ β₂
      obtain ⟨β, h⟩ := ih (fun p => β₁ (p.1.succ, p.2)) β₂
      refine ⟨consParam (l := u ++ v) j (fun s => β₁ (⟨0, Nat.succ_pos _⟩, s)) β, ?_⟩
      rw [← consParam_eta β₁, wordFamily_consParam, mul_assoc, ← h]
      rfl
  refine le_antisymm (vanishingIdeal_le_of_forall_exists fun β => ?_)
    (vanishingIdeal_le_of_forall_exists fun β => ?_)
  · obtain ⟨β', h⟩ := h₂ u (β ∘ Sum.inl) (β ∘ Sum.inr)
    exact ⟨β', h⟩
  · obtain ⟨β₁, β₂, h⟩ := h₁ u β
    exact ⟨Sum.elim β₁ β₂, h.symm⟩

/-- Evaluation of a polynomial in two sets of variables, after splitting them. -/
theorem aeval_sumElim {σ S : Type*} (Q : MvPolynomial (σ ⊕ S) K₀) (β : σ → κ) (y : S → κ) :
    aeval (Sum.elim β y) Q =
      eval β (map (aeval y).toRingHom (sumAlgEquiv K₀ σ S Q)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [sumAlgEquiv_C_inl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with s | d
    · simp [hp, sumAlgEquiv_X_inl]
    · simp [hp, sumAlgEquiv_X_inr]

/-- Propagation: for a polynomial family `F`, an inclusion of vanishing ideals passes to the
products with `F`. Expand a polynomial in the coordinates of `F β * y` in the monomials of `β`;
each coefficient is a polynomial over `K₀` in the coordinates of `y`. -/
theorem vanishingIdeal_prodFamily_le [Infinite κ] {σ τ τ' : Type*} {F : (σ → κ) → T}
    (hF : IsPolyFamily C F) {G : (τ → κ) → T} {G' : (τ' → κ) → T}
    (h : vanishingIdeal C G' ≤ vanishingIdeal C G) :
    vanishingIdeal C (prodFamily F G') ≤ vanishingIdeal C (prodFamily F G) := by
  obtain ⟨⟨P, hP⟩, -⟩ := hF
  intro f hf
  let H : MvPolynomial (σ ⊕ (ℕ × ι)) K₀ :=
    bind₁ (Sum.elim (fun c => rename Sum.inl (P c)) fun d => X (Sum.inr d)) (bind₁ C.mulPoly f)
  let H' := sumAlgEquiv K₀ σ (ℕ × ι) H
  have key : ∀ (β : σ → κ) (y : T),
      aeval (C.coord (F β * y)) f = eval β (map (aeval (C.coord y)).toRingHom H') := by
    intro β y
    have hin : (fun i => aeval (Sum.elim β (C.coord y))
        (Sum.elim (fun c => rename Sum.inl (P c)) (fun d => X (Sum.inr d)) i)) =
        Sum.elim (C.coord (F β)) (C.coord y) := by
      funext i
      rcases i with d | d <;> simp [aeval_rename, hP]
    have hc : C.coord (F β * y) =
        fun c => aeval (Sum.elim (C.coord (F β)) (C.coord y)) (C.mulPoly c) :=
      funext fun c => C.coord_mul _ _ c
    rw [← aeval_sumElim, aeval_bind₁, aeval_bind₁, hin, hc]
  have hzero : ∀ y, (∀ e, aeval (C.coord y) (H'.coeff e) = 0) →
      map (aeval (C.coord y)).toRingHom H' = 0 := by
    intro y hy
    ext e
    simpa [coeff_map] using hy e
  have hcoeff : ∀ e, H'.coeff e ∈ vanishingIdeal C G' := by
    intro e β'
    have h0 : map (aeval (C.coord (G' β'))).toRingHom H' = 0 := by
      apply MvPolynomial.funext
      intro β
      rw [← key, map_zero]
      exact hf (Sum.elim β β')
    simpa [coeff_map] using congrArg (fun p => p.coeff e) h0
  intro β
  change aeval (C.coord (F (β ∘ Sum.inl) * G (β ∘ Sum.inr))) f = 0
  rw [key, hzero _ fun e => h (hcoeff e) _, map_zero]

/-- The block word of length `m + 1` is the block followed by the block word of length `m`. -/
theorem vanishingIdeal_blockWord_succ {n : ℕ} {σ : Type*} (A : Fin n → (σ → κ) → T) (m : ℕ) :
    vanishingIdeal C (wordFamily A (blockWord n (m + 1))) =
      vanishingIdeal C (prodFamily (wordFamily A (List.finRange n))
        (wordFamily A (blockWord n m))) := by
  rw [blockWord_succ, vanishingIdeal_append]

theorem length_blockWord (n m : ℕ) : (blockWord n m).length = m * n := by
  induction m with
  | zero => simp [blockWord]
  | succ m ih => rw [blockWord_succ, List.length_append, List.length_finRange, ih, Nat.succ_mul,
      Nat.add_comm]

/-- Equal rank at `m` and `m + 1` gives equal block ideals. -/
theorem vanishingIdeal_blockWord_eq_of_polyRank_le [Infinite κ] [Finite ι] (hC : C.DegMul)
    {n : ℕ} {σ : Type*} {A : Fin n → (σ → κ) → T} (hA : ∀ j, IsPolyFamily C (A j))
    (h0 : ∀ j, A j 0 = 1) {m : ℕ}
    (h : polyRank C (wordFamily A (blockWord n (m + 1))) ≤
      polyRank C (wordFamily A (blockWord n m))) :
    vanishingIdeal C (wordFamily A (blockWord n (m + 1))) =
      vanishingIdeal C (wordFamily A (blockWord n m)) := by
  have hle := vanishingIdeal_blockWord_succ_le (C := C) h0 m
  have hp := fun k => isPolyFamily_wordFamily hC hA (blockWord n k)
  have := vanishingIdeal_isPrime (hp (m + 1))
  have := vanishingIdeal_isPrime (hp m)
  have := finiteType_quotient_vanishingIdeal (hp (m + 1)).2.choose_spec
  have hinj := injective_of_trdeg_le (Ideal.Quotient.factorₐ K₀ hle)
    (Ideal.Quotient.factor_surjective hle) h
  refine le_antisymm hle fun f hf => ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hinj
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hf

/-- One equality of consecutive block ideals gives equality for all later block words. -/
theorem vanishingIdeal_blockWord_eq_of_eq [Infinite κ] (hC : C.DegMul) {n : ℕ} {σ : Type*}
    {A : Fin n → (σ → κ) → T} (hA : ∀ j, IsPolyFamily C (A j)) {m : ℕ}
    (h : vanishingIdeal C (wordFamily A (blockWord n (m + 1))) =
      vanishingIdeal C (wordFamily A (blockWord n m)))
    {m' : ℕ} (hm : m ≤ m') :
    vanishingIdeal C (wordFamily A (blockWord n m')) =
      vanishingIdeal C (wordFamily A (blockWord n m)) := by
  have hF := isPolyFamily_wordFamily hC hA (List.finRange n)
  have step : ∀ k, m ≤ k → vanishingIdeal C (wordFamily A (blockWord n (k + 1))) =
      vanishingIdeal C (wordFamily A (blockWord n k)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k _ ih =>
      rw [vanishingIdeal_blockWord_succ, vanishingIdeal_blockWord_succ (m := k)]
      exact le_antisymm (vanishingIdeal_prodFamily_le hF ih.le)
        (vanishingIdeal_prodFamily_le hF ih.ge)
  induction m', hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [step k hk, ih]

/-- Words of letters of degree at most `d₀` have degree at most `length * d₀`. -/
theorem degLE_wordFamily (hC : C.DegMul) {n : ℕ} {σ : Type*} {A : Fin n → (σ → κ) → T}
    {d₀ : ℕ} (hd : ∀ j β, C.DegLE (A j β) d₀) :
    ∀ (w : List (Fin n)) β, C.DegLE (wordFamily A w β) (w.length * d₀)
  | [], _ => show C.DegLE 1 _ from C.degLE_one.mono (Nat.zero_le _)
  | j :: w, _ => (hC _ _ _ _ (hd j _) (degLE_wordFamily hC hd w _)).mono
      (by rw [List.length_cons, Nat.succ_mul, Nat.add_comm])

theorem exists_succ_le_of_le (r : ℕ → ℕ) {R : ℕ} (h : r (R + 1) ≤ R) :
    ∃ m ≤ R, r (m + 1) ≤ r m := by
  by_contra hne
  simp only [not_exists, not_and, not_le] at hne
  have : ∀ k ≤ R + 1, k ≤ r k := by
    intro k
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih => exact fun hk => (ih (by omega)).trans_lt (hne k (by omega))
  have := this (R + 1) le_rfl
  omega

/-- P3: under a uniform rank bound `R`, some block word of length `m ≤ R` is absorbing, its
vanishing ideal vanishes at every value of every word, and every word has τ-degree at most
`m n d₀`. -/
theorem exists_absorbing [Infinite κ] [Finite ι] (hC : C.DegMul) {n : ℕ} {σ : Type*}
    {A : Fin n → (σ → κ) → T} (hA : ∀ j, IsPolyFamily C (A j)) (h0 : ∀ j, A j 0 = 1)
    {d₀ : ℕ} (hd : ∀ j β, C.DegLE (A j β) d₀) {R : ℕ}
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
  have heq := vanishingIdeal_blockWord_eq_of_polyRank_le hC hA h0 (m := m)
    (by rw [hr, hr]; exact_mod_cast hm)
  have hanti : Antitone I := antitone_nat_of_succ_le (vanishingIdeal_blockWord_succ_le h0)
  have habs : ∀ w : List (Fin n), I m ≤ vanishingIdeal C (wordFamily A w) := by
    intro w
    refine le_trans ?_ (vanishingIdeal_blockWord_le h0 w)
    rcases le_total m w.length with hl | hl
    · exact (vanishingIdeal_blockWord_eq_of_eq hC hA heq hl).ge
    · exact hanti hl
  refine ⟨m, hmR, fun w β f hf => habs w hf β, fun w β c hc => ?_⟩
  have hX : (X c : MvPolynomial (ℕ × ι) K₀) ∈ I m := fun β' => by
    rw [aeval_X]
    exact degLE_wordFamily hC hd _ β' c (by rwa [length_blockWord])
  simpa using habs w hX β

/-- At algebraically independent parameters, the rank of a polynomial family is the
transcendence degree of its coordinates. -/
theorem lift_polyRank_eq_trdeg [Infinite κ] {σ : Type*} {F : (σ → κ) → T}
    (hF : IsPolyFamily C F) {β : σ → κ} (hβ : AlgebraicIndependent K₀ β) :
    Cardinal.lift.{v} (polyRank C F) =
      Cardinal.lift.{max u w}
        (Algebra.trdeg K₀ (Algebra.adjoin K₀ (Set.range (C.coord (F β))))) := by
  obtain ⟨⟨P, hP⟩, -⟩ := hF
  have hI : vanishingIdeal C F = RingHom.ker (aeval (C.coord (F β))) := by
    ext f
    rw [RingHom.mem_ker]
    refine ⟨fun hf => hf β, fun hf => ?_⟩
    rw [vanishingIdeal_eq_ker hP, RingHom.mem_ker]
    apply (algebraicIndependent_iff_injective_aeval.mp hβ)
    rw [map_zero, ← hf, aeval_bind₁, show C.coord (F β) = fun c => aeval β (P c) from
      funext (hP β)]
  let e := ((Ideal.quotientEquivAlgOfEq K₀ (hI.trans (AlgHom.ker_rangeRestrict _).symm)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (aeval (C.coord (F β))).rangeRestrict_surjective)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval K₀ (C.coord (F β))).symm)
  exact e.lift_trdeg_eq

end Singularity.Charts.AbsorbingWord

namespace Singularity.Charts.BoundaryCocycle

/-- Under a trivial action a cocycle is a homomorphism, so its value at a word in the letters
`f i` is the product of its values at the letters. -/
theorem IsCocycle.evalWord_eq_prod {G T : Type*} [Group G] [Monoid T]
    [MulDistribMulAction G T] (htriv : ∀ (g : G) (x : T), g • x = x) {M : G → Tˣ}
    (hM : IsCocycle M) {ι : Type*} (f : ι → G) (w : List ι) :
    (M (evalWord f (w.map fun i => (i, true))) : T) = (w.map fun i => (M (f i) : T)).prod := by
  induction w with
  | nil => simp [evalWord, hM.apply_one]
  | cons i w ih =>
    have hw : evalWord f ((i :: w).map fun i => (i, true)) =
        f i * evalWord f (w.map fun i => (i, true)) := by
      simp [evalWord]
    rw [hw, hM, htriv, ih, List.map_cons, List.prod_cons]

end Singularity.Charts.BoundaryCocycle
