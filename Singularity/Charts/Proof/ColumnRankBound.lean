/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Singularity.Charts.GaussFlow
import Singularity.Charts.Proof.ColumnRank
import Singularity.Monomialization.Abhyankar.ResidueField

/-!
# The rank bound for orbit invariant residues

Steps P2b, P2c and P2 of the rank bound in the proof of Statement C (Volume 10, Section 21.3,
issue #1435). Elements of absolute value at most `1` at distance `0` from `M^alg` have residues
algebraic over the residue field of `M` (P2b). If `M` is algebraic over `B(y_1, …, y_m)`, at most
`m` such elements have residues algebraically independent over the residue field of `B` (P2c).
With P2a, residues fixed by every isometric automorphism of `Ω` that fixes `B` and `W(K)`, for `K`
algebraic over `k(x_1, …, x_n)`, have rank at most `n` over the residue field of `B` (P2).

## Main results

* `Charts.isAlgebraic_residue_of_distance_algHull_eq_zero`: P2b.
* `Charts.algebraicIndependent_of_algebraicIndependent_residue`: lifts of residues algebraically
  independent over the residue field of `E` are algebraically independent over `E`.
* `Charts.card_le_of_residue_algebraicIndependent`: P2c.
* `Charts.rank_le_of_orbitInvariant`: P2.

## The proof of P2c

Each `s_i` has `c_i ∈ M^alg` with `|s_i - c_i| < 1`, so `|c_i| ≤ 1` and `c_i` has the residue of
`s_i`. The monomials in the `c_i` have the monomials in the residues as residues, and these are
linearly independent over the residue field of `B`, so the monomials in the `c_i` are linearly
independent over `B`, that is, the `c_i` are algebraically independent over `B`. They are
algebraic over `B(y)`, so the algebraic matroid of `Ω` over `B` counts at most `m` of them.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A family is algebraically independent exactly when its monomials are linearly independent. -/
theorem algebraicIndependent_iff_linearIndependent_monomial {R A ι : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {x : ι → A} :
    AlgebraicIndependent R x ↔ LinearIndependent R fun d : ι →₀ ℕ => aeval x (monomial d (1 : R)) := by
  have h : Finsupp.linearCombination R (fun d : ι →₀ ℕ => aeval x (monomial d (1 : R))) =
      (aeval x).toLinearMap ∘ₗ (basisMonomials ι R).repr.symm.toLinearMap := by
    ext d
    simp [coe_basisMonomials]
  rw [algebraicIndependent_iff_injective_aeval,
    linearIndependent_iff_injective_finsuppLinearCombination, h, LinearMap.coe_comp,
    LinearEquiv.coe_coe]
  exact (Function.Injective.of_comp_iff' _ (basisMonomials ι R).repr.symm.bijective).symm

/-- A monomial in elements of absolute value at most `1` has absolute value at most `1`, and its
residue is the monomial in the residues. -/
theorem absVal_finsuppProd_le_one_and_residue {ι : Type*} {c : ι → HahnSeries ℝ κ}
    (hc : ∀ i, absVal (c i) ≤ 1) (d : ι →₀ ℕ) :
    absVal (d.prod fun i n => c i ^ n) ≤ 1 ∧
      residue (d.prod fun i n => c i ^ n) = d.prod fun i n => residue (c i) ^ n := by
  classical
  unfold Finsupp.prod
  induction d.support using Finset.induction_on with
  | empty => simp [residue, HahnSeries.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hp : absVal (c a ^ d a) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ zero_le (hc a)
    refine ⟨by rw [map_mul]; exact mul_le_one' hp ih.1, ?_⟩
    rw [residue_mul_of_absVal_le_one hp ih.1, residue_pow (hc a), ih.2]

/-- Lifts of absolute value at most `1` of residues algebraically independent over the residue
field of `E` are algebraically independent over `E`. -/
theorem algebraicIndependent_of_algebraicIndependent_residue
    {E : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*} {c : ι → HahnSeries ℝ κ}
    (hc : ∀ i, absVal (c i) ≤ 1)
    (hind : AlgebraicIndependent (IntermediateField.adjoin k (residueSet E)) fun i => residue (c i)) :
    AlgebraicIndependent E c := by
  rw [algebraicIndependent_iff_linearIndependent_monomial] at hind ⊢
  simp only [aeval_monomial, map_one, one_mul] at hind ⊢
  refine linearIndependent_of_linearIndependent_residue (IntermediateField.subset_adjoin k _)
    (fun d => (absVal_finsuppProd_le_one_and_residue hc d).1) ?_
  have h : (fun d : ι →₀ ℕ => residue (d.prod fun i n => c i ^ n)) =
      fun d => d.prod fun i n => residue (c i) ^ n :=
    funext fun d => (absVal_finsuppProd_le_one_and_residue hc d).2
  rw [h]
  exact hind

/-- An element of absolute value at most `1` at distance `0` from `M^alg` has a lift in `M^alg`
of absolute value at most `1` with the same residue. -/
theorem exists_mem_algHull_residue_eq {M : IntermediateField k (HahnSeries ℝ κ)}
    {s : HahnSeries ℝ κ} (hs1 : absVal s ≤ 1) (h : distance (algHull M) s = 0) :
    ∃ c ∈ algHull M, absVal c ≤ 1 ∧ residue c = residue s := by
  obtain ⟨c, hc, hsc⟩ := exists_lt_of_distance_lt (r := 1) (by rw [h]; exact zero_lt_one)
  refine ⟨c, hc, ?_, (residue_eq_of_absVal_sub_lt_one hsc).symm⟩
  rw [show c = s - (s - c) by ring]
  exact (Valuation.map_sub _ _ _).trans (max_le hs1 hsc.le)

/-- **P2b.** An element `s` with `|s| ≤ 1` at distance `0` from `M^alg` has a residue algebraic
over the residue field of `M`. -/
theorem isAlgebraic_residue_of_distance_algHull_eq_zero {M : IntermediateField k (HahnSeries ℝ κ)}
    {s : HahnSeries ℝ κ} (hs1 : absVal s ≤ 1) (h : distance (algHull M) s = 0) :
    IsAlgebraic (IntermediateField.adjoin k (residueSet M)) (residue s) := by
  obtain ⟨c, hc, hc1, hcs⟩ := exists_mem_algHull_residue_eq hs1 h
  rw [← hcs]
  exact isAlgebraic_residue_of_isAlgebraic hc1 (mem_algHull.1 hc)

/-- At most `m` elements algebraically independent over `B` are algebraic over `B(y_1, …, y_m)`. -/
theorem card_le_of_algebraicIndependent_of_isAlgebraic {B : IntermediateField k (HahnSeries ℝ κ)}
    {m r : ℕ} (y : Fin m → HahnSeries ℝ κ) {c : Fin r → HahnSeries ℝ κ}
    (hc : AlgebraicIndependent B c) (hcy : ∀ i, IsAlgebraic (adjoinTuple B y) (c i)) : r ≤ m := by
  have hle : ∀ a ∈ adjoinTuple B y, a ∈ IntermediateField.adjoin B (Set.range y) := by
    intro a ha
    refine (IntermediateField.mem_restrictScalars k).1
      ((IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun b hb => ?_) ?_)) ha)
    · exact (IntermediateField.adjoin B (Set.range y)).algebraMap_mem (⟨b, hb⟩ : B)
    · rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin B _ ⟨i, rfl⟩
  let f : adjoinTuple B y →+* IntermediateField.adjoin B (Set.range y) :=
    RingHom.codRestrict (algebraMap (adjoinTuple B y) (HahnSeries ℝ κ)) _ fun a => hle a a.2
  let Mt := AlgebraicIndependent.matroid B (HahnSeries ℝ κ)
  have hsub : Set.range c ⊆ Mt.closure (Set.range y) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact IntermediateField.isAlgebraic_adjoin_iff.1
      (isAlgebraic_of_ringHom f f.injective (fun _ => rfl) (hcy i))
  have hind : Mt.Indep (Set.range c) :=
    AlgebraicIndependent.matroid_indep_iff.2 hc.to_subtype_range
  have hcard := (hind.encard_le_eRk_of_subset hsub).trans
    (((Mt.eRk_closure_eq _).le).trans (Mt.eRk_le_encard _))
  rw [hc.injective.encard_range, ← Set.image_univ] at hcard
  have := hcard.trans (Set.encard_image_le y Set.univ)
  simpa using this

/-- **P2c.** Let `M` be algebraic over `B(y_1, …, y_m)` and `s_1, …, s_r` elements with
`|s_i| ≤ 1` at distance `0` from `M^alg`. If the residues of the `s_i` are algebraically
independent over the residue field of `B`, then `r ≤ m`. -/
theorem card_le_of_residue_algebraicIndependent {B M : IntermediateField k (HahnSeries ℝ κ)}
    {m : ℕ} (y : Fin m → HahnSeries ℝ κ) (hy : ∀ f ∈ M, IsAlgebraic (adjoinTuple B y) f)
    {r : ℕ} (s : Fin r → HahnSeries ℝ κ) (hs1 : ∀ i, absVal (s i) ≤ 1)
    (hsM : ∀ i, distance (algHull M) (s i) = 0)
    (hind : AlgebraicIndependent (IntermediateField.adjoin k (residueSet B)) (residue ∘ s)) :
    r ≤ m := by
  choose c hcM hc1 hcs using fun i => exists_mem_algHull_residue_eq (hs1 i) (hsM i)
  have hcind : AlgebraicIndependent B c := algebraicIndependent_of_algebraicIndependent_residue hc1
    (by rw [show (fun i => residue (c i)) = residue ∘ s from funext hcs]; exact hind)
  -- The field generated by `B(y)` and `M` is algebraic over `B(y)`, and each `c_i` over it.
  let G := IntermediateField.adjoin k ((adjoinTuple B y : Set (HahnSeries ℝ κ)) ∪ M)
  have hBG : adjoinTuple B y ≤ G := fun t ht => IntermediateField.subset_adjoin k _ (Or.inl ht)
  have hMG : M ≤ G := fun t ht => IntermediateField.subset_adjoin k _ (Or.inr ht)
  have hG : ∀ g ∈ G, IsAlgebraic (adjoinTuple B y) g := fun g hg =>
    isAlgebraic_of_mem_adjoin (fun t ht => ht.elim
      (fun ht => isAlgebraic_algebraMap (⟨t, ht⟩ : adjoinTuple B y)) (hy t)) hg
  exact card_le_of_algebraicIndependent_of_isAlgebraic y hcind fun i =>
    isAlgebraic_trans hBG hG (isAlgebraic_of_le hMG (mem_algHull.1 (hcM i)))

/-- **P2.** Let `Ω` be large over `k` with `κ` algebraically closed, `B` a subfield with
`trdeg_k B ≤ ℵ₀`, `K` a subfield algebraic over `k(x_1, …, x_n)` and `W` a ring automorphism of
`Ω` that fixes `k`. If `s_1, …, s_r` with `|s_i| ≤ 1` are fixed by every isometric automorphism of
`Ω` that fixes `B` and `W(K)`, and their residues are algebraically independent over the residue
field of `B`, then `r ≤ n`. The hypothesis `hinv` is the consequence of (Sep2*), the residue level
separation hypothesis; it is carried as an explicit hypothesis and never as an axiom. -/
theorem rank_le_of_orbitInvariant [IsAlgClosed κ] (hk : IsLarge k κ)
    {B K : IntermediateField k (HahnSeries ℝ κ)} (hB : Algebra.trdeg k B ≤ Cardinal.aleph0)
    {n : ℕ} (x : Fin n → HahnSeries ℝ κ)
    (hK : ∀ f ∈ K, IsAlgebraic (adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f)
    (W : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
    (hWk : ∀ c : k, W (algebraMap k (HahnSeries ℝ κ) c) = algebraMap k (HahnSeries ℝ κ) c)
    {r : ℕ} (s : Fin r → HahnSeries ℝ κ) (hs1 : ∀ i, absVal (s i) ≤ 1)
    (hinv : ∀ σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric σ → (∀ f ∈ B, σ f = f) →
      (∀ f ∈ K, σ (W f) = W f) → ∀ i, σ (s i) = s i)
    (hind : AlgebraicIndependent (IntermediateField.adjoin k (residueSet B)) (residue ∘ s)) :
    r ≤ n := by
  let W' : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ := AlgEquiv.ofRingEquiv hWk
  let M0 := adjoinTuple B fun i => W (x i)
  -- `W` maps `k(x)` into `B(W x)`.
  have hle : adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x ≤
      M0.map W'.symm.toAlgHom := by
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun a ha => ?_) ?_)
    · obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 ha
      exact IntermediateField.algebraMap_mem _ c
    · rintro _ ⟨i, rfl⟩
      exact (IntermediateField.mem_map _).2
        ⟨W (x i), mem_adjoinTuple B _ i, W'.symm_apply_apply (x i)⟩
  have hWF : ∀ a ∈ adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x,
      W a ∈ M0 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := (IntermediateField.mem_map _).1 (hle ha)
    exact (W'.apply_symm_apply b).symm ▸ hb
  let φ : adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x →+* M0 :=
    RingHom.codRestrict (W.toRingHom.comp (algebraMap (adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x)
      (HahnSeries ℝ κ))) M0 fun a => hWF a a.2
  have hWK : ∀ f ∈ K, W f ∈ algHull M0 := fun f hf => mem_algHull.2 <|
    (hK f hf).ringHom_of_comp_eq φ W.toRingHom φ.injective (RingHom.ext fun _ => rfl)
  have hM : Algebra.trdeg k (algHull M0) ≤ Cardinal.aleph0 := by
    rw [trdeg_eq_of_isAlgebraic (le_algHull M0) fun _ hy => mem_algHull.1 hy]
    exact trdeg_adjoinTuple_le_aleph0 hB _
  refine card_le_of_residue_algebraicIndependent (M := algHull M0) (fun i => W (x i))
    (fun f hf => mem_algHull.1 hf) s hs1 (fun i => ?_) hind
  exact distance_algHull_eq_zero_of_forall_isIsometric hk hM fun σ hσ hσM =>
    hinv σ hσ (fun f hf => hσM f (le_algHull _ (le_adjoinTuple B _ hf)))
      (fun f hf => hσM _ (hWK f hf)) i

end Singularity.Charts
