/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Perfect

/-!
# Counting bounds for the descent of Statement F

The proof of Statement F compares the size `g` of a graded `p`-basis of a valued field with the rational rank and the residue transcendence degree, and the hypothesis `rr(v) + s(v) < trdeg_k K` of Statement F gives `g < trdeg_k K`. A graded `p`-basis has two parts: elements whose values are independent modulo `p`-th powers of values, and elements whose residues are `p`-independent in the residue field. This file bounds each part, in the forms that Statement F uses.

* The values. Let `γ_1, ..., γ_m` be elements of a torsion-free commutative group `Γ`, such that no product `∏ γ_i ^ d_i` with `0 ≤ d_i < p`, not all `d_i = 0`, is a `p`-th power. Then the `γ_i` are linearly independent over `ℤ`, so `m ≤ dim_ℚ (ℚ ⊗ Γ)`.
* The residues. Let `k` be a perfect field and `L` a field over `k`. A finite `p`-independent subset `B` of `L` is algebraically independent over `k`, so `|B| ≤ trdeg_k L`.

## Main results

* `Singularity.linearIndependent_of_sum_smul_ne_smul`, `Singularity.card_le_rank_of_sum_smul_ne_smul`: the bound for the values.
* `Singularity.algebraicIndependent_of_isPIndependent`, `Singularity.card_le_trdeg_of_isPIndependent`: the bound for the residues.

## The proofs

For the values, let `∑ n_i γ_i = 0` in additive notation, with `n ≠ 0` and `∑ |n_i|` least. Write `n_i = d_i + p q_i` with `0 ≤ d_i < p`. Then `∑ d_i γ_i = p (-∑ q_i γ_i)` is `p` times an element, so every `d_i` is `0`. Hence `n_i = p q_i`, and `p ∑ q_i γ_i = 0` gives `∑ q_i γ_i = 0`, since `Γ` is torsion-free. But `0 < ∑ |q_i| < ∑ |n_i|`, a contradiction. The rank of `ℚ ⊗ Γ` over `ℚ` is the rank of `Γ` over `ℤ`.

For the residues, let `E = k(B)`, a finitely generated field over `k`. The set `B` stays `p`-independent in `E` (`Singularity.isPIndependent_of_map`), so `|B| ≤ pdeg E = trdeg_k E` (Theorem 3.2.4(e) and Proposition 3.2.5). The field `E` is algebraic over `k[B]`, so `B` contains a transcendence basis of `E`, and the count makes `B` itself a transcendence basis of `E`. So `B` is algebraically independent over `k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Module Singularity.Algebra TensorProduct

namespace Singularity

variable {p : ℕ}

section Values

variable {Γ : Type*} [AddCommGroup Γ] [Module.IsTorsionFree ℤ Γ]

/-- Let `γ : ι → Γ` be a finite family in a torsion-free abelian group, such that `∑ d_i γ_i` with `0 ≤ d_i < p` is `p` times an element only when every `d_i` is `0`. Then `γ` is linearly independent over `ℤ`. In multiplicative notation: if no product `∏ γ_i ^ d_i` with `d ≠ 0` is a `p`-th power, the `γ_i` are multiplicatively independent. -/
theorem linearIndependent_of_sum_smul_ne_smul [hp : Fact p.Prime] {ι : Type*} [Fintype ι]
    {γ : ι → Γ} (h : ∀ d : ι → Fin p, (∃ c : Γ, ∑ i, (d i : ℕ) • γ i = p • c) → d = 0) :
    LinearIndependent ℤ γ := by
  classical
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  rw [Fintype.linearIndependent_iff]
  suffices H : ∀ N : ℕ, ∀ n : ι → ℤ, ∑ i, (n i).natAbs ≤ N → ∑ i, n i • γ i = 0 → n = 0 from
    fun n hn i => congrFun (H _ n le_rfl hn) i
  intro N
  induction N with
  | zero =>
    intro n hN _
    funext i
    have := (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hN)) i (Finset.mem_univ i)
    simpa using this
  | succ N ih =>
    intro n hN hn
    -- the residues of `n` modulo `p` vanish
    let d : ι → Fin p := fun i => ⟨((n i) % p).toNat, by
      have h1 := Int.emod_nonneg (n i) hp0.ne'
      have h2 := Int.emod_lt_of_pos (n i) hp0
      omega⟩
    have hdn : ∀ i, ((d i : ℕ) : ℤ) = n i % p := fun i =>
      Int.toNat_of_nonneg (Int.emod_nonneg (n i) hp0.ne')
    have hd : d = 0 := h d ⟨-∑ i, (n i / p) • γ i, by
      have hsplit : ∀ i, n i • γ i = ((d i : ℕ) : ℤ) • γ i + (p : ℤ) • ((n i / p) • γ i) := by
        intro i
        rw [hdn, smul_smul, ← add_smul, Int.emod_add_mul_ediv]
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, ← Finset.smul_sum]
        at hn
      have h1 := eq_neg_of_add_eq_zero_left hn
      rw [smul_neg]
      simpa only [Nat.cast_smul_eq_nsmul] using h1⟩
    have hdvd : ∀ i, (p : ℤ) ∣ n i := fun i => by
      have : ((d i : ℕ) : ℤ) = 0 := by simp [hd]
      rw [hdn] at this
      exact Int.dvd_of_emod_eq_zero this
    -- so `n = p q` with `∑ q_i γ_i = 0`
    let q : ι → ℤ := fun i => n i / p
    have hnq : ∀ i, n i = p * q i := fun i => (Int.mul_ediv_cancel' (hdvd i)).symm
    have hq : ∑ i, q i • γ i = 0 := by
      have : (p : ℤ) • ∑ i, q i • γ i = 0 := by
        rw [Finset.smul_sum]
        simpa [smul_smul, ← hnq] using hn
      exact (smul_eq_zero.mp this).resolve_left hp0.ne'
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hle : ∀ i, (q i).natAbs ≤ (n i).natAbs := fun i => by
      rw [hnq, Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (by simpa using hp.out.pos)
    have hlt : (q j).natAbs < (n j).natAbs := by
      rw [hnq j, Int.natAbs_mul]
      have hqj : q j ≠ 0 := fun h0 => hj (by rw [hnq, h0, mul_zero]; rfl)
      have : 1 < (p : ℤ).natAbs := by simpa using hp.out.one_lt
      exact lt_mul_left (Int.natAbs_pos.mpr hqj) this
    have hsum : ∑ i, (q i).natAbs < ∑ i, (n i).natAbs :=
      Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt⟩
    have hq0 := ih q (by omega) hq
    exact hj (by rw [hnq, hq0]; simp)

/-- With the hypothesis of `Singularity.linearIndependent_of_sum_smul_ne_smul`, the family `γ` has at most `dim_ℚ (ℚ ⊗ Γ)` members. This bounds the part of a graded `p`-basis whose values are independent modulo `p`-th powers by the rational rank of Statement F. -/
theorem card_le_rank_of_sum_smul_ne_smul [Fact p.Prime] {ι : Type*} [Fintype ι] {γ : ι → Γ}
    (h : ∀ d : ι → Fin p, (∃ c : Γ, ∑ i, (d i : ℕ) • γ i = p • c) → d = 0) :
    (Fintype.card ι : Cardinal) ≤ Module.rank ℚ (ℚ ⊗[ℤ] Γ) := by
  rw [(TensorProduct.isBaseChange ℤ Γ ℚ).rank_eq]
  have := (linearIndependent_of_sum_smul_ne_smul h).cardinal_lift_le_rank
  rwa [Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.nat_le_lift_iff] at this

end Values

section Residues

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Let `k` be a perfect field and `L` a field over `k` of characteristic `p`. A finite `p`-independent subset `B` of `L` is algebraically independent over `k`. -/
theorem algebraicIndependent_of_isPIndependent [hp : Fact p.Prime] [PerfectField k] [CharP L p]
    {B : Finset L} (hB : IsPIndependent (⊥ : Subfield L) p B) :
    AlgebraicIndependent k ((↑) : B → L) := by
  classical
  set E := IntermediateField.adjoin k (B : Set L)
  have : CharP E p := (Algebra.charP_iff k E p).mp ((Algebra.charP_iff k L p).mpr inferInstance)
  have : Algebra.EssFiniteType k E :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_finset B)
  -- `B` seen in `E` stays `p`-independent
  let B' : Finset E := B.subtype (· ∈ E)
  have hmap : B'.map ⟨(E.val : E →+* L), (E.val : E →+* L).injective⟩ = B := by
    convert Finset.subtype_map_of_mem (p := (· ∈ E)) (s := B)
      (fun x hx => IntermediateField.subset_adjoin k _ hx)
    rfl
  have hB' : IsPIndependent (⊥ : Subfield E) p B' :=
    isPIndependent_of_map (E.val : E →+* L) (hmap ▸ hB)
  have hcard' : B'.card = B.card := by rw [← hmap, Finset.card_map]
  -- so `|B| ≤ pdeg E = trdeg_k E`
  obtain ⟨T, hT, hTdeg⟩ := exists_isPBasis_card_eq_trdeg (k := k) (L := E) (p := p)
  have hE : IsFFiniteField E p := isFFiniteField_iff_hasPBasis.mpr ⟨T, hT⟩
  have hle : B.card ≤ T.card := by
    have h1 := card_le_of_isPIndependent_of_isAlgebraic (M := E) (L := E) hE hB'
    rwa [IsPBasis.pDegree_eq hT, ENat.toNat_natCast, hcard'] at h1
  -- `B` generates `E`, so it is a transcendence basis of `E`
  let b : B → E := fun x => ⟨x, IntermediateField.subset_adjoin k _ x.2⟩
  have hbtop : IntermediateField.adjoin k (Set.range b) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact a.2
    · intro hx
      exact ⟨b ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range b)) E := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨fun x => by
      have hx : x ∈ IntermediateField.adjoin k (Set.range b) := hbtop ▸ IntermediateField.mem_top
      exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range b))⟩
  have hbE : IsTranscendenceBasis k b :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k b (by
      rw [hTdeg, Cardinal.mk_coe_finset]
      exact_mod_cast hle)
  exact hbE.1.map' (f := E.val) E.val.injective

/-- Let `k` be a perfect field and `L` a field over `k` of characteristic `p`. A finite `p`-independent subset of `L` has at most `trdeg_k L` elements. This bounds the part of a graded `p`-basis whose residues are `p`-independent by the residue transcendence degree of Statement F. -/
theorem card_le_trdeg_of_isPIndependent [Fact p.Prime] [PerfectField k] [CharP L p]
    {B : Finset L} (hB : IsPIndependent (⊥ : Subfield L) p B) :
    (B.card : Cardinal) ≤ Algebra.trdeg k L := by
  have := (algebraicIndependent_of_isPIndependent (k := k) hB).cardinalMk_le_trdeg
  rwa [Cardinal.mk_coe_finset] at this

end Residues

end Singularity
