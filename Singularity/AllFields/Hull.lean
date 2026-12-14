/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.SetTheory.Cardinal.Subfield
import Singularity.AllFields.SeparablyPlaced

/-!
# The separable hull

Definition 23.1.6 of Volume 10 of the handbook. The separable hull `C_K(S)` of a subset `S` of a field `K` is the smallest subfield of `K` that contains `S` and is separably placed in `K`. It is the natural field of definition of a scheme whose coefficients lie in `S`.

## Main definitions

* `sepHull p S`: the intersection of the subfields of `K` that contain `S` and are separably placed in `K`.

## Main results

* `subset_sepHull`: `S ⊆ C_K(S)`.
* `sepHull_le`: `C_K(S)` lies in every separably placed subfield that contains `S`.
* `isSeparablyPlaced_sInf`: Proposition 23.1.7(a). An intersection of separably placed subfields is separably placed.
* `sepHull_spec`: `C_K(S)` is the smallest subfield of `K` that contains `S` and is separably placed in `K`.
* `countable_sepHull`: Proposition 23.1.7(b). The hull of a countable set is countable.

## The proof

The book proves Proposition 23.1.7(a) with the reduced row echelon bases of the spaces of relations. This file argues by induction on a finite set `B ⊆ T`, where `T` is the intersection. Let `B = {b₀} ∪ B'` be linearly independent over `T^p`. By induction `B'` is linearly independent over `K^p`. A relation over `K^p` with coefficient `1` at `b₀` writes `b₀` in terms of `B'`, and its coefficients are unique. Each separably placed `E ⊇ T` has a relation over `E^p` (else `B` would be independent over `K^p`), and its coefficient at `b₀` is not `0` because `B'` is independent. After division by this coefficient it is the unique relation, so its coefficients lie in `E`, because the Frobenius of `K` is injective. So they lie in `T`, and `B` is dependent over `T^p`.

For Proposition 23.1.7(b) the book adjoins, again and again, the `p`-th roots of the entries of the reduced row echelon bases of the spaces of relations. The proof here adjoins instead, for each finite `B` in the field built so far and each `b₀ ∈ B`, the coefficients of one chosen relation `∑_{b ∈ B} z_b^p b = 0` over `K^p` with `z_{b₀} = 1`, if there is one. This needs no uniqueness: the union `C` of the fields so built is countable when `S` is, and if a finite `B ⊆ C` is dependent over `K^p`, with a nonzero coefficient at `b₀`, the chosen relation for `B` and `b₀` has its coefficients in `C`, so `B` is dependent over `C^p`. So `C` is separably placed and contains `C_K(S)`.

## What is not here

Part (c) of Proposition 23.1.7, the hull of `S` in `C_K(S)` is `C_K(S)`, is `sepHull_sepHull` in `Singularity/AllFields/OwnHull.lean`, since its proof uses Lemma 23.1.2(b).
-/

namespace Singularity

variable {K : Type*} [Field K] (p : ℕ)

/-- The **separable hull** `C_K(S)` of a subset `S` of `K` (Definition 23.1.6): the intersection of all subfields of `K` that contain `S` and are separably placed in `K`. -/
def sepHull (S : Set K) : Subfield K :=
  sInf {E | S ⊆ E ∧ IsSeparablyPlaced p E}

variable {p}

/-- The hull contains `S`. -/
theorem subset_sepHull (S : Set K) : S ⊆ sepHull p S :=
  fun _ hx => Subfield.mem_sInf.mpr fun _ hE => hE.1 hx

/-- The hull lies in every separably placed subfield that contains `S`. -/
theorem sepHull_le {S : Set K} {E : Subfield K} (hS : S ⊆ E) (hE : IsSeparablyPlaced p E) :
    sepHull p S ≤ E :=
  sInf_le ⟨hS, hE⟩

/-- **Proposition 23.1.7(a).** An intersection of subfields that are separably placed in `K` is separably placed in `K`. -/
theorem isSeparablyPlaced_sInf [Fact p.Prime] [CharP K p] {𝓔 : Set (Subfield K)}
    (h𝓔 : ∀ E ∈ 𝓔, IsSeparablyPlaced p E) : IsSeparablyPlaced p (sInf 𝓔) := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hdiv (y : K → K) (s : Finset K) (c : K) (h : ∑ b ∈ s, y b ^ p * b = 0) :
      ∑ b ∈ s, (y b / c) ^ p * b = 0 := by
    simp_rw [div_pow, div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul, h, zero_mul]
  rw [isSeparablyPlaced_iff]
  intro B
  induction B using Finset.induction_on with
  | empty => simp
  | insert b₀ B hb₀ ih =>
    intro hBT hT y hy
    rw [Finset.coe_insert, Set.insert_subset_iff] at hBT
    have hK := ih hBT.2 fun a ha hs b hb => by
      have h0 := hT (Function.update a b₀ 0) (fun x hx => ?_) ?_ b (Finset.mem_insert_of_mem hb)
      · rwa [Function.update_of_ne (ne_of_mem_of_not_mem hb hb₀)] at h0
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · simp
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hx hb₀)]; exact ha x hx
      · rw [Finset.sum_insert hb₀, Function.update_self, zero_pow hp, zero_mul, zero_add, ← hs]
        exact Finset.sum_congr rfl fun x hx => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hx hb₀)]
    -- A relation over `K^p` with coefficient `0` at `b₀` is a relation on `B`.
    have hzero (a : K → K) (hs : ∑ b ∈ insert b₀ B, a b ^ p * b = 0) (ha : a b₀ = 0) :
        ∀ b ∈ B, a b = 0 := by
      rw [Finset.sum_insert hb₀, ha, zero_pow hp, zero_mul, zero_add] at hs
      exact hK a hs
    by_contra hne
    have hy₀ : y b₀ ≠ 0 := fun h0 => hne fun b hb => by
      rcases Finset.mem_insert.1 hb with rfl | hb
      exacts [h0, hzero y hy h0 b hb]
    set z := fun x => y x / y b₀
    have hz : ∑ b ∈ insert b₀ B, z b ^ p * b = 0 := hdiv y _ _ hy
    have hz₀ : z b₀ = 1 := div_self hy₀
    -- Each coefficient of `z` lies in every `E ∈ 𝓔`.
    have hzE : ∀ b ∈ insert b₀ B, z b ∈ sInf 𝓔 := by
      intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [hz₀]; exact one_mem _
      refine Subfield.mem_sInf.2 fun E hE => ?_
      have hsep := isSeparablyPlaced_iff.1 (h𝓔 E hE) (insert b₀ B)
        (by rw [Finset.coe_insert, Set.insert_subset_iff]
            exact ⟨Subfield.mem_sInf.1 hBT.1 E hE, fun x hx => Subfield.mem_sInf.1 (hBT.2 hx) E hE⟩)
      by_contra hzb
      apply hy₀
      refine hsep (fun a ha hs => ?_) y hy b₀ (Finset.mem_insert_self _ _)
      by_contra ha'
      push Not at ha'
      obtain ⟨b', hb', hab'⟩ := ha'
      have ha₀ : a b₀ ≠ 0 := fun h0 => hab' <| by
        rcases Finset.mem_insert.1 hb' with rfl | hb'
        exacts [h0, hzero a hs h0 b' hb']
      set w := fun x => a x / a b₀
      have hw : ∀ b ∈ B, z b - w b = 0 := by
        have hw' : ∑ b ∈ insert b₀ B, w b ^ p * b = 0 := hdiv a _ _ hs
        refine hzero (fun x => z x - w x) ?_ (by simp [hz₀, w, ha₀])
        show ∑ b ∈ insert b₀ B, (z b - w b) ^ p * b = 0
        simp_rw [sub_pow_char, sub_mul, Finset.sum_sub_distrib, hz, hw', sub_self]
      exact hzb (sub_eq_zero.1 (hw b hb) ▸ div_mem (ha b (Finset.mem_insert_of_mem hb))
        (ha b₀ (Finset.mem_insert_self _ _)))
    exact one_ne_zero (hz₀ ▸ hT z hzE hz b₀ (Finset.mem_insert_self _ _))

/-- **The hull is the smallest separably placed subfield containing `S`** (Proposition 23.1.7(a) and Definition 23.1.6). -/
theorem sepHull_spec [Fact p.Prime] [CharP K p] (S : Set K) :
    IsLeast {E : Subfield K | S ⊆ E ∧ IsSeparablyPlaced p E} (sepHull p S) :=
  ⟨⟨subset_sepHull S, isSeparablyPlaced_sInf fun _ hE => hE.2⟩, fun _ hE => sepHull_le hE.1 hE.2⟩

section Countable

open Classical in
/-- A relation `∑_{b ∈ B} z_b^p b = 0` over `K^p` with `z_{b₀} = 1`, if there is one. -/
private noncomputable def chosenRel (p : ℕ) (B : Finset K) (b₀ : K) : K → K :=
  if h : ∃ z : K → K, z b₀ = 1 ∧ ∑ b ∈ B, z b ^ p * b = 0 then h.choose else 0

/-- The coefficients of the chosen relations among the elements of a set `T`. -/
private def relCoeffs (p : ℕ) (T : Set K) : Set K :=
  ⋃ B ∈ {B : Finset K | (B : Set K) ⊆ T}, ⋃ b₀ ∈ (B : Set K), chosenRel p B b₀ '' B

/-- The fields `E_j`: `E_0` is generated by `S`, and `E_{j+1}` by `E_j` and the coefficients of
the chosen relations among its elements. -/
private noncomputable def hullStep (p : ℕ) (S : Set K) : ℕ → Subfield K
  | 0 => Subfield.closure S
  | j + 1 => Subfield.closure (hullStep p S j ∪ relCoeffs p (hullStep p S j))

private theorem countable_closure {T : Set K} (hT : T.Countable) :
    (Subfield.closure T : Set K).Countable :=
  Cardinal.le_aleph0_iff_set_countable.1 ((Subfield.cardinalMk_closure_le_max T).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.2 hT) le_rfl))

private theorem countable_relCoeffs {T : Set K} (hT : T.Countable) :
    (relCoeffs p T).Countable := by
  classical
  have := hT.to_subtype
  refine Set.Countable.biUnion ?_ fun B _ => Set.Countable.biUnion B.finite_toSet.countable
    fun b₀ _ => B.finite_toSet.countable.image _
  refine (Set.countable_range fun B : Finset T => B.map (Function.Embedding.subtype _)).mono ?_
  exact fun B hB => ⟨B.subtype (· ∈ T), Finset.subtype_map_of_mem fun _ hx => hB hx⟩

private theorem monotone_hullStep (S : Set K) : Monotone (hullStep p S) :=
  monotone_nat_of_le_succ fun _ _ hx => Subfield.subset_closure (Or.inl hx)

/-- **The hull of a countable set is countable** (Proposition 23.1.7(b)). -/
theorem countable_sepHull {S : Set K} (hS : S.Countable) : (sepHull p S : Set K).Countable := by
  classical
  have hdir := (monotone_hullStep (p := p) S).directed_le
  have hC : ((⨆ j, hullStep p S j : Subfield K) : Set K).Countable := by
    rw [Subfield.coe_iSup_of_directed hdir]
    refine Set.countable_iUnion fun j => ?_
    induction j with
    | zero => exact countable_closure hS
    | succ j ih => exact countable_closure (ih.union (countable_relCoeffs ih))
  -- A finite subset of the union lies in some `E_j`.
  have hfin (B : Finset K) (hB : (B : Set K) ⊆ (⨆ j, hullStep p S j : Subfield K)) :
      ∃ j, (B : Set K) ⊆ hullStep p S j := by
    induction B using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert b B _ ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at hB
      obtain ⟨i, hi⟩ := (Subfield.mem_iSup_of_directed hdir).1 hB.1
      obtain ⟨k, hk⟩ := ih hB.2
      refine ⟨max i k, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨monotone_hullStep S (le_max_left i k) hi,
        hk.trans (SetLike.coe_subset_coe.2 (monotone_hullStep S (le_max_right i k)))⟩
  refine hC.mono (SetLike.coe_subset_coe.2 (sepHull_le (fun x hx => ?_) ?_))
  · exact (le_iSup (hullStep p S) 0) (Subfield.subset_closure hx)
  rw [isSeparablyPlaced_iff]
  intro B hB hind y hy
  obtain ⟨j, hj⟩ := hfin B hB
  by_contra hne
  push Not at hne
  obtain ⟨b₀, hb₀, hy₀⟩ := hne
  have hex : ∃ z : K → K, z b₀ = 1 ∧ ∑ b ∈ B, z b ^ p * b = 0 := ⟨fun x => y x / y b₀,
    div_self hy₀, by simp_rw [div_pow, div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul, hy,
      zero_mul]⟩
  have hz : chosenRel p B b₀ b₀ = 1 ∧ ∑ b ∈ B, chosenRel p B b₀ b ^ p * b = 0 := by
    unfold chosenRel
    split_ifs
    exact hex.choose_spec
  refine one_ne_zero (hz.1 ▸ hind _ (fun b hb => ?_) hz.2 b₀ hb₀)
  refine (le_iSup (hullStep p S) (j + 1)) (Subfield.subset_closure (Or.inr ?_))
  exact Set.mem_biUnion hj (Set.mem_biUnion hb₀ (Set.mem_image_of_mem _ hb))

end Countable

end Singularity
