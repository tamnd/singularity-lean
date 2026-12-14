/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Sylow

/-!
# Group theory of the wild-tame splitting

This file is issue G9-1 (#1351) of milestone "G9. Descent and alterations". It proves the group theory of note 41, Section 1.1: the Sylow normal form (Lemma 1.1), the condition (NpS) as a statement on the `p`-elements, and the local Sylow normal form (Lemma 1.3) from the Schur-Zassenhaus theorem of Mathlib. It also proves the group part of Lemma 1.4: (NpS) passes to each subgroup.

* Target: G9.4 (the wild-tame splitting, note 04 Proposition 2.5).
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Section 9.1 (the wild-tame splitting), Lemma 9.1.2 (this is Lemma 1.1 of note 41), Definition 9.1.1 (NpS), Lemma 9.1.4 (this is Lemma 1.3 of note 41) and Lemma 9.1.5 (this is Lemma 1.4 of note 41).
* Status: proved.
* Source: note 41 of the target tree, Section 1.1 and Section 6.4, item 1; tracking issue #1240.

## Main definitions

* `pElements p G`: the set of the elements of `G` of `p`-power order. For a stabilizer `I_x` this is the set `P_x` of note 41.

## Main results

* `sylow_mul_eq_top_of_index_pow`: let `H ≤ G` have index `p ^ a` and let `P` be a `p`-Sylow subgroup of the finite group `G`. Then `P H = G` (note 41, Lemma 1.1).
* `coe_sylow_eq_pElements`: a normal `p`-Sylow subgroup is the set of the `p`-elements.
* `pElements_isSubgroup_iff_normal_sylow`: the `p`-elements of a finite group form a subgroup if and only if the group has a normal `p`-Sylow subgroup. This is the condition (NpS) of note 41.
* `exists_complement_of_normal_sylow`: a normal `p`-Sylow subgroup `P` of a finite group `G` has a complement `H`, so `G = P ⋊ H`, and `H` has order `[G : P]`, prime to `p` (note 41, Lemma 1.3).
* `exists_normal_sylow_of_le`: if `G` has a normal `p`-Sylow subgroup `P`, then each subgroup `U` has a normal `p`-Sylow subgroup, and its `p`-elements are the elements of `U ∩ P` (note 41, Lemma 1.4, group part).

## Comparison with note 41

Note 41 states Lemma 1.3 with "any two complements are conjugate". Mathlib has the existence part of the Schur-Zassenhaus theorem, not the conjugacy part. Theorem 1.9 of note 41 uses only the existence. So this file proves the existence and does not state the conjugacy.

## References

* D. Gorenstein, *Finite Groups*, Harper and Row, 1968, Theorem 6.2.1.
-/

namespace Singularity.General.G9Descent

open Subgroup Pointwise

variable {G : Type*} [Group G] {p : ℕ}

/-- **The `p`-elements** (note 41, standing notation). The set of the elements `g` of `G` with `g ^ (p ^ n) = 1` for some `n`. For the stabilizer `I_x` of a point, this is the set `P_x` of note 41. -/
def pElements (p : ℕ) (G : Type*) [Group G] : Set G :=
  {g | ∃ n : ℕ, g ^ p ^ n = 1}

theorem mem_pElements {g : G} : g ∈ pElements p G ↔ ∃ n : ℕ, g ^ p ^ n = 1 :=
  Iff.rfl

/-- **Lemma 1.1 of note 41 (Sylow normal form, group form).** Let `G` be a finite group, let `H ≤ G` be a subgroup of index `p ^ a`, and let `P` be a `p`-Sylow subgroup of `G`. Then `P H = G`. -/
theorem sylow_mul_eq_top_of_index_pow [Finite G] [hp : Fact p.Prime] (P : Sylow p G)
    (H : Subgroup G) {a : ℕ} (hH : H.index = p ^ a) :
    (P : Set G) * (H : Set G) = Set.univ := by
  -- The index computation: `[P : P ∩ H] = [G : H]`.
  have h1 : (H ⊓ (P : Subgroup G)).relIndex P * (P : Subgroup G).index =
      (H ⊓ (P : Subgroup G)).index := relIndex_mul_index inf_le_right
  have h2 : (H ⊓ (P : Subgroup G)).relIndex H * H.index = (H ⊓ (P : Subgroup G)).index :=
    relIndex_mul_index inf_le_left
  rw [inf_relIndex_right] at h1
  have hI : (H ⊓ (P : Subgroup G)).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hcop : Nat.Coprime (p ^ a) (P : Subgroup G).index :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp.out).2 P.not_dvd_index)
  have hdvd : p ^ a ∣ H.relIndex P := by
    apply hcop.dvd_of_dvd_mul_right
    rw [h1, ← h2, hH]
    exact dvd_mul_left _ _
  have hne : H.relIndex P ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact hI h1.symm
  have hle : H.relIndex P ≤ H.index := by
    rw [← relIndex_top_right]
    exact relIndex_le_of_le_right le_top (by rw [relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)
  have heq : H.relIndex P = H.index :=
    le_antisymm hle (hH ▸ Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd)
  -- The map `P ⧸ (P ∩ H) → G ⧸ H` is injective between sets with the same number of elements.
  set e := quotientSubgroupOfEmbeddingOfLE H (le_top : (P : Subgroup G) ≤ ⊤)
  have hbij : Function.Bijective e := by
    apply e.injective.bijective_of_nat_card_le
    change ((H.subgroupOf ⊤).index) ≤ (H.subgroupOf (P : Subgroup G)).index
    change H.relIndex ⊤ ≤ H.relIndex P
    rw [relIndex_top_right, heq]
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨q, hq⟩ := hbij.2 (QuotientGroup.mk (⟨g, mem_top g⟩ : (⊤ : Subgroup G)))
  induction q using QuotientGroup.induction_on with
  | H x =>
    have hx : (QuotientGroup.mk (inclusion (le_top : (P : Subgroup G) ≤ ⊤) x) :
        (⊤ : Subgroup G) ⧸ H.subgroupOf ⊤) = QuotientGroup.mk ⟨g, mem_top g⟩ := hq
    rw [QuotientGroup.eq, mem_subgroupOf] at hx
    refine Set.mem_mul.2 ⟨x, x.2, (x : G)⁻¹ * g, ?_, by simp⟩
    simpa using hx

/-- A normal `p`-Sylow subgroup is the set of the `p`-elements (note 41, proof of Lemma 1.4). -/
theorem coe_sylow_eq_pElements [Finite G] [Fact p.Prime] (P : Sylow p G)
    (hP : (P : Subgroup G).Normal) : (P : Set G) = pElements p G := by
  ext g
  constructor
  · intro hg
    obtain ⟨k, hk⟩ := P.isPGroup' ⟨g, hg⟩
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  · rintro ⟨n, hn⟩
    have hz : IsPGroup p (zpowers g) := by
      rintro ⟨x, hx⟩
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
      refine ⟨n, Subtype.ext ?_⟩
      simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hn, one_zpow]
    obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
    have hPQ : (P : Subgroup G) ≤ Q := IsPGroup.le_sylow_of_normal P.isPGroup' Q
    have hQP : (Q : Subgroup G) = P := P.is_maximal' Q.isPGroup' hPQ
    have : g ∈ (Q : Subgroup G) := hQ (mem_zpowers g)
    rw [hQP] at this
    exact this

/-- **The condition (NpS)** (note 41, standing notation). The `p`-elements of a finite group `G` form a subgroup if and only if `G` has a normal `p`-Sylow subgroup. Then this subgroup is the set of the `p`-elements (`coe_sylow_eq_pElements`). -/
theorem pElements_isSubgroup_iff_normal_sylow [Finite G] [Fact p.Prime] :
    (∃ K : Subgroup G, (K : Set G) = pElements p G) ↔
      ∃ P : Sylow p G, (P : Subgroup G).Normal := by
  constructor
  · rintro ⟨K, hK⟩
    have hKp : IsPGroup p K := by
      rintro ⟨g, hg⟩
      have hg' : g ∈ pElements p G := hK ▸ hg
      obtain ⟨n, hn⟩ := hg'
      exact ⟨n, Subtype.ext (by simpa using hn)⟩
    obtain ⟨P, hKP⟩ := hKp.exists_le_sylow
    have hPK : (P : Subgroup G) ≤ K := by
      intro g hg
      obtain ⟨k, hk⟩ := P.isPGroup' ⟨g, hg⟩
      have : g ∈ pElements p G := ⟨k, by simpa using congrArg Subtype.val hk⟩
      rw [← hK] at this
      exact this
    have hEq : (P : Subgroup G) = K := le_antisymm hPK hKP
    refine ⟨P, ⟨fun n hn c => ?_⟩⟩
    rw [hEq] at hn ⊢
    have hn' : n ∈ pElements p G := hK ▸ hn
    obtain ⟨k, hk⟩ := hn'
    have : c * n * c⁻¹ ∈ pElements p G := ⟨k, by rw [conj_pow, hk, mul_one, mul_inv_cancel]⟩
    rw [← hK] at this
    exact this
  · rintro ⟨P, hP⟩
    exact ⟨P, coe_sylow_eq_pElements P hP⟩

/-- **Lemma 1.3 of note 41 (local Sylow normal form), existence part.** Let `P` be a normal `p`-Sylow subgroup of a finite group `G`. Then `P` has a complement `H`: each element of `G` is `x h` with `x ∈ P` and `h ∈ H` in exactly one way, so `G = P ⋊ H`. The order of `H` is `[G : P]`, which is prime to `p`. This is the Schur-Zassenhaus theorem of Mathlib. -/
theorem exists_complement_of_normal_sylow [Finite G] [hp : Fact p.Prime] (P : Sylow p G)
    (hP : (P : Subgroup G).Normal) :
    ∃ H : Subgroup G, IsComplement' (P : Subgroup G) H ∧
      Nat.card H = (P : Subgroup G).index ∧ Nat.Coprime (Nat.card H) p := by
  obtain ⟨H, hH⟩ := exists_right_complement'_of_coprime P.card_coprime_index
  have hcard : Nat.card H = (P : Subgroup G).index := by
    have h1 := hH.card_mul_card
    have h2 := (P : Subgroup G).card_mul_index
    have hpos : 0 < Nat.card (P : Subgroup G) := Nat.card_pos
    rw [← h2] at h1
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [h1])
  refine ⟨H, hH, hcard, ?_⟩
  rw [hcard]
  exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2 P.not_dvd_index).symm

/-- A complement `H` of a normal `p`-Sylow subgroup `P` is isomorphic to `G ⧸ P` (note 41, Lemma 1.3: `H_x ≅ I_x / P_x`). -/
noncomputable def complementMulEquivQuotient (P H : Subgroup G) [P.Normal]
    (hH : IsComplement' P H) : G ⧸ P ≃* H :=
  hH.symm.QuotientMulEquiv

/-- **Lemma 1.4 of note 41, group part.** Let `G` be a finite group with a normal `p`-Sylow subgroup `P`, and let `U ≤ G`. Then the `p`-elements of `U` are the elements of `U ∩ P`, and `U` has a normal `p`-Sylow subgroup. So (NpS) at `x` gives (NpS) at each point `u` with `I_u ⊆ I_x`. -/
theorem exists_normal_sylow_of_le [Finite G] [Fact p.Prime] (P : Sylow p G)
    (hP : (P : Subgroup G).Normal) (U : Subgroup G) :
    (((P : Subgroup G).subgroupOf U : Subgroup U) : Set U) = pElements p U ∧
      ∃ Q : Sylow p U, (Q : Subgroup U).Normal := by
  have hset : (((P : Subgroup G).subgroupOf U : Subgroup U) : Set U) = pElements p U := by
    ext u
    rw [SetLike.mem_coe, mem_subgroupOf]
    refine (Set.ext_iff.1 (coe_sylow_eq_pElements P hP) (u : G)).trans ?_
    rw [mem_pElements, mem_pElements]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, Subtype.ext (by simpa using hn)⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by simpa using congrArg Subtype.val hn⟩
  exact ⟨hset, pElements_isSubgroup_iff_normal_sylow.1 ⟨_, hset⟩⟩

end Singularity.General.G9Descent
