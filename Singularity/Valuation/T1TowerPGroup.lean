/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.DegreePSteps
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow
import Mathlib.FieldTheory.Galois.Basic

/-!
# The tower of Artin-Schreier steps below an intermediate field of a `p`-group extension

This file is part of the Lean proof of Target T1 (milestone S10), Level 5 of the plan: the tower and the tame descent. Target T1 is a case of local uniformization in characteristic `p`: a function field of transcendence degree `m + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ m`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

In the proof (Volume 9, Proposition 4.5.14 of the handbook, step (e), and stage A6 of the proof of Target T1) the field `F^h(y)` is reached from the base `N(y)` by a chain of Galois steps of degree `p`. The field `F^h(y)` is not Galois over `N(y)`. It is an intermediate field of a Galois extension `M_1(y) / N(y)` whose group `Q_0` is a `p`-group. The chain comes from a chain of subgroups from `Gal(M_1(y) / F^h(y))` up to `Q_0`, each normal of index `p` in the next one. Each step of degree `p` is Galois, so in characteristic `p` it is an Artin-Schreier step. Then the one defect step of Proposition 4.5.12 of the handbook is applied along the chain.

This file proves the group and field part of this argument, and the induction along the chain in an abstract form.

## Main results

* `Singularity.exists_subgroup_le_card_pow`: in a finite group, a subgroup of order `p ^ s` is contained in a subgroup of order `p ^ j` for each `j ≥ s` with `p ^ j` dividing the order of the group.
* `Singularity.exists_isGalois_le_finrank_eq_prime`: let `L / K` be Galois of degree `p ^ (r + 1)` and let `F ≠ K` be an intermediate field. Then there is an intermediate field `M ≤ F` with `M / K` Galois of degree `p` and `[L : M] = p ^ r`.
* `Singularity.exists_artinSchreier_tower_le`: in characteristic `p`, let `L / K` be Galois of degree `p ^ r`. Each intermediate field `F` is the top of a tower `K = E_0 ⊆ E_1 ⊆ ... ⊆ E_n = F` of Artin-Schreier steps: `E_{i+1} = E_i(θ_i)` with `θ_i ∉ E_i`, `θ_i ^ p - θ_i ∈ E_i` and `[E_{i+1} : E_i] = p`.
* `Singularity.exists_artinSchreier_tower_le_of_isPGroup`: the same statement when the Galois group is a `p`-group.
* `Singularity.artinSchreier_tower_induction` and `Singularity.artinSchreier_tower_induction_of_isPGroup`: the induction along the tower. A property of intermediate fields that holds for `K` and passes along each Artin-Schreier step holds for each intermediate field.

## The proof

Let `G` be the Galois group of `L / K`, of order `p ^ (r + 1)`, and let `H` be the subgroup that fixes `F`. Its order is `[L : F] = p ^ s`, and `s ≤ r` because `F ≠ K`. By the theorem of Sylow (`Sylow.exists_subgroup_card_pow_succ`), applied `r - s` times, `H` is contained in a subgroup `N` of order `p ^ r`. The index of `N` is `p`, the smallest prime factor of the order of `G`, so `N` is normal. Its fixed field `M` is Galois over `K` of degree `p`, and `M ≤ F` because `H ≤ N`. The extension `M / K` is an Artin-Schreier step (`Singularity.exists_artinSchreier_generator`), and `L / M` is Galois of degree `p ^ r` with `F` as an intermediate field. The tower follows by induction on `r`.

## Inputs from other levels

The induction `Singularity.artinSchreier_tower_induction` takes the passage along one Artin-Schreier step as a hypothesis. In the proof of Target T1 this step is Volume 9, Proposition 4.5.12 of the handbook: one defect step over a henselian monomial base gives a new coordinate. It needs the dominant index theorem DI (Level 2 of the plan) and the swap with Krasner's lemma (Level 3 of the plan). The statement that the group `Q_0` is a `p`-group (stage A6, problem P6 of the audit) needs ramification theory, the separability of `F / k(x, t)`, and the Kummer base change. It is not proved here. It is the hypothesis `IsPGroup p (L ≃ₐ[K] L)` of `Singularity.exists_artinSchreier_tower_le_of_isPGroup`.

## What is not proved

* The theorems do not concern valuations. The one defect step, the ramification group and the tame part of the Galois group are not in this file.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.5, Proposition 4.5.14 and Remark 4.5.17.
* The handbook, Volume 6, Proposition 2.1.4 (the tower of a Galois extension of degree `p ^ r`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IntermediateField Module

universe u

namespace Singularity

section Subgroups

variable {G : Type*} [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime]

/-- **A chain of `p`-subgroups.** In a finite group `G`, let `H` be a subgroup of order `p ^ s`, and let `j ≥ s` with `p ^ j` dividing the order of `G`. Then `H` is contained in a subgroup of order `p ^ j`. This is the theorem of Sylow `Sylow.exists_subgroup_card_pow_succ`, applied `j - s` times. -/
theorem exists_subgroup_le_card_pow {H : Subgroup G} {s j : ℕ} (hH : Nat.card H = p ^ s)
    (hsj : s ≤ j) (hj : p ^ j ∣ Nat.card G) :
    ∃ N : Subgroup G, H ≤ N ∧ Nat.card N = p ^ j := by
  induction j, hsj using Nat.le_induction with
  | base => exact ⟨H, le_rfl, hH⟩
  | succ j _ ih =>
    obtain ⟨N, hHN, hN⟩ := ih ((pow_dvd_pow p (Nat.le_succ j)).trans hj)
    obtain ⟨N', hN', hNN'⟩ := Sylow.exists_subgroup_card_pow_succ hj hN
    exact ⟨N', hHN.trans hNN', hN'⟩

end Subgroups

section Fields

variable (p : ℕ) [hp : Fact p.Prime] {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- **The first step below an intermediate field.** Let `L / K` be a Galois extension of degree `p ^ (r + 1)`, and let `F ≠ K` be an intermediate field. Then there is an intermediate field `M ≤ F` such that `M / K` is Galois of degree `p` and `[L : M] = p ^ r`.

The group `H` that fixes `F` has order `p ^ s` with `s ≤ r`. It lies in a subgroup `N` of order `p ^ r` (`Singularity.exists_subgroup_le_card_pow`). The index of `N` is `p`, the smallest prime factor of the order of the Galois group, so `N` is normal, and `M` is the fixed field of `N`. -/
theorem exists_isGalois_le_finrank_eq_prime [FiniteDimensional K L] [IsGalois K L] {r : ℕ}
    (hd : finrank K L = p ^ (r + 1)) (F : IntermediateField K L) (hF : F ≠ ⊥) :
    ∃ M : IntermediateField K L, M ≤ F ∧ IsGalois K M ∧ finrank K M = p ∧
      finrank M L = p ^ r := by
  have hcard : Nat.card (L ≃ₐ[K] L) = p ^ (r + 1) := by
    rw [IsGalois.card_aut_eq_finrank, hd]
  have : Finite (L ≃ₐ[K] L) := Nat.finite_of_card_ne_zero (by
    rw [hcard]
    exact pow_ne_zero _ hp.out.ne_zero)
  have hmulF := Module.finrank_mul_finrank K F L
  have hdvd : finrank F L ∣ p ^ (r + 1) := by
    rw [← hd, ← hmulF]
    exact dvd_mul_left _ _
  obtain ⟨s, hs, hsF⟩ := (Nat.dvd_prime_pow hp.out).1 hdvd
  have hsr : s ≤ r := by
    by_contra h
    have hs' : s = r + 1 := by omega
    rw [hsF, hs', hd] at hmulF
    have h1 : finrank K F = 1 :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos (r + 1)) (hmulF.trans (one_mul _).symm)
    exact hF (IntermediateField.finrank_eq_one_iff.1 h1)
  have hH : Nat.card F.fixingSubgroup = p ^ s := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank, hsF]
  obtain ⟨N, hHN, hN⟩ := exists_subgroup_le_card_pow p hH hsr
    (hcard ▸ pow_dvd_pow p (Nat.le_succ r))
  have hindex : N.index = p := by
    have h := N.card_mul_index
    rw [hN, hcard, pow_succ] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos r) h
  have hminFac : (Nat.card (L ≃ₐ[K] L)).minFac = p := by
    rw [hcard]
    have hq := Nat.minFac_prime (Nat.one_lt_pow (Nat.succ_ne_zero r) hp.out.one_lt).ne'
    exact (Nat.prime_dvd_prime_iff_eq hq hp.out).1 (hq.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have : N.Normal := Subgroup.normal_of_index_eq_minFac_card (hindex.trans hminFac.symm)
  have hML : finrank (IntermediateField.fixedField N) L = p ^ r := by
    rw [IntermediateField.finrank_fixedField_eq_card, hN]
  have hmul := Module.finrank_mul_finrank K (IntermediateField.fixedField N) L
  refine ⟨IntermediateField.fixedField N, ?_, inferInstance, ?_, hML⟩
  · rw [← IsGalois.fixedField_fixingSubgroup F]
    exact IntermediateField.fixedField_le hHN
  · rw [hML, hd, pow_succ] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos r) (hmul.trans (mul_comm _ _))

variable [CharP K p]

/-- **The Artin-Schreier tower below an intermediate field** (Volume 9, Proposition 4.5.14 of the handbook, step (e)). Let `K` be a field of characteristic `p`, let `L / K` be a Galois extension of degree `p ^ r`, and let `F` be an intermediate field. Then there is a tower `K = E_0 ⊆ E_1 ⊆ ... ⊆ E_n = F` of Artin-Schreier steps: `E_{i+1} = E_i(θ_i)` with `θ_i ∉ E_i`, `θ_i ^ p - θ_i ∈ E_i` and `[E_{i+1} : E_i] = p`.

The field `F` need not be Galois over `K`. The first step is the field `M ≤ F` of `Singularity.exists_isGalois_le_finrank_eq_prime`, with the Artin-Schreier generator of `Singularity.exists_artinSchreier_generator`. The other steps come from the induction for `L / M` and the field `F` seen as an intermediate field of `L / M`. -/
theorem exists_artinSchreier_tower_le [FiniteDimensional K L] [IsGalois K L] {r : ℕ}
    (hd : finrank K L = p ^ r) (F : IntermediateField K L) :
    ∃ (n : ℕ) (E : ℕ → IntermediateField K L) (θ : ℕ → L), E 0 = ⊥ ∧ E n = F ∧
      ∀ i < n, E (i + 1) = E i ⊔ K⟮θ i⟯ ∧ θ i ∉ E i ∧ θ i ^ p - θ i ∈ E i ∧
        (E i).relfinrank (E (i + 1)) = p := by
  induction r generalizing K with
  | zero =>
    have hbot : (⊥ : IntermediateField K L) = ⊤ := by
      rw [eq_comm, ← IntermediateField.finrank_eq_one_iff, IntermediateField.finrank_top', hd,
        pow_zero]
    refine ⟨0, fun _ => ⊥, fun _ => 0, rfl, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    exact le_antisymm bot_le (hbot ▸ le_top)
  | succ r ih =>
    by_cases hF : F = ⊥
    · exact ⟨0, fun _ => ⊥, fun _ => 0, rfl, hF.symm,
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    obtain ⟨M, hMF, hMgal, hM, hML⟩ := exists_isGalois_le_finrank_eq_prime p hd F hF
    have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
    obtain ⟨θ₀, hθ₀, hθ₀top, -⟩ :=
      exists_artinSchreier_generator (K := K) (L := M) p hM
    obtain ⟨n', E', θ', hE'0, hE'n, hstep⟩ := ih (K := M) hML (extendScalars hMF)
    have hM1 : M = K⟮(θ₀ : L)⟯ := by
      rw [← lift_adjoin_simple, hθ₀top, lift_top]
    have hle : ∀ i, M ≤ (E' i).restrictScalars K := fun i x hx =>
      (E' i).algebraMap_mem ⟨x, hx⟩
    refine ⟨n' + 1, fun i => Nat.casesOn i ⊥ fun j => (E' j).restrictScalars K,
      fun i => Nat.casesOn i (θ₀ : L) θ', rfl, ?_, ?_⟩
    · change (E' n').restrictScalars K = F
      rw [hE'n, extendScalars_restrictScalars]
    intro i hi
    cases i with
    | zero =>
      change (E' 0).restrictScalars K = ⊥ ⊔ K⟮(θ₀ : L)⟯ ∧
        (θ₀ : L) ∉ (⊥ : IntermediateField K L) ∧
        (θ₀ : L) ^ p - θ₀ ∈ (⊥ : IntermediateField K L) ∧
          (⊥ : IntermediateField K L).relfinrank ((E' 0).restrictScalars K) = p
      rw [hE'0, restrictScalars_bot_eq_self, bot_sup_eq, relfinrank_bot_left, hM]
      refine ⟨hM1, fun h => ?_, ?_, rfl⟩
      · have hbot : M = ⊥ := by rw [hM1, adjoin_simple_eq_bot_iff.2 h]
        have h1 : finrank K M = 1 := by rw [hbot, IntermediateField.finrank_bot]
        exact hp.out.one_lt.ne' (hM ▸ h1)
      · obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hθ₀
        refine IntermediateField.mem_bot.2 ⟨a, ?_⟩
        have := congrArg (fun x : M => (x : L)) ha
        simpa using this
    | succ j =>
      obtain ⟨h1, h2, h3, h4⟩ := hstep j (by omega)
      change (E' (j + 1)).restrictScalars K = (E' j).restrictScalars K ⊔ K⟮θ' j⟯ ∧
        θ' j ∉ (E' j).restrictScalars K ∧ θ' j ^ p - θ' j ∈ (E' j).restrictScalars K ∧
          ((E' j).restrictScalars K).relfinrank ((E' (j + 1)).restrictScalars K) = p
      refine ⟨?_, h2, h3, h4⟩
      rw [h1, ← restrictScalars_sup, restrictScalars_adjoin_eq_sup, ← sup_assoc,
        sup_eq_left.2 (hle j)]

omit [CharP K p] in
/-- If the Galois group of a finite Galois extension `L / K` is a `p`-group, then `[L : K]` is a power of `p`. -/
theorem exists_finrank_eq_pow_of_isPGroup [FiniteDimensional K L] [IsGalois K L]
    (hG : IsPGroup p (L ≃ₐ[K] L)) : ∃ r : ℕ, finrank K L = p ^ r := by
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.1 hG
  exact ⟨r, by rw [← IsGalois.card_aut_eq_finrank, hr]⟩

/-- **The Artin-Schreier tower for a `p`-group** (Volume 9, Proposition 4.5.14 of the handbook, step (e), and stage A6 of the proof of Target T1). Let `K` be a field of characteristic `p`, let `L / K` be a finite Galois extension whose Galois group is a `p`-group, and let `F` be an intermediate field. Then `F` is reached from `K` by a tower of Artin-Schreier steps of degree `p`. That the group is a `p`-group is a hypothesis: in the proof of Target T1 it comes from ramification theory after the tame base change (stage A6, problem P6 of the audit). -/
theorem exists_artinSchreier_tower_le_of_isPGroup [FiniteDimensional K L] [IsGalois K L]
    (hG : IsPGroup p (L ≃ₐ[K] L)) (F : IntermediateField K L) :
    ∃ (n : ℕ) (E : ℕ → IntermediateField K L) (θ : ℕ → L), E 0 = ⊥ ∧ E n = F ∧
      ∀ i < n, E (i + 1) = E i ⊔ K⟮θ i⟯ ∧ θ i ∉ E i ∧ θ i ^ p - θ i ∈ E i ∧
        (E i).relfinrank (E (i + 1)) = p := by
  obtain ⟨r, hr⟩ := exists_finrank_eq_pow_of_isPGroup p hG
  exact exists_artinSchreier_tower_le p hr F

/-- **The induction along the tower.** Let `K` be a field of characteristic `p`, let `L / K` be a Galois extension of degree `p ^ r`, and let `P` be a property of intermediate fields. Assume that `P K` holds, and that `P E` implies `P (E(θ))` for each intermediate field `E` and each `θ ∉ E` with `θ ^ p - θ ∈ E` and `[E(θ) : E] = p`. Then `P F` holds for each intermediate field `F`.

In the proof of Target T1 the property is: the field is the henselization of `K'(W)` for a coordinate `W` over the base `K'`. The passage along one step is Volume 9, Proposition 4.5.12 of the handbook. It is a hypothesis here, and Levels 2 and 3 of the plan prove it. -/
theorem artinSchreier_tower_induction [FiniteDimensional K L] [IsGalois K L] {r : ℕ}
    (hd : finrank K L = p ^ r) (P : IntermediateField K L → Prop) (hbot : P ⊥)
    (hstep : ∀ (E : IntermediateField K L) (θ : L), θ ∉ E → θ ^ p - θ ∈ E →
      E.relfinrank (E ⊔ K⟮θ⟯) = p → P E → P (E ⊔ K⟮θ⟯))
    (F : IntermediateField K L) : P F := by
  obtain ⟨n, E, θ, hE0, hEn, hE⟩ := exists_artinSchreier_tower_le p hd F
  suffices h : ∀ i ≤ n, P (E i) from hEn ▸ h n le_rfl
  intro i hi
  induction i with
  | zero => exact hE0 ▸ hbot
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hE i (by omega)
    rw [h1] at h4 ⊢
    exact hstep (E i) (θ i) h2 h3 h4 (ih (by omega))

/-- **The induction along the tower for a `p`-group.** The statement of `Singularity.artinSchreier_tower_induction` when the Galois group of `L / K` is a `p`-group. -/
theorem artinSchreier_tower_induction_of_isPGroup [FiniteDimensional K L] [IsGalois K L]
    (hG : IsPGroup p (L ≃ₐ[K] L)) (P : IntermediateField K L → Prop) (hbot : P ⊥)
    (hstep : ∀ (E : IntermediateField K L) (θ : L), θ ∉ E → θ ^ p - θ ∈ E →
      E.relfinrank (E ⊔ K⟮θ⟯) = p → P E → P (E ⊔ K⟮θ⟯))
    (F : IntermediateField K L) : P F := by
  obtain ⟨r, hr⟩ := exists_finrank_eq_pow_of_isPGroup p hG
  exact artinSchreier_tower_induction p hr P hbot hstep F

end Fields

end Singularity
