/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.MacLane

/-!
# Separably placed subfields

Chapter 23 of Volume 10 of the handbook works with subfields `E` of a field `K` of characteristic `p` such that `K / E` is separable in the sense of Definition 3.2.2: `E` and `K^p` are linearly disjoint over `E^p`. The book then says that `E` is separably placed in `K`. The extension need not be algebraic or finitely generated.

## Main definitions

* `IsSeparablyPlaced p E`: the subfield `E` of `K` is separably placed in `K`, that is, `K / E` is separable in the sense of Definition 3.2.2 (`PreservesPIndep p E K`).

## Main results

* `isSeparablyPlaced_iff_isTranscendentalSeparable`: `E` is separably placed in `K` if and only if `K / E` is separable in the sense of Mathlib, by the criterion of Mac Lane.
* `isSeparablyPlaced_top`: `K` is separably placed in itself.
* `isSeparablyPlaced_iff`: the definition with all coefficients in `K`. A finite subset `B` of `E` that is linearly independent over `E^p` stays linearly independent over `K^p`, where a relation over `E^p` is a relation over `K^p` whose coefficients are `p`-th powers of elements of `E`.
* `IsSeparablyPlaced.comap`: Lemma 23.1.2(a). If `k ⊆ E ⊆ K` and `K / k` is separable, then `E / k` is separable.
-/

open Singularity.Algebra.MacLaneCriterion

namespace Singularity

variable {K : Type*} [Field K] (p : ℕ)

/-- The subfield `E` is **separably placed** in `K`: `K / E` is separable in the sense of Definition 3.2.2, every finite subset of `E` that is linearly independent over `E^p` stays linearly independent over `K^p`. -/
def IsSeparablyPlaced (E : Subfield K) : Prop :=
  PreservesPIndep p E K

variable {p}

/-- A subfield is separably placed if and only if `K / E` is separable in the sense of Mathlib: each finitely generated subextension has a separating transcendence basis. This is the criterion of Mac Lane. -/
theorem isSeparablyPlaced_iff_isTranscendentalSeparable [Fact p.Prime] [CharP K p]
    (E : Subfield K) : IsSeparablyPlaced p E ↔ Algebra.IsTranscendentalSeparable E K :=
  preservesPIndep_iff_isTranscendentalSeparable

/-- The field `K` is separably placed in itself. -/
theorem isSeparablyPlaced_top : IsSeparablyPlaced p (⊤ : Subfield K) :=
  fun B hB y hy b hb => congrArg Subtype.val (hB (fun c => ⟨y c, trivial⟩)
    (Subtype.ext (by simpa [Subfield.algebraMap_ofSubfield] using hy)) b hb)

/-- The definition with all coefficients in `K`: every finite subset `B` of `E` that is linearly independent over `E^p` stays linearly independent over `K^p`. -/
theorem isSeparablyPlaced_iff {E : Subfield K} : IsSeparablyPlaced p E ↔
    ∀ B : Finset K, (B : Set K) ⊆ E →
      (∀ a : K → K, (∀ b ∈ B, a b ∈ E) → ∑ b ∈ B, a b ^ p * b = 0 → ∀ b ∈ B, a b = 0) →
        ∀ y : K → K, ∑ b ∈ B, y b ^ p * b = 0 → ∀ b ∈ B, y b = 0 := by
  classical
  let ext (a : E → K) (x : K) : K := if h : x ∈ E then a ⟨x, h⟩ else 0
  have hext (a : E → K) (c : E) : ext a c = a c := by simp [ext]
  constructor
  · intro h B hBE hB y hy b hb
    have hsum (F : K → K) : ∑ c ∈ B.subtype (· ∈ E), F c = ∑ x ∈ B, F x :=
      Finset.sum_subtype_of_mem F fun _ hx => hBE hx
    refine h (B.subtype (· ∈ E)) (fun a ha c hc => Subtype.ext ?_) (fun c => y c) ?_ ⟨b, hBE hb⟩
      (Finset.mem_subtype.2 hb)
    · have h0 := hB (ext fun c => a c)
        (fun x hx => (congrArg (· ∈ E) (hext (fun c => (a c : K)) ⟨x, hBE hx⟩)).mpr (a _).2)
        (by simpa [← hsum, hext] using congrArg Subtype.val ha) c (Finset.mem_subtype.1 hc)
      simpa [hext] using h0
    · simpa [Subfield.algebraMap_ofSubfield] using (hsum fun x => y x ^ p * x).trans hy
  · intro h B hB y hy b hb
    have hsum (F : K → K) : ∑ x ∈ B.map (Function.Embedding.subtype _), F x = ∑ c ∈ B, F c :=
      Finset.sum_map _ _ _
    refine (hext y b).symm.trans (h (B.map (Function.Embedding.subtype (· ∈ E)))
      (fun x hx => by obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx); exact c.2)
      (fun a ha hs x hx => ?_) (ext y) ?_ b (Finset.mem_map_of_mem _ hb))
    swap
    · rw [hsum]
      simpa [hext, Subfield.algebraMap_ofSubfield] using hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hx
    let a₀ (c : E) : E := if h : a c ∈ E then ⟨a c, h⟩ else 0
    have ha₀ : ∀ c ∈ B, (a₀ c : K) = a c := fun c hc => by
      simp [a₀, ha c (Finset.mem_map_of_mem _ hc)]
    have h0 := hB a₀ (Subtype.ext ?_) c hc
    · simpa [ha₀ c hc] using congrArg Subtype.val h0
    · rw [hsum] at hs
      push_cast
      exact (Finset.sum_congr rfl fun c hc => by rw [ha₀ c hc]).trans hs

/-- **Separably placed subfields** (Lemma 23.1.2(a)). Let `k ⊆ E ⊆ K` be fields. If `K / k` is separable, then `E / k` is separable: `k`, as a subfield of `E`, is separably placed in `E`. A family in `k` that is linearly independent over `k^p` stays independent over `K^p`, hence over the subfield `E^p`. -/
theorem IsSeparablyPlaced.comap {k E : Subfield K} (hk : IsSeparablyPlaced p k) (hkE : k ≤ E) :
    IsSeparablyPlaced p (k.comap E.subtype) := by
  classical
  rw [isSeparablyPlaced_iff] at hk ⊢
  intro B hBk hB y hy b hb
  let ext (a : E → E) (x : K) : K := if h : x ∈ E then a ⟨x, h⟩ else 0
  have hext (a : E → E) (c : E) : ext a c = a c := by simp [ext]
  refine Subtype.ext ((hext y b).symm.trans (hk (B.map (Function.Embedding.subtype _))
    (fun x hx => ?_) (fun a ha hsum x hx => ?_) (ext y) ?_ b (Finset.mem_map_of_mem _ hb)))
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hx
    exact Subfield.mem_comap.1 (hBk hc)
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hx
    have hval (c : E) (hc : c ∈ B) : a c ∈ E := hkE (ha _ (Finset.mem_map_of_mem _ hc))
    let a' (c : E) : E := if h : a c ∈ E then ⟨a c, h⟩ else 0
    have ha' (c : E) (hc : c ∈ B) : (a' c : K) = a c := by simp [a', hval c hc]
    change a c = 0
    rw [← ha' c hc, hB a' (fun c hc => Subfield.mem_comap.2 (by
      simpa [ha' c hc] using ha _ (Finset.mem_map_of_mem _ hc))) (Subtype.val_injective ?_) c hc]
    · rfl
    · change E.subtype _ = E.subtype 0
      rw [map_sum, map_zero, ← hsum, Finset.sum_map]
      exact Finset.sum_congr rfl fun c hc => by simp [ha' c hc]
  · rw [Finset.sum_map, ← map_zero E.subtype, ← hy, map_sum]
    exact Finset.sum_congr rfl fun c _ => by simp [hext]

end Singularity
