/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Differentials
import Singularity.Monomialization.PBasis.MacLane

/-!
# Differentials of a separable extension

This file proves Theorem 3.3.4(c) of Volume 10 of the handbook for fields with finite `p`-bases. Let `K / k` be an extension of fields of characteristic `p`, where `k` has a finite `p`-basis and `K` is F-finite. Then the natural map `K ⊗_k Ω_k → Ω_K` of absolute differentials is injective if and only if `K / k` is separable (Definition 3.2.2), and `Ω_{K/k} = Ω_K / ∑_{c ∈ k} K dc`.

## Main results

* `Singularity.injective_mapBaseChange_of_isTranscendentalSeparable`: Theorem 3.3.4(c), the map `K ⊗_k Ω_k → Ω_K` is injective.
* `Singularity.isTranscendentalSeparable_of_injective_mapBaseChange` and `Singularity.injective_mapBaseChange_iff_isTranscendentalSeparable`: the converse, so the map is injective if and only if `K / k` is separable. The converse needs only a finite `p`-basis of `k`.
* `Singularity.range_mapBaseChange_eq_span` and `Singularity.kaehlerDifferentialQuotientEquiv`: `Ω_{K/k} = Ω_K / ∑_{c ∈ k} K dc`, for any field extension.

## The proof

Let `B` be a finite `p`-basis of `k`. By part (a) the `db`, `b ∈ B`, are a basis of `Ω_k`, so the `1 ⊗ db` are a basis of `K ⊗_k Ω_k`. By Mac Lane's criterion (Theorem 3.2.7) the image of `B` in `K` is `p`-independent and extends to a `p`-basis `B'` of `K` (`Singularity.exists_isPBasis_superset_image`), and by part (a) for `K` the `db`, `b ∈ B'`, are a basis of `Ω_K`. The map sends `1 ⊗ db` to `db`, so it sends a basis to a linearly independent family and is injective. Conversely, if the map is injective, the `db`, `b ∈ B`, are linearly independent in `Ω_K`, so by part (b) the image of `B` is `p`-independent and Mac Lane's criterion gives separability. The last assertion is the exact sequence `K ⊗_k Ω_k → Ω_K → Ω_{K/k} → 0` (`KaehlerDifferential.exact_mapBaseChange_map`).

## Related files

The equivalence for any extension of fields of characteristic `p`, with a `p`-basis of `k` of any cardinality and no F-finite hypothesis on `K`, is `Singularity.isTranscendentalSeparable_iff_injective_mapBaseChange` in `Singularity.Monomialization.PBasis.DifferentialsInfinite`.
-/

open Module Singularity.Algebra
open scoped TensorProduct

namespace Singularity

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  [CharP K p] [DecidableEq k] [DecidableEq K]

/-- **The differentials of a separable extension** (Theorem 3.3.4(c) of Volume 10 of the handbook). Let `K / k` be a separable extension of fields of characteristic `p` (Definition 3.2.2), where `k` has a finite `p`-basis `B` and `K` is F-finite. Then the natural map `K ⊗_k Ω_k → Ω_K` of absolute differentials is injective. -/
theorem injective_mapBaseChange_of_isTranscendentalSeparable
    [Algebra.IsTranscendentalSeparable k K] (hK : IsFFiniteField K p) {B : Finset k}
    (hB : IsPBasis (⊥ : Subfield k) p B) :
    Function.Injective (KaehlerDifferential.mapBaseChange ℤ k K) := by
  obtain ⟨B', hBB', hB'⟩ := exists_isPBasis_superset_image hK hB
  set f := KaehlerDifferential.mapBaseChange ℤ k K
  set b := (IsPBasis.kaehlerBasis hB).baseChange K
  have hfb : f ∘ b = fun s : B => IsPBasis.kaehlerBasis hB'
      ⟨algebraMap k K s, hBB' (Finset.mem_image_of_mem _ s.2)⟩ := by
    funext s
    simp only [Function.comp_apply, b, Basis.baseChange_apply, f,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, IsPBasis.kaehlerBasis_apply,
      KaehlerDifferential.map_D]
  have hli : LinearIndependent K (f ∘ b) := by
    rw [hfb]
    exact (IsPBasis.kaehlerBasis hB').linearIndependent.comp _ fun s t hst =>
      Subtype.ext ((algebraMap k K).injective (congrArg Subtype.val hst))
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have h0 : Finsupp.linearCombination K (f ∘ b) (b.repr x) = 0 := by
    rw [← Finsupp.apply_linearCombination, b.linearCombination_repr]
    exact LinearMap.mem_ker.mp hx
  exact b.repr.map_eq_zero_iff.mp (linearIndependent_iff.mp hli _ h0)

/-- **Injectivity gives separability** (Theorem 3.3.4(c) of Volume 10 of the handbook, the converse). Let `k` be a field of characteristic `p` with a finite `p`-basis `B`. If the natural map `K ⊗_k Ω_k → Ω_K` is injective, then `K / k` is separable (Definition 3.2.2). The map sends the basis `1 ⊗ db` to the `db`, so these are linearly independent in `Ω_K`; by part (b) the image of `B` is `p`-independent in `K`, and Mac Lane's criterion (Theorem 3.2.7) gives separability. -/
theorem isTranscendentalSeparable_of_injective_mapBaseChange {B : Finset k}
    (hB : IsPBasis (⊥ : Subfield k) p B)
    (h : Function.Injective (KaehlerDifferential.mapBaseChange ℤ k K)) :
    Algebra.IsTranscendentalSeparable k K := by
  have hinj := (algebraMap k K).injective
  let e : B ≃ B.image (algebraMap k K) := Equiv.ofBijective
    (fun b => ⟨algebraMap k K b, Finset.mem_image_of_mem _ b.2⟩)
    ⟨fun b c h => Subtype.ext (hinj (congrArg Subtype.val h)), fun c => by
      obtain ⟨b, hb, hbc⟩ := Finset.mem_image.mp c.2
      exact ⟨⟨b, hb⟩, Subtype.ext hbc⟩⟩
  set b := (IsPBasis.kaehlerBasis hB).baseChange K
  have hfb : (fun s : B.image (algebraMap k K) => KaehlerDifferential.D ℤ K (s : K)) ∘ e =
      KaehlerDifferential.mapBaseChange ℤ k K ∘ b := by
    funext s
    change KaehlerDifferential.D ℤ K (algebraMap k K s) =
      KaehlerDifferential.mapBaseChange ℤ k K (b s)
    simp only [b, Basis.baseChange_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul,
      IsPBasis.kaehlerBasis_apply, KaehlerDifferential.map_D]
  have hli : LinearIndependent K
      fun s : B.image (algebraMap k K) => KaehlerDifferential.D ℤ K (s : K) := by
    rw [← linearIndependent_equiv e, hfb]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr h)
  exact preservesPIndep_iff_isTranscendentalSeparable.mp
    (preservesPIndep_of_isPBasis hB (isPIndependent_of_linearIndependent_kaehlerD hli))

/-- **Theorem 3.3.4(c)** of Volume 10 of the handbook, the equivalence, for fields with finite `p`-bases. Let `k` have a finite `p`-basis `B` and let `K` be F-finite. Then the natural map `K ⊗_k Ω_k → Ω_K` is injective if and only if `K / k` is separable (Definition 3.2.2). -/
theorem injective_mapBaseChange_iff_isTranscendentalSeparable (hK : IsFFiniteField K p)
    {B : Finset k} (hB : IsPBasis (⊥ : Subfield k) p B) :
    Function.Injective (KaehlerDifferential.mapBaseChange ℤ k K) ↔
      Algebra.IsTranscendentalSeparable k K :=
  ⟨isTranscendentalSeparable_of_injective_mapBaseChange hB, fun _ =>
    injective_mapBaseChange_of_isTranscendentalSeparable hK hB⟩

omit [DecidableEq k] [DecidableEq K] in
/-- The image of `K ⊗_k Ω_k` in `Ω_K` is the `K`-span `∑_{c ∈ k} K dc` (Theorem 3.3.4(c) of Volume 10 of the handbook, proof of the last assertion). -/
theorem range_mapBaseChange_eq_span :
    LinearMap.range (KaehlerDifferential.mapBaseChange ℤ k K) =
      Submodule.span K (Set.range fun c : k => KaehlerDifferential.D ℤ K (algebraMap k K c)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x with
    | tmul r s =>
      rw [KaehlerDifferential.mapBaseChange_tmul]
      refine Submodule.smul_mem _ r ?_
      have hs : s ∈ Submodule.span k (Set.range (KaehlerDifferential.D ℤ k)) := by
        rw [KaehlerDifferential.span_range_derivation]
        trivial
      induction hs using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨c, rfl⟩ := hy
        rw [KaehlerDifferential.map_D]
        exact Submodule.subset_span ⟨c, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul a y _ hy => rw [map_smul]; exact Submodule.smul_of_tower_mem _ a hy
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact ⟨1 ⊗ₜ KaehlerDifferential.D ℤ k c, by
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]⟩

omit [DecidableEq k] [DecidableEq K] in
/-- **The relative differentials** (Theorem 3.3.4(c) of Volume 10 of the handbook, last assertion). For a field extension `K / k`, `Ω_{K/k} = Ω_K / ∑_{c ∈ k} K dc`: the map `Ω_K → Ω_{K/k}` is onto, and its kernel is the image of `K ⊗_k Ω_k`, which is the span of the `dc` (`range_mapBaseChange_eq_span`). -/
noncomputable def kaehlerDifferentialQuotientEquiv :
    (Ω[K⁄ℤ] ⧸ Submodule.span K
      (Set.range fun c : k => KaehlerDifferential.D ℤ K (algebraMap k K c))) ≃ₗ[K]
      Ω[K⁄k] :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [← range_mapBaseChange_eq_span, KaehlerDifferential.range_mapBaseChange])).trans
    (LinearMap.quotKerEquivOfSurjective _ (KaehlerDifferential.map_surjective ℤ k K))

end Singularity
