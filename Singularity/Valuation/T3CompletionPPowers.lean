/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CompletionEmbedding
import Singularity.Valuation.T3CompletionPBasis
import Singularity.Valuation.T3InseparableBase

/-!
# The `p`-th powers of `L` in the completion

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B7a of the proof tree. It proves Lemma 7.4.1, part 3, of Volume 9 of the handbook: if `d(L) = m + 1`, then `L ∩ L̂^p = L^p`.

## Main results

* `Singularity.T3CompletionPPowers.mem_pthPowers_of_coe_mem`: let `F` be a valued field of rank one and characteristic `p` with `[F : F^p] = p ^ (m + 1)` and `[F̂ : F̂^p] = p ^ (m + 1)`. If the image of `u ∈ F` in `F̂` is a `p`-th power in `F̂`, then `u` is a `p`-th power in `F`.
* `Singularity.T3CompletionPPowers.inf_pthPowers_completion`: the same statement as an equality of sets, `F ∩ F̂^p = F^p`.
* `Singularity.T3CompletionPPowers.exists_pow_eq_of_mem_closure`: the same statement for a subfield `L` of a complete valued field `Ω` and its closure `L̂` in `Ω`. If `g ∈ L` and `g = b ^ p` with `b ∈ L̂`, then `g = c ^ p` with `c ∈ L`.

## The proof

Let `b_1, ..., b_n` be a basis of `F` over `F^p` with `n = p ^ (m + 1)`, and let `u ∉ F^p`. Then `1` and `u` are linearly independent over `F^p`, so the basis can contain them. The image of the basis spans `F̂` over `F̂^p` (Lemma 7.2.2, part 2), and `[F̂ : F̂^p] = n`, so the image is linearly independent over `F̂^p`. This is the uniqueness of the expansion of an element in the monomials. If `u = h ^ p` with `h ∈ F̂`, then `h ^ p · 1 - 1 · u = 0` is a relation with a coefficient that is not zero. This is false. The library form of this argument is `T3CompletionDegree.exists_pDegree_completion_eq_pow_le_of_mem` (Remark 7.2.20): if `u ∉ F^p` and `u ∈ F̂^p`, then `d ≤ m`.

For a subfield `L` of a complete field `Ω`, the closure `L̂` of `L` in `Ω` is a completion of `L` (`T3CompletionEmbedding.completionEquiv`), so the statement goes over.

## The scope

* The handbook states Lemma 7.4.1 for a field of the Setting. Here only the two `p`-degrees enter.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.1, part 3.
* The handbook, Volume 9, Section 7.2: Lemma 7.2.2, part 2, and Remark 7.2.20 (Remark 6.8.15).
-/

open scoped NNReal

open Module

namespace Singularity

namespace T3CompletionPPowers

open T3CompletionDegree T3CompletionEmbedding

section Completion

variable {F : Type*} [Field F] [Valued F ℝ≥0] [(Valued.v : Valuation F ℝ≥0).IsNontrivial]
  {p : ℕ} [hp : Fact p.Prime] [CharP F p] {m : ℕ}

/-- **`L ∩ L̂^p = L^p`** (Volume 9, Lemma 7.4.1, part 3, of the handbook). Let `F` be a valued field of rank one and characteristic `p` with `[F : F^p] = p ^ (m + 1)` and `[F̂ : F̂^p] = p ^ (m + 1)`. If the image of `u ∈ F` in `F̂` lies in `F̂^p`, then `u ∈ F^p`. -/
theorem mem_pthPowers_of_coe_mem (h : IsAnalyticRegime F p m)
    (hd : IsAnalyticRegime (UniformSpace.Completion F) p m) {u : F}
    (hu : (u : UniformSpace.Completion F) ∈ pthPowers (UniformSpace.Completion F) p) :
    u ∈ pthPowers F p := by
  by_contra hnot
  obtain ⟨d, hdm, hdeg⟩ := exists_pDegree_completion_eq_pow_le_of_mem h hnot hu
  have hd' : pDegree (UniformSpace.Completion F) p = p ^ (m + 1) := hd
  have h1 : p ^ d = p ^ (m + 1) := hdeg.symm.trans hd'
  have h2 : d = m + 1 := Nat.pow_right_injective hp.out.two_le h1
  omega

/-- **`L ∩ L̂^p = L^p` as sets** (Volume 9, Lemma 7.4.1, part 3, of the handbook). If `[F : F^p] = [F̂ : F̂^p] = p ^ (m + 1)`, then the elements of `F` with an image in `F̂^p` are the elements of `F^p`. -/
theorem inf_pthPowers_completion (h : IsAnalyticRegime F p m)
    (hd : IsAnalyticRegime (UniformSpace.Completion F) p m) :
    ((↑) : F → UniformSpace.Completion F) ⁻¹' (pthPowers (UniformSpace.Completion F) p) =
      (pthPowers F p : Set F) := by
  ext u
  refine ⟨fun hu => mem_pthPowers_of_coe_mem h hd hu, fun hu => ?_⟩
  exact map_mem_pthPowers (UniformSpace.Completion.coeRingHom : F →+* _) hu

end Completion

section Closure

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [CompleteSpace Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {m : ℕ}

omit [CharP Ω p] in
/-- **`L ∩ L̂^p = L^p` for a map into a complete field** (Volume 9, Lemma 7.4.1, part 3, of the handbook). Let `f : F → Ω` keep the valuation, with `Ω` complete, and let `L̂` be the closure of the image of `F` in `Ω`. Let `[F : F^p] = [L̂ : L̂^p] = p ^ (m + 1)`. If `f u = b ^ p` with `b ∈ L̂`, then `u = c ^ p` with `c ∈ F`. -/
theorem exists_pow_eq_of_mem_closure_range {F : Type*} [Field F] [Valued F ℝ≥0]
    [(Valued.v : Valuation F ℝ≥0).IsNontrivial] [CharP F p] (f : F →+* Ω)
    (hf : ∀ x, Valued.v (f x) = Valued.v x) (hF : IsAnalyticRegime F p m)
    (hd : pDegree f.fieldRange.topologicalClosure p = p ^ (m + 1)) {u : F} {b : Ω}
    (hb : b ∈ f.fieldRange.topologicalClosure) (hbu : b ^ p = f u) : ∃ c : F, c ^ p = u := by
  have hfu : IsUniformInducing f := isUniformInducing_of_valuation_eq f hf
  set e := completionEquiv f hfu
  have hdC : IsAnalyticRegime (UniformSpace.Completion F) p m := by
    rw [isAnalyticRegime_iff, pDegree_eq_of_ringEquiv e]
    exact hd
  have he : ∀ z : F, e (z : UniformSpace.Completion F) =
      ⟨f z, Subfield.le_topologicalClosure _ ⟨z, rfl⟩⟩ := fun z => by
    apply Subtype.ext
    rw [coe_completionEquiv, completionHom_coe]
  have hu : (u : UniformSpace.Completion F) ∈ pthPowers (UniformSpace.Completion F) p := by
    rw [T3InseparableBase.mem_pthPowers_iff]
    refine ⟨e.symm ⟨b, hb⟩, e.injective ?_⟩
    rw [map_pow, RingEquiv.apply_symm_apply, he]
    exact Subtype.ext hbu
  exact T3InseparableBase.mem_pthPowers_iff.1 (mem_pthPowers_of_coe_mem hF hdC hu)

/-- **`L ∩ L̂^p = L^p` for a subfield of a complete field** (Volume 9, Lemma 7.4.1, part 3, of the handbook). Let `L` be a subfield of the complete valued field `Ω` with a value that is not `0` and not `1`, and let `L̂` be its closure in `Ω`. Let `[L : L^p] = [L̂ : L̂^p] = p ^ (m + 1)`. If `g ∈ L` and `g = b ^ p` with `b ∈ L̂`, then `g = c ^ p` with `c ∈ L`. -/
theorem exists_pow_eq_of_mem_closure {L : Subfield Ω}
    (hLv : ∃ a ∈ L, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) (hL : pDegree L p = p ^ (m + 1))
    (hd : pDegree L.topologicalClosure p = p ^ (m + 1)) {g : Ω} (hg : g ∈ L) {b : Ω}
    (hb : b ∈ L.topologicalClosure) (hbg : b ^ p = g) : ∃ c ∈ L, c ^ p = g := by
  let : Valued L ℝ≥0 := Valued.mk' ((Valued.v : Valuation Ω ℝ≥0).comap L.subtype)
  obtain ⟨a, ha, ha0, ha1⟩ := hLv
  have : (Valued.v : Valuation L ℝ≥0).IsNontrivial := ⟨⟨⟨a, ha⟩, ha0, ha1⟩⟩
  have : CharP L p := Subfield.charP L p
  have hrange : L.subtype.fieldRange = L := Subfield.fieldRange_subtype L
  obtain ⟨c, hc⟩ := exists_pow_eq_of_mem_closure_range (F := L) (m := m) L.subtype
    (fun _ => rfl) hL (by rw [hrange]; exact hd) (u := ⟨g, hg⟩) (b := b)
    (by rw [hrange]; exact hb) hbg
  exact ⟨c, c.2, congrArg Subtype.val hc⟩

end Closure

end T3CompletionPPowers

end Singularity
