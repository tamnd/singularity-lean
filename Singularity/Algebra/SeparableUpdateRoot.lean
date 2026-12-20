/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.SeparableClosure
import Singularity.Algebra.DerivationAlong
import Singularity.Algebra.SeparableOfDerivation

/-!
# Replacing one separating generator by a `p`-th root

This file is part of item R-W of the plan for Statement F (issue #1434). Let `M` be a field over
an intermediate field `B` and let `y_1, ..., y_m` be elements with `M` separable over `B(y)`.
Take derivations `δ_1, ..., δ_m` along a ring map `M → P` that kill `B` and have an invertible
matrix `(δ_l (y_b))`, and write the gradient of `f` as `∑_b c_b` times the gradient of `y_b`. If
`c_a ≠ 0` and `M` is algebraic over `B(y')`, where `y'` is `y` with `y_a` replaced by `f`, then `M`
is separable over `B(y')`.

The reason: a derivation `D` of a finite piece `L = B(y')(x, y_a)` over `B(y')`, pushed to `P`,
satisfies the chain rule `D f = ∑_b c_b D y_b`. It kills `f` and every `y_b` with `b ≠ a`, so it
kills `y_a`, hence all of `L`. With no nonzero derivation, `L` is separable over `B(y')`.

Next let `ι : M → M'` be a `k`-embedding and `z` an element of `M'` with `z ^ p = ι f`, such that
`M'` is generated over `k` by `ι M` and `z`. Then `M'` is separable over `ι(B)(y'')`, where `y''`
is `ι ∘ y` with the entry at `a` replaced by `z`: the separable closure of `ι(B)(y'')` in `M'`
contains `ι M` (images of separable elements stay separable) and `z` (which lies in the base).

## Main results

* `Singularity.isSeparable_apply_of_comp_eq`: a ring map carrying `K₁` into `K₂` keeps
  separability.
* `Singularity.isSeparable_adjoin_update`: `M` is separable over `B(y')`.
* `Singularity.isSeparable_adjoin_update_of_pow_eq`: `M'` is separable over `ι(B)(y'')`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open Polynomial IntermediateField

namespace Singularity

/-- Let `ι : M → M'` be a ring map and `ψ : K₁ → K₂` a ring map of base fields compatible with
`ι`. If `x` is separable over `K₁`, then `ι x` is separable over `K₂`: the minimal polynomial of
`ι x` divides the image of that of `x`. -/
theorem isSeparable_apply_of_comp_eq {K₁ K₂ M M' : Type*} [Field K₁] [Field K₂] [Field M]
    [Field M'] [Algebra K₁ M] [Algebra K₂ M'] (ι : M →+* M') (ψ : K₁ →+* K₂)
    (hψ : ∀ c, algebraMap K₂ M' (ψ c) = ι (algebraMap K₁ M c)) {x : M}
    (hx : IsSeparable K₁ x) : IsSeparable K₂ (ι x) := by
  have hcomp : (algebraMap K₂ M').comp ψ = ι.comp (algebraMap K₁ M) := RingHom.ext hψ
  refine Polynomial.Separable.of_dvd (Polynomial.Separable.map (f := ψ) hx)
    (minpoly.dvd K₂ (ι x) ?_)
  rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

variable {k M P : Type*} [Field k] [Field M] [Field P] [Algebra k M]

/-- Let the `δ l` be derivations along `φ` on `M` killing `B`, with `derivMatrix y δ` invertible,
and `M` separable over `B(y)`. If the coordinate at `a` of the gradient of `f` is nonzero and `M`
is algebraic over `B(y')`, with `y'` equal to `y` except `y' a = f`, then `M` is separable over
`B(y')`. -/
theorem isSeparable_adjoin_update {φ : M →+* P} {B : IntermediateField k M} {m : ℕ}
    {y : Fin m → M} (hsep : Algebra.IsSeparable (adjoin B (Set.range y)) M)
    {δ : Fin m → M → P} (hδ : ∀ l, IsDerivationAlong φ ⊤ (δ l))
    (hδB : ∀ l, ∀ b ∈ B, δ l b = 0) (hA : (derivMatrix y δ).det ≠ 0) {f : M} {a : Fin m}
    (hfa : gradientCoords y δ f a ≠ 0)
    (halg : Algebra.IsAlgebraic (adjoin B (Set.range (Function.update y a f))) M) :
    Algebra.IsSeparable (adjoin B (Set.range (Function.update y a f))) M := by
  set F := adjoin B (Set.range (Function.update y a f)) with hFdef
  have hBF : ∀ b ∈ B, b ∈ F := fun b hb => F.algebraMap_mem ⟨b, hb⟩
  have hyF : ∀ s, s ≠ a → y s ∈ F := fun s hs =>
    subset_adjoin B _ ⟨s, Function.update_of_ne hs f y⟩
  have hfF : f ∈ F := subset_adjoin B _ ⟨a, Function.update_self a f y⟩
  refine ⟨fun x => ?_⟩
  set L := adjoin F ({x, y a} : Set M) with hLdef
  have hFL : ∀ t ∈ F, t ∈ L := fun t ht => L.algebraMap_mem ⟨t, ht⟩
  have hxL : x ∈ L := subset_adjoin F _ (Set.mem_insert x _)
  have hyL : ∀ s, y s ∈ L := fun s => by
    by_cases hs : s = a
    · exact hs ▸ subset_adjoin F _ (Set.mem_insert_of_mem x (Set.mem_singleton (y a)))
    · exact hFL _ (hyF s hs)
  have : FiniteDimensional F L :=
    finiteDimensional_adjoin fun t _ => (halg.isAlgebraic t).isIntegral
  have hL : Algebra.IsSeparable F L := isSeparable_of_forall_derivation_eq_zero fun D => by
    classical
    let d : M → P := fun t => if ht : t ∈ L then φ ((D ⟨t, ht⟩ : L) : M) else 0
    have hd : ∀ t (ht : t ∈ L), d t = φ ((D ⟨t, ht⟩ : L) : M) := fun t ht => dite_eq_left ht
    have he : IsDerivationAlong φ L.toSubfield d := by
      constructor
      · intro u hu v hv
        rw [hd u hu, hd v hv, hd _ (L.add_mem hu hv), ← map_add φ]
        exact congrArg (fun w : L => φ (w : M)) (D.map_add ⟨u, hu⟩ ⟨v, hv⟩)
      · intro u hu v hv
        have h1 := congrArg Subtype.val (D.leibniz ⟨u, hu⟩ ⟨v, hv⟩)
        change ((D ⟨u * v, L.mul_mem hu hv⟩ : L) : M) =
          u * ((D ⟨v, hv⟩ : L) : M) + v * ((D ⟨u, hu⟩ : L) : M) at h1
        rw [hd u hu, hd v hv, hd _ (L.mul_mem hu hv), h1, map_add, map_mul, map_mul]
    have hdF : ∀ t ∈ F, d t = 0 := fun t ht => by
      have h0 := D.map_algebraMap (⟨t, ht⟩ : F)
      rw [hd t (hFL t ht)]
      change φ ((D (algebraMap F L ⟨t, ht⟩) : L) : M) = 0
      rw [h0, ZeroMemClass.coe_zero, map_zero]
    have hBL : ∀ b ∈ B, b ∈ L.toSubfield := fun b hb => hFL b (hBF b hb)
    have heB : ∀ b ∈ B, d b = 0 := fun b hb => hdF b (hBF b hb)
    have hchain := IsDerivationAlong.eq_sum_gradientCoords_mul hsep hδ hδB hA hBL hyL he heB
      (hFL f hfF)
    rw [hdF f hfF, Finset.sum_eq_single a (fun b _ hb => by rw [hdF _ (hyF b hb), mul_zero])
      (fun h => absurd (Finset.mem_univ a) h)] at hchain
    have hy0 : ∀ s, d (y s) = 0 := fun s => by
      by_cases hs : s = a
      · exact hs ▸ (mul_eq_zero.1 hchain.symm).resolve_left hfa
      · exact hdF _ (hyF s hs)
    refine Derivation.ext fun t => ?_
    have h0 := he.eq_zero_of_isSeparable_adjoin hsep hBL hyL heB hy0 t.2
    rw [hd t t.2, map_eq_zero] at h0
    exact Subtype.ext h0
  have := hL
  have h := (Algebra.IsSeparable.isSeparable F (⟨x, hxL⟩ : L)).map L.val Subtype.val_injective
  exact h

/-- Keep the hypotheses of `isSeparable_adjoin_update` with the `δ l` derivations along
`φ ∘ ι`, and let `z` in `M'` satisfy `z ^ p = ι f` with `M'` generated over `k` by `ι M` and `z`.
Then `M'` is separable over `ι(B)(y'')`, where `y''` is `ι ∘ y` with the entry at `a` replaced by
`z`. -/
theorem isSeparable_adjoin_update_of_pow_eq {M' : Type*} [Field M'] [Algebra k M']
    (ι : M →ₐ[k] M') (φ : M' →+* P) {B : IntermediateField k M} {m : ℕ} {y : Fin m → M}
    (hsep : Algebra.IsSeparable (adjoin B (Set.range y)) M) {δ : Fin m → M → P}
    (hδ : ∀ l, IsDerivationAlong (φ.comp (ι : M →+* M')) ⊤ (δ l))
    (hδB : ∀ l, ∀ b ∈ B, δ l b = 0) (hA : (derivMatrix y δ).det ≠ 0) {f : M} {a : Fin m}
    (hfa : gradientCoords y δ f a ≠ 0)
    (halg : Algebra.IsAlgebraic (adjoin B (Set.range (Function.update y a f))) M) {p : ℕ}
    {z : M'} (hz : z ^ p = ι f) (htop : ι.fieldRange ⊔ adjoin k {z} = ⊤) :
    Algebra.IsSeparable (adjoin (B.map ι) (Set.range (Function.update (ι ∘ y) a z))) M' := by
  set F := adjoin B (Set.range (Function.update y a f)) with hFdef
  set F' := adjoin (B.map ι) (Set.range (Function.update (ι ∘ y) a z)) with hF'def
  have hMsep : Algebra.IsSeparable F M := isSeparable_adjoin_update hsep hδ hδB hA hfa halg
  have hzF' : z ∈ F' := subset_adjoin _ _ ⟨a, Function.update_self a z (⇑ι ∘ y)⟩
  have hBF' : ∀ b : B, ι b ∈ F' := fun b => F'.algebraMap_mem ⟨ι b, b, b.2, rfl⟩
  have hFF' : ∀ c ∈ F, ι c ∈ F' := by
    intro c hc
    let T : IntermediateField B M :=
      (F'.toSubfield.comap (ι : M →+* M')).toIntermediateField fun b => hBF' b
    refine (adjoin_le_iff (T := T)).2 ?_ hc
    rintro _ ⟨s, rfl⟩
    show ι (Function.update y a f s) ∈ F'
    by_cases hs : s = a
    · subst hs
      rw [Function.update_self, ← hz]
      exact pow_mem hzF' p
    · rw [Function.update_of_ne hs]
      exact subset_adjoin _ _ ⟨s, Function.update_of_ne hs z (⇑ι ∘ y)⟩
  let ψ : F →+* F' :=
    ((ι : M →+* M').comp (algebraMap F M)).codRestrict F' fun c => hFF' c c.2
  have hι : ∀ x, ι x ∈ separableClosure F' M' := fun x =>
    mem_separableClosure_iff.2 (isSeparable_apply_of_comp_eq (ι : M →+* M') ψ (fun _ => rfl)
      (Algebra.IsSeparable.isSeparable F x))
  let T : IntermediateField k M' := (separableClosure F' M').toSubfield.toIntermediateField
    fun c => by rw [← ι.commutes]; exact hι _
  have hT : ⊤ ≤ T := by
    rw [← htop]
    refine sup_le (fun g hg => ?_) (adjoin_simple_le_iff.2 ?_)
    · obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hg
      exact hι x
    · exact (separableClosure F' M').algebraMap_mem ⟨z, hzF'⟩
  exact ⟨fun g => mem_separableClosure_iff.1 (hT mem_top)⟩

end Singularity
