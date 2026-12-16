/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Singularity.Scheme.IdealComap
import Singularity.Scheme.IdealSheafGlue

/-!
# Proposition 6.1.7: the ideal `K_d`

Let `p : X₁ ⟶ X` be a morphism of schemes, `J` an ideal sheaf on `X` and `J'` an ideal sheaf on `X₁`. Proposition 6.1.7 of Volume 10 uses the ideal `K_d` of the local sections `f` of `𝒪_X` with `f 𝒪_{X₁} ⊆ J^d J'`, the kernel of `𝒪_X → p_*(𝒪_{X₁} / J^d J')`. In Mathlib this is the push forward `(J^d 𝒪_{X₁} · J').map p` of the ideal sheaf `J^d 𝒪_{X₁} · J'`, the kernel of the closed subscheme of `J^d 𝒪_{X₁} · J'` followed by `p` (`Singularity.compositeIdeal`). It is quasi-coherent by construction.

This file proves the first properties of `K_d` that the proof of Proposition 6.1.7 uses. By the Galois connection between pull back and push forward, `K_d 𝒪_{X₁} ⊆ J^d J'`, which is the easy half of part 1 of the proposition, and an ideal sheaf `K` lies in `K_d` exactly when `K 𝒪_{X₁} ⊆ J^d J'`. The ideals `K_d` are multiplicative in `J`: `J^m K_d ⊆ K_{m + d}`, which is Step 1 of the proof. Finally a section `s` on an affine open set `U` of `X` lies in `K_d` if and only if its pull back to each member of an affine open cover of `p⁻¹ U` lies in `J^d J'`.

## Main results

* `Singularity.idealSheaf_comap_mul`, `Singularity.idealSheaf_comap_pow`: the pull back of a product or a power of ideal sheaves.
* `Singularity.compositeIdeal`: the ideal `K_d` of Proposition 6.1.7.
* `Singularity.comap_compositeIdeal_le`, `Singularity.pullbackIdealAt_compositeIdeal_le`: `K_d 𝒪_{X₁} ⊆ J^d J'`.
* `Singularity.le_compositeIdeal_iff`: `K ⊆ K_d` if and only if `K 𝒪_{X₁} ⊆ J^d J'`.
* `Singularity.pow_mul_compositeIdeal_le`, `Singularity.mul_mem_compositeIdeal`: `J^m K_d ⊆ K_{m + d}`.
* `Singularity.comap_ι_compositeIdeal`: for `p` quasi-compact, `K_d` commutes with restriction to an open set of `X`.
* `Singularity.mem_ideal_map_iff`: the sections of the push forward of an ideal sheaf on an affine open set, through an affine open cover of its preimage.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

universe u

namespace Singularity

variable {X Y : Scheme.{u}}

/-- The pull back of a product of ideal sheaves is the product of the pull backs. -/
theorem idealSheaf_comap_mul (I K : X.IdealSheafData) (f : Y ⟶ X) :
    (I * K).comap f = I.comap f * K.comap f := by
  have h : ∀ y, stalkIdeal ((I * K).comap f) y = stalkIdeal (I.comap f * K.comap f) y := by
    intro y
    rw [stalkIdeal_comap, stalkIdeal_mul, stalkIdeal_comap, stalkIdeal_comap, pullbackIdealAt,
      pullbackIdealAt, pullbackIdealAt, stalkIdeal_mul, Ideal.map_mul]
  exact le_antisymm (le_of_stalkIdeal_le fun y => (h y).le) (le_of_stalkIdeal_le fun y => (h y).ge)

/-- The pull back of a power of an ideal sheaf is the power of the pull back. -/
theorem idealSheaf_comap_pow (I : X.IdealSheafData) (f : Y ⟶ X) (n : ℕ) :
    (I ^ n).comap f = I.comap f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact comap_top f
  | succ n ih => rw [pow_succ, pow_succ, idealSheaf_comap_mul, ih]

/-- Multiplication of ideal sheaves is monotone on the left. -/
theorem idealSheaf_mul_le_mul_left (I : X.IdealSheafData) {K K' : X.IdealSheafData} (h : K ≤ K') :
    I * K ≤ I * K' :=
  fun U => Ideal.mul_mono_right (h U)

/-- Proposition 6.1.7 of Volume 10: the ideal `K_d` of `X`. For `p : X₁ ⟶ X`, an ideal sheaf `J` on `X` and an ideal sheaf `J'` on `X₁`, it is the ideal of the local sections `f` of `𝒪_X` with `f 𝒪_{X₁} ⊆ J^d J'`, that is, the kernel of `𝒪_X → p_*(𝒪_{X₁} / J^d J')`. It is the push forward along `p` of the ideal sheaf `J^d 𝒪_{X₁} · J'`. -/
noncomputable def compositeIdeal (p : Y ⟶ X) (J : X.IdealSheafData) (J' : Y.IdealSheafData)
    (d : ℕ) : X.IdealSheafData :=
  (J.comap p ^ d * J').map p

variable (p : Y ⟶ X) (J : X.IdealSheafData) (J' : Y.IdealSheafData)

/-- An ideal sheaf `K` lies in `K_d` if and only if `K 𝒪_{X₁} ⊆ J^d J'`. -/
theorem le_compositeIdeal_iff {d : ℕ} {K : X.IdealSheafData} :
    K ≤ compositeIdeal p J J' d ↔ K.comap p ≤ J.comap p ^ d * J' :=
  le_map_iff_comap_le

/-- The easy half of Proposition 6.1.7(1): `K_d 𝒪_{X₁} ⊆ J^d J'`. -/
theorem comap_compositeIdeal_le (d : ℕ) :
    (compositeIdeal p J J' d).comap p ≤ J.comap p ^ d * J' :=
  comap_map_le _ _

/-- The easy half of Proposition 6.1.7(1) at a point `y` of `X₁`: the stalk of `K_d 𝒪_{X₁}` at `y`
lies in `J^d J'`. -/
theorem pullbackIdealAt_compositeIdeal_le (d : ℕ) (y : Y) :
    pullbackIdealAt p (compositeIdeal p J J' d) y ≤ pullbackIdealAt p J y ^ d * stalkIdeal J' y := by
  rw [← stalkIdeal_comap, ← stalkIdeal_comap, ← stalkIdeal_pow, ← stalkIdeal_mul]
  exact stalkIdeal_mono (comap_compositeIdeal_le p J J' d) y

/-- Step 1 of the proof of Proposition 6.1.7: `J^m K_d ⊆ K_{m + d}`. -/
theorem pow_mul_compositeIdeal_le (m d : ℕ) :
    J ^ m * compositeIdeal p J J' d ≤ compositeIdeal p J J' (m + d) := by
  rw [le_compositeIdeal_iff, idealSheaf_comap_mul, idealSheaf_comap_pow, pow_add, mul_assoc]
  exact idealSheaf_mul_le_mul_left _ (comap_compositeIdeal_le p J J' d)

/-- Step 1 of the proof of Proposition 6.1.7 on sections: if `a ∈ J(U)^m` and `s ∈ K_d(U)`, then
`a s ∈ K_{m + d}(U)`. -/
theorem mul_mem_compositeIdeal {m d : ℕ} {U : X.affineOpens} {a s : Γ(X, U)}
    (ha : a ∈ J.ideal U ^ m) (hs : s ∈ (compositeIdeal p J J' d).ideal U) :
    a * s ∈ (compositeIdeal p J J' (m + d)).ideal U :=
  pow_mul_compositeIdeal_le p J J' m d U (Ideal.mul_mem_mul ha hs)

/-- For `p` quasi-compact, the ideal `K_d` commutes with restriction to an open set `U` of `X`: the restriction of `K_d` to `U` is the ideal `K_d` of `p ∣_ U : p⁻¹ U ⟶ U` for the restrictions of `J` and `J'`. This follows from `comap_ι_map`, since pull back commutes with products and powers. -/
theorem comap_ι_compositeIdeal [QuasiCompact p] (d : ℕ) (U : X.Opens) :
    (compositeIdeal p J J' d).comap U.ι =
      compositeIdeal (p ∣_ U) (J.comap U.ι) (J'.comap (p ⁻¹ᵁ U).ι) d := by
  rw [compositeIdeal, compositeIdeal, comap_ι_map, idealSheaf_comap_mul, idealSheaf_comap_pow,
    ← comap_comp, ← comap_comp, morphismRestrict_ι]

/-- The sections of the push forward of an ideal sheaf `𝔍` on an affine open set `U`. Let `V i` be
affine open sets of `X₁` that cover `p⁻¹ U`. A section `s` of `𝒪_X` on `U` lies in `𝔍.map p` if
and only if its pull back to each `V i` lies in `𝔍`. -/
theorem mem_ideal_map_iff [QuasiCompact p] (𝔍 : Y.IdealSheafData) (U : X.affineOpens)
    {ι : Type*} (V : ι → Y.affineOpens) (hV : ∀ i, (V i).1 ≤ p ⁻¹ᵁ U.1)
    (hcov : ∀ y ∈ p ⁻¹ᵁ U.1, ∃ i, y ∈ (V i).1) (s : Γ(X, U)) :
    s ∈ (𝔍.map p).ideal U ↔ ∀ i, (p.appLE U (V i) (hV i)).hom s ∈ 𝔍.ideal (V i) := by
  have key : ∀ i, p.appLE U (V i) (hV i) ≫ 𝔍.subschemeι.app (V i) =
      (𝔍.subschemeι ≫ p).app U ≫
        𝔍.subscheme.presheaf.map (homOfLE (𝔍.subschemeι.preimage_mono (hV i))).op := by
    intro i
    rw [Scheme.Hom.comp_app, Scheme.Hom.appLE, Category.assoc, Scheme.Hom.naturality]
    rfl
  rw [map, Scheme.Hom.ker_apply, RingHom.mem_ker]
  simp_rw [← ker_subschemeι_app, RingHom.mem_ker, ← CommRingCat.comp_apply, key,
    CommRingCat.comp_apply]
  constructor
  · intro h i
    rw [h, map_zero]
  · intro h
    refine 𝔍.subscheme.IsSheaf.section_ext fun x hx => ?_
    obtain ⟨i, hi⟩ := hcov _ hx
    refine ⟨𝔍.subschemeι ⁻¹ᵁ (V i).1, 𝔍.subschemeι.preimage_mono (hV i), hi, ?_⟩
    rw [map_zero]
    exact h i

end Singularity
