/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameSliceStable

/-!
# The twisted class parts of an ideal sheaf

Let `q : X ⟶ Y` be a map of schemes, `t` a global section of `X`, `J` an ideal sheaf on `X` and `J_n = (J : t^n) ∩ 𝒪_Y` its coefficient ideals on `Y` (`Singularity.coeffIdeal`). For an ideal sheaf `c` on `X` and a residue `j` mod `N`, the twisted class part of class `j` is

  `classPartOf_j(J) = ∑_{n ≡ j mod N} (J_n 𝒪_X) c^n`.

For a cube frame `A_T` over `A_S` with `T = S ∪ {v}` we take `t = t_v` and `c = (t_v) + π^(N_v)`, the ideal `C.coordIdeal v`. The untwisted class part, with `c = (t)`, is not stable for the translation `τ_v`, which moves `t_v`; the twisted one replaces `t^n` by `c^n`, which `τ_v` preserves up to the radius. This file proves the formal properties of the twisted class parts, which do not use the flows: products, stalks at points where `c` becomes `(t)`, invariance under the torus and the support.

## The proof

At a point `x` of `X`, the stalk of `classPartOf_j(J)` is `∑_{n ≡ j} (J_n)_{q x} 𝒪_{X,x} c_x^n`, since stalks commute with suprema, products, powers and pullbacks (`Singularity.stalkIdeal_classPartOf`). Products: for `q` affine, `J_n J'_m ⊆ (J J')_{n+m}`, since `q^* g t^n ∈ J` and `q^* h t^m ∈ J'` give `q^* (g h) t^{n+m} ∈ J J'`; with `c^n c^m = c^{n+m}` this gives `classPartOf_i(J) classPartOf_j(J') ⊆ classPartOf_{i+j}(J J')`. Stalks: if `c 𝒪_{Z,z} = (t)` at a point `z` of `ρ : Z ⟶ X`, then the pullback of `c^n` is that of `(t)^n`, so the pullbacks of the two class parts have the same stalk at `z`. Invariance: the `J_n` are invariant when `J` is (`Restricts.isInvariant_coeffIdeal`), their pullbacks along `q` are invariant (`Restricts.isInvariant`), `c` is invariant as a stable ideal, and invariance is kept by products, powers and arbitrary suprema. Support: the term `n = j.val` lies in the class part, so its support contains that of the class part; the support of `J_n 𝒪_X` lies in the boundary (`Restricts.support_coeffIdeal_subset`, `Restricts.support_subset`), and so does that of `c^n`, a stable ideal.

## Main definitions

* `Singularity.classPartOf`: the twisted class part `∑_{n ≡ j mod N} (J_n 𝒪_X) c^n`.

## Main results

* `Singularity.stalkIdeal_iSup`: the stalk of a supremum of ideal sheaves is the supremum of the stalks.
* `Singularity.LinkFrame.IsInvariant.iSup`: a supremum of invariant ideal sheaves is invariant.
* `Singularity.coeffIdeal_mul_le`: `J_n J'_m ⊆ (J J')_{n+m}` for `q` affine.
* `Singularity.stalkIdeal_classPartOf`: the stalk of the twisted class part.
* `Singularity.classPartOf_mul_le`: the product of the class parts of classes `i` and `j` lies in the class part of class `i + j` of the product.
* `Singularity.stalkIdeal_comap_classPartOf_of_eq_span`: at a point where `c` pulls back to `(t)`, the twisted class part pulls back to the untwisted one.
* `Singularity.LinkFrame.CubeFrame.Restricts.isInvariant_classPartOf`: the twisted class parts of an invariant ideal are invariant.
* `Singularity.LinkFrame.CubeFrame.Restricts.support_classPartOf_subset`: they have their support in the boundary.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

section Lattice

variable {Z : Scheme.{u}}

/-- The sections of a supremum of ideal sheaves are the supremum of the sections, for a supremum over any index sort. -/
theorem idealSheafData_ideal_iSup {ι : Sort*} (I : ι → Z.IdealSheafData) (U : Z.affineOpens) :
    (⨆ i, I i).ideal U = ⨆ i, (I i).ideal U := by
  have h : (⨆ i, I i).ideal = ⨆ i, (I i).ideal := by
    rw [← sSup_range, ← sSup_range, Scheme.IdealSheafData.ideal_sSup, ← Set.range_comp,
      Function.comp_def]
  rw [h, iSup_apply]

/-- The stalk of a supremum of ideal sheaves is the supremum of the stalks. -/
theorem stalkIdeal_iSup {ι : Sort*} (I : ι → Z.IdealSheafData) (z : Z) :
    stalkIdeal (⨆ i, I i) z = ⨆ i, stalkIdeal (I i) z := by
  obtain ⟨U, hz⟩ := exists_affineOpens_mem z
  rw [stalkIdeal_eq_map_germ _ U hz, idealSheafData_ideal_iSup, Ideal.map_iSup]
  exact iSup_congr fun i => (stalkIdeal_eq_map_germ _ U hz).symm

end Lattice

/-- A supremum of graded subgroups is graded. -/
theorem IsGradedBy.iSup {Λ K : Type*} [AddCommGroup K] {weight : Λ → AddSubgroup K} {ι : Sort*}
    {S : ι → AddSubgroup K} (hS : ∀ i, IsGradedBy weight (S i)) :
    IsGradedBy weight (⨆ i, S i) := by
  unfold IsGradedBy at hS ⊢
  exact le_antisymm (iSup_le fun i => (hS i).le.trans
    (iSup_mono fun _ => inf_le_inf_right _ (le_iSup S i))) (iSup_le fun _ => inf_le_left)

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- A supremum of invariant ideal sheaves is invariant: an element of the sections of the supremum on a torus stable affine open set is a finite sum of sections of the terms, each of which is a sum of homogeneous elements of its own sections, hence of the sections of the supremum. -/
theorem IsInvariant.iSup {ι : Sort*} {J : ι → A.X.IdealSheafData}
    (hJ : ∀ i, A.IsInvariant (J i)) : A.IsInvariant (⨆ i, J i) := fun x => by
  set φ := (sectionsToFunctionField (A.stableOpen x : A.X.Opens) x
    (A.mem_stableOpen x)).toAddMonoidHom
  change _ = _
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  rintro _ ⟨g, hg, rfl⟩
  change g ∈ (⨆ i, J i).ideal (A.stableOpen x) at hg
  rw [idealSheafData_ideal_iSup] at hg
  set T := ⨆ ℓ, ((⨆ i, J i).ideal (A.stableOpen x)).toAddSubgroup.map φ ⊓ A.weight ℓ
  refine Submodule.iSup_induction (motive := fun g => φ g ∈ T) _ hg (fun i g hg => ?_) ?_
    fun g h hg hh => ?_
  · have hle : ((J i).ideal (A.stableOpen x)).toAddSubgroup.map φ ≤
        ((⨆ i, J i).ideal (A.stableOpen x)).toAddSubgroup.map φ :=
      AddSubgroup.map_mono (Scheme.IdealSheafData.le_def.1 (le_iSup J i) _)
    exact (hJ i x).le.trans (iSup_mono fun _ => inf_le_inf_right _ hle) ⟨g, hg, rfl⟩
  · simpa only [map_zero] using zero_mem T
  · simpa only [map_add] using add_mem hg hh

end LinkFrame

section ClassPart

variable {X Y : Scheme.{u}}

/-- The coefficient ideals multiply: `J_n J'_m ⊆ (J J')_{n+m}` for `q` affine. If `q^* g t^n ∈ J` and `q^* h t^m ∈ J'` on `q⁻¹ U`, then `q^* (g h) t^{n+m} ∈ J J'` there. -/
theorem coeffIdeal_mul_le (q : X ⟶ Y) [IsAffineHom q] (t : Γ(X, ⊤))
    (J J' : X.IdealSheafData) (n m : ℕ) :
    coeffIdeal q t J n * coeffIdeal q t J' m ≤ coeffIdeal q t (J * J') (n + m) := by
  refine Scheme.IdealSheafData.le_def.2 fun U => ?_
  let V : X.affineOpens := ⟨q ⁻¹ᵁ (U : Y.Opens), U.2.preimage q⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.mul_le]
  intro g hg h hh
  rw [mem_coeffIdeal q t J n (V := V) rfl] at hg
  rw [mem_coeffIdeal q t J' m (V := V) rfl] at hh
  rw [mem_coeffIdeal q t (J * J') (n + m) (V := V) rfl, map_mul, pow_add, mul_mul_mul_comm,
    Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  exact Ideal.mul_mem_mul hg hh

/-- The twisted class part `∑_{n ≡ j mod N} (J_n 𝒪_X) c^n` of class `j` of the ideal sheaf `J` on `X`, for a map `q : X ⟶ Y`, a global section `t` of `X` and an ideal sheaf `c` on `X`. Here `J_n = (J : t^n) ∩ 𝒪_Y` is the coefficient ideal (`Singularity.coeffIdeal`). For `c = (t)` this is the untwisted class part `∑_{n ≡ j} (J_n 𝒪_X) t^n`. -/
noncomputable def classPartOf (q : X ⟶ Y) (t : Γ(X, ⊤)) (c J : X.IdealSheafData) (N : ℕ)
    (j : ZMod N) : X.IdealSheafData :=
  ⨆ n : ℕ, ⨆ (_ : (n : ZMod N) = j), (coeffIdeal q t J n).comap q * c ^ n

/-- The stalk of the twisted class part at `x` is `∑_{n ≡ j} (J_n)_{q x} 𝒪_{X,x} c_x^n`. -/
theorem stalkIdeal_classPartOf (q : X ⟶ Y) (t : Γ(X, ⊤)) (c J : X.IdealSheafData) (N : ℕ)
    (j : ZMod N) (x : X) :
    stalkIdeal (classPartOf q t c J N j) x =
      ⨆ n : ℕ, ⨆ (_ : (n : ZMod N) = j),
        pullbackIdealAt q (coeffIdeal q t J n) x * stalkIdeal c x ^ n := by
  simp only [classPartOf, stalkIdeal_iSup, stalkIdeal_mul, stalkIdeal_pow, stalkIdeal_comap]

/-- The product of the twisted class parts of classes `i` and `j` lies in the twisted class part of class `i + j` of the product, for `q` affine: `J_n J'_m ⊆ (J J')_{n+m}` and `c^n c^m = c^{n+m}`. -/
theorem classPartOf_mul_le (q : X ⟶ Y) [IsAffineHom q] (t : Γ(X, ⊤))
    (c J J' : X.IdealSheafData) (N : ℕ) (i j : ZMod N) :
    classPartOf q t c J N i * classPartOf q t c J' N j ≤
      classPartOf q t c (J * J') N (i + j) := by
  refine le_of_stalkIdeal_le fun x => ?_
  rw [stalkIdeal_mul, stalkIdeal_classPartOf, stalkIdeal_classPartOf, stalkIdeal_classPartOf,
    Ideal.iSup_mul]
  refine iSup_le fun n => ?_
  rw [Ideal.iSup_mul]
  refine iSup_le fun hn => ?_
  rw [Ideal.mul_iSup]
  refine iSup_le fun m => ?_
  rw [Ideal.mul_iSup]
  refine iSup_le fun hm => le_iSup₂_of_le (n + m) (by rw [Nat.cast_add, hn, hm]) ?_
  rw [mul_mul_mul_comm, ← pow_add]
  refine Ideal.mul_mono_left ?_
  unfold pullbackIdealAt
  rw [← Ideal.map_mul, ← stalkIdeal_mul]
  exact Ideal.map_mono (stalkIdeal_mono (coeffIdeal_mul_le q t J J' n m) _)

/-- At a point `z` of `ρ : Z ⟶ X` where `c` pulls back to the ideal generated by `t`, the twisted class part pulls back to the untwisted one: the pullback of `c^n` at `z` is that of `(t)^n`. -/
theorem stalkIdeal_comap_classPartOf_of_eq_span (q : X ⟶ Y) (t : Γ(X, ⊤))
    (c J : X.IdealSheafData) (N : ℕ) (j : ZMod N) {Z : Scheme.{u}} (ρ : Z ⟶ X) (z : Z)
    (hc : pullbackIdealAt ρ c z =
      Ideal.span {(ρ.stalkMap z).hom (X.presheaf.germ ⊤ (ρ z) trivial t)}) :
    stalkIdeal ((classPartOf q t c J N j).comap ρ) z =
      stalkIdeal ((classPartOf q t (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})) J N
        j).comap ρ) z := by
  have ht : pullbackIdealAt ρ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})) z =
      Ideal.span {(ρ.stalkMap z).hom (X.presheaf.germ ⊤ (ρ z) trivial t)} := by
    rw [pullbackIdealAt, stalkIdeal_ofIdealTop_span_singleton, Ideal.map_span,
      Set.image_singleton]
  rw [pullbackIdealAt] at hc ht
  simp only [stalkIdeal_comap, pullbackIdealAt, stalkIdeal_classPartOf, Ideal.map_iSup,
    Ideal.map_mul, Ideal.map_pow, hc, ht]

end ClassPart

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}

/-- The twisted class parts `∑_{n ≡ j} (J_n 𝒪_{X_T}) c^n`, with `t = t_v` and `c = (t_v) + π^(N_v)`, of an invariant ideal `J` of `X_T` are invariant: the coefficient ideals `J_n` are invariant on `X_S`, so are their pullbacks to `X_T`, the ideal `c` is invariant, and invariance is kept by products, powers and suprema. -/
theorem Restricts.isInvariant_classPartOf (hq : C.Restricts C₀ q) (v : T)
    {J : C.frame.X.IdealSheafData} (hJ : C.frame.IsInvariant J) (N : ℕ) (j : ZMod N) :
    C.frame.IsInvariant (classPartOf q (C.coord v) (C.coordIdeal v) J N j) :=
  IsInvariant.iSup fun n => IsInvariant.iSup fun _ =>
    (hq.isInvariant (fun z => stalkIdeal_comap _ q z) (hq.isInvariant_coeffIdeal v hJ n)).mul
      ((C.isStable_coordIdeal v).1.pow n)

/-- The twisted class parts of an ideal `J` of `X_T` with support in the boundary have their support in the boundary. The term `n = j.val` lies in the class part of class `j`, so its support contains that of the class part. The support of `J_n 𝒪_{X_T}` lies in the boundary since that of `J_n` does, and so does the support of `c^n`, a stable ideal. -/
theorem Restricts.support_classPartOf_subset (hq : C.Restricts C₀ q) (v : T)
    {J : C.frame.X.IdealSheafData}
    (hJ : (J.support : Set C.frame.X) ⊆ C.frame.boundary.support) (N : ℕ) [NeZero N]
    (j : ZMod N) :
    ((classPartOf q (C.coord v) (C.coordIdeal v) J N j).support : Set C.frame.X) ⊆
      C.frame.boundary.support := by
  have hle : (coeffIdeal q (C.coord v) J j.val).comap q * C.coordIdeal v ^ j.val ≤
      classPartOf q (C.coord v) (C.coordIdeal v) J N j := by
    unfold classPartOf
    exact le_iSup₂_of_le j.val (ZMod.natCast_zmod_val j) le_rfl
  intro x hx
  have hx' := Scheme.IdealSheafData.support_antitone hle hx
  rw [Scheme.IdealSheafData.support_mul, ← SetLike.mem_coe,
    TopologicalSpace.Closeds.coe_sup] at hx'
  rcases hx' with hx' | hx'
  · exact hq.support_subset (fun z => stalkIdeal_comap _ q z)
      (hq.support_coeffIdeal_subset v hJ j.val) hx'
  · exact ((C.isStable_coordIdeal v).pow j.val).2.1 hx'

end CubeFrame

end LinkFrame

end Singularity
