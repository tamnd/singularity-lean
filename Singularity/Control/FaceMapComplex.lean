/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogChartCanonical

/-!
# A cone complex from surjective monoid maps

Handbook: Volume 10, Theorem 12.1.3 (the toric step, item A.3.4 of Appendix A), the cone complex of a log regular scheme of characteristic `p`.

The cone complex of a log regular scheme has a cell for each stratum, with the monoid of a chart at a point of the stratum, and for a specialization of strata the face map is the monoid map of the germs of the chart at the generization. Those maps are monoid maps `M_t → M_s`, while a `ConeComplex` asks for linear maps `ℤ^{r_t} → ℤ^{r_s}` of the ambient lattices with conditions on their kernels. This file translates.

A `FaceMapComplex` is a finite poset of cells with sharp toric monoids `M_t ⊆ ℤ^{r_t}`, and for `s ≤ t` a surjective monoid map `M_t → M_s`. The maps compose, the kernel face `F` of a map has `r_s + rank (F - F) = r_t`, every face of `M_t` is the kernel face of a cell `s ≤ t`, and the cells under `t` are ordered like their kernel faces. Each monoid map extends uniquely to a linear map of the lattices (`linearExtend`), and its kernel is `F - F` by `mem_lattice_of_map_eq_zero`, so the data is a `ConeComplex`.

## Main definitions

* `Singularity.kerFace g`: the elements of `Q` that a monoid map `g : Q → M` sends to `0`.
* `Singularity.FaceMapComplex`: a finite complex of sharp toric monoids given by surjective monoid maps.
* `Singularity.FaceMapComplex.proj K h`: the linear map `ℤ^{r_t} → ℤ^{r_s}` extending the monoid map of `s ≤ t`.
* `Singularity.FaceMapComplex.toConeComplex K`: the cone complex of a face map complex.

## Main results

* `Singularity.isFaceOf_kerFace`: the kernel of a monoid map to a sharp monoid is a face.
* `Singularity.linearExtend_surjective`, `Singularity.injective_of_surjective_of_rank_eq`: the linear extension of a surjective monoid map is surjective, and a surjective monoid map between monoids of the same rank is injective.
* `Singularity.FaceMapComplex.mem_closure_of_proj_eq_zero`: the kernel of `proj h` is spanned by the elements of `M_t` it contains.
* `Singularity.FaceMapComplex.projMonoid_toConeComplex`: the face maps of the cone complex are the given monoid maps.
-/

universe u

namespace Singularity

section KerFace

variable {r m : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {M : AddSubmonoid (Fin m → ℤ)}

/-- The elements of `Q` that a monoid map `g : Q → M` sends to `0`, as a submonoid of `ℤ^r`. -/
def kerFace (g : Q →+ M) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ∃ h : a ∈ Q, g ⟨a, h⟩ = 0}
  zero_mem' := ⟨Q.zero_mem, map_zero g⟩
  add_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    refine ⟨Q.add_mem ha hb, ?_⟩
    have h := map_add g ⟨a, ha⟩ ⟨b, hb⟩
    rw [ha0, hb0, add_zero] at h
    exact h

theorem mem_kerFace {g : Q →+ M} {a : Fin r → ℤ} : a ∈ kerFace g ↔ ∃ h : a ∈ Q, g ⟨a, h⟩ = 0 :=
  Iff.rfl

/-- The kernel of a monoid map to a sharp monoid is a face. -/
theorem isFaceOf_kerFace (hM : ∀ a, a ∈ M → -a ∈ M → a = 0) (g : Q →+ M) :
    IsFaceOf (kerFace g) Q where
  le _ h := h.fst
  mem_of_add_mem a ha b hb hab := by
    obtain ⟨_, h0⟩ := hab
    have h1 : ((g ⟨a, ha⟩ : M) : Fin m → ℤ) + g ⟨b, hb⟩ = 0 :=
      (congrArg Subtype.val (map_add g ⟨a, ha⟩ ⟨b, hb⟩)).symm.trans (congrArg Subtype.val h0)
    refine ⟨ha, Subtype.ext (hM _ (g ⟨a, ha⟩).2 ?_)⟩
    rw [neg_eq_of_add_eq_zero_right h1]
    exact (g ⟨b, hb⟩).2

end KerFace

section Surjective

variable {r m : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {M : AddSubmonoid (Fin m → ℤ)}

/-- The linear extension of a surjective monoid map `Q → M` is surjective, when `M - M = ℤ^m`. -/
theorem linearExtend_surjective (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hM : AddSubgroup.closure (M : Set (Fin m → ℤ)) = ⊤) {g : Q →+ M}
    (hg : Function.Surjective g) : Function.Surjective (linearExtend hQ (M.subtype.comp g)) := by
  have hle : AddSubgroup.closure (M : Set (Fin m → ℤ)) ≤
      (LinearMap.range (linearExtend hQ (M.subtype.comp g))).toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    intro b hb
    obtain ⟨a, ha⟩ := hg ⟨b, hb⟩
    exact ⟨a, (linearExtend_apply hQ _ a).trans (congrArg Subtype.val ha)⟩
  rw [hM] at hle
  intro b
  exact LinearMap.mem_range.1 (hle (AddSubgroup.mem_top b))

/-- A surjective monoid map `Q → M` is injective, when `Q - Q = ℤ^r`, `M - M = ℤ^m` and `r = m`: its linear extension is a surjective endomorphism of `ℤ^r`. -/
theorem injective_of_surjective_of_rank_eq (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hM : AddSubgroup.closure (M : Set (Fin m → ℤ)) = ⊤) {g : Q →+ M}
    (hg : Function.Surjective g) (hrm : r = m) : Function.Injective g := by
  intro a b hab
  have hinj := injective_of_surjective_of_eq hrm (linearExtend_surjective hQ hM hg)
  refine Subtype.ext (hinj ?_)
  rw [linearExtend_apply hQ _ a, linearExtend_apply hQ _ b]
  exact congrArg Subtype.val hab

end Surjective

/-- A finite complex of sharp toric monoids given by monoid maps. The cells form a finite partially ordered set. A cell `t` has a sharp toric monoid `M_t ⊆ ℤ^{r_t}`, and for `s ≤ t` a surjective monoid map `M_t → M_s`. The maps compose, the kernel face `F` of the map of `s ≤ t` has `r_s + rank (F - F) = r_t`, every face of `M_t` is the kernel face of a cell `s ≤ t`, and the cells under `t` are ordered like their kernel faces. -/
structure FaceMapComplex where
  /-- The cells. -/
  Cell : Type u
  [finite : Finite Cell]
  [partialOrder : PartialOrder Cell]
  /-- The rank `r_t` of a cell. -/
  rank : Cell → ℕ
  /-- The monoid `M_t ⊆ ℤ^{r_t}`. -/
  monoid : ∀ t, AddSubmonoid (Fin (rank t) → ℤ)
  isToricMonoid : ∀ t, IsToricMonoid (monoid t)
  sharp : ∀ t a, a ∈ monoid t → -a ∈ monoid t → a = 0
  /-- The monoid map `M_t → M_s` for `s ≤ t`. -/
  map : ∀ {s t : Cell}, s ≤ t → monoid t →+ monoid s
  map_refl : ∀ t a, map (le_refl t) a = a
  map_trans : ∀ {s t w : Cell} (hst : s ≤ t) (htw : t ≤ w) a,
    map (hst.trans htw) a = map hst (map htw a)
  map_surjective : ∀ {s t : Cell} (h : s ≤ t), Function.Surjective (map h)
  rank_add_rank : ∀ {s t : Cell} (h : s ≤ t), rank s + Face.rank (kerFace (map h)) = rank t
  exists_map_of_isFace : ∀ t (F : AddSubmonoid (Fin (rank t) → ℤ)), IsFaceOf F (monoid t) →
    ∃ s, ∃ h : s ≤ t, ∀ a : monoid t, (a : Fin (rank t) → ℤ) ∈ F ↔ map h a = 0
  le_of_map : ∀ {s s' t : Cell} (h : s ≤ t) (h' : s' ≤ t),
    (∀ a : monoid t, map h' a = 0 → map h a = 0) → s ≤ s'

namespace FaceMapComplex

attribute [instance] FaceMapComplex.finite FaceMapComplex.partialOrder

variable (K : FaceMapComplex.{u})

/-- The linear map `ℤ^{r_t} → ℤ^{r_s}` extending the monoid map of `s ≤ t`. -/
noncomputable def proj {s t : K.Cell} (h : s ≤ t) :
    (Fin (K.rank t) → ℤ) →ₗ[ℤ] (Fin (K.rank s) → ℤ) :=
  linearExtend (K.isToricMonoid t).closure_eq_top ((K.monoid s).subtype.comp (K.map h))

variable {K}

theorem proj_apply {s t : K.Cell} (h : s ≤ t) (a : K.monoid t) :
    K.proj h a = K.map h a :=
  linearExtend_apply _ _ a

theorem proj_surjective {s t : K.Cell} (h : s ≤ t) : Function.Surjective (K.proj h) :=
  linearExtend_surjective _ (K.isToricMonoid s).closure_eq_top (K.map_surjective h)

theorem proj_refl (t : K.Cell) (a : Fin (K.rank t) → ℤ) : K.proj (le_refl t) a = a := by
  have h : (LinearMap.id : (Fin (K.rank t) → ℤ) →ₗ[ℤ] _) = K.proj (le_refl t) :=
    linearExtend_unique _ _ fun a => congrArg Subtype.val (K.map_refl t a).symm
  rw [← h, LinearMap.id_apply]

theorem proj_trans {s t w : K.Cell} (hst : s ≤ t) (htw : t ≤ w) (a : Fin (K.rank w) → ℤ) :
    K.proj (hst.trans htw) a = K.proj hst (K.proj htw a) := by
  have h : K.proj hst ∘ₗ K.proj htw = K.proj (hst.trans htw) :=
    linearExtend_unique _ _ fun a => by
      rw [LinearMap.comp_apply, proj_apply htw a, proj_apply hst]
      exact congrArg Subtype.val (K.map_trans hst htw a).symm
  rw [← h, LinearMap.comp_apply]

theorem map_proj {s t : K.Cell} (h : s ≤ t) : (K.monoid t).map (K.proj h) = K.monoid s := by
  ext b
  rw [AddSubmonoid.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [show K.proj h a = K.map h ⟨a, ha⟩ from proj_apply h ⟨a, ha⟩]
    exact (K.map h _).2
  · intro hb
    obtain ⟨a, ha⟩ := K.map_surjective h ⟨b, hb⟩
    exact ⟨a, a.2, (proj_apply h a).trans (congrArg Subtype.val ha)⟩

/-- **The kernel of a face map.** The kernel of `proj h` is spanned by the elements of `M_t` it contains: it is the lattice `F - F` of the kernel face `F`, by `mem_lattice_of_map_eq_zero`. -/
theorem mem_closure_of_proj_eq_zero {s t : K.Cell} (h : s ≤ t) (a : Fin (K.rank t) → ℤ)
    (ha : K.proj h a = 0) :
    a ∈ AddSubgroup.closure {b | b ∈ K.monoid t ∧ K.proj h b = 0} := by
  have hF := isFaceOf_kerFace (K.sharp s) (K.map h)
  have hfF : ∀ c ∈ kerFace (K.map h), K.proj h c = 0 := fun c ⟨hc, hc0⟩ =>
    (proj_apply h ⟨c, hc⟩).trans (congrArg Subtype.val hc0)
  obtain ⟨f₁, h₁, f₂, h₂, rfl⟩ := Face.mem_lattice.1 (mem_lattice_of_map_eq_zero
    (K.isToricMonoid t) hF (proj_surjective h) hfF (K.rank_add_rank h) ha)
  exact sub_mem (AddSubgroup.subset_closure ⟨hF.le h₁, hfF _ h₁⟩)
    (AddSubgroup.subset_closure ⟨hF.le h₂, hfF _ h₂⟩)

theorem exists_proj_of_isFace (t : K.Cell) (F : AddSubmonoid (Fin (K.rank t) → ℤ))
    (hF : F ≤ K.monoid t) (hface : ∀ a ∈ K.monoid t, ∀ b ∈ K.monoid t, a + b ∈ F → a ∈ F) :
    ∃ s, ∃ h : s ≤ t, ∀ a ∈ K.monoid t, a ∈ F ↔ K.proj h a = 0 := by
  obtain ⟨s, h, hs⟩ := K.exists_map_of_isFace t F ⟨hF, hface⟩
  refine ⟨s, h, fun a ha => (hs ⟨a, ha⟩).trans ?_⟩
  rw [show K.proj h a = K.map h ⟨a, ha⟩ from proj_apply h ⟨a, ha⟩]
  exact ⟨fun h0 => congrArg Subtype.val h0, fun h0 => Subtype.ext h0⟩

theorem le_of_proj {s s' t : K.Cell} (h : s ≤ t) (h' : s' ≤ t)
    (hle : ∀ a ∈ K.monoid t, K.proj h' a = 0 → K.proj h a = 0) : s ≤ s' :=
  K.le_of_map h h' fun a ha => Subtype.ext ((proj_apply h a).symm.trans
    (hle a a.2 ((proj_apply h' a).trans (congrArg Subtype.val ha))))

variable (K)

/-- **The cone complex of a face map complex**, with the linear extensions of the monoid maps as face maps. -/
noncomputable def toConeComplex : ConeComplex.{u} where
  Cell := K.Cell
  rank := K.rank
  monoid := K.monoid
  isToricMonoid := K.isToricMonoid
  sharp := K.sharp
  proj := K.proj
  proj_refl := proj_refl
  proj_trans := proj_trans
  map_proj := map_proj
  mem_closure_of_proj_eq_zero := mem_closure_of_proj_eq_zero
  exists_proj_of_isFace := exists_proj_of_isFace
  le_of_proj := le_of_proj

@[simp]
theorem cell_toConeComplex : K.toConeComplex.Cell = K.Cell :=
  rfl

@[simp]
theorem rank_toConeComplex (t : K.Cell) : K.toConeComplex.rank t = K.rank t :=
  rfl

@[simp]
theorem monoid_toConeComplex (t : K.Cell) : K.toConeComplex.monoid t = K.monoid t :=
  rfl

theorem le_toConeComplex_iff {s t : K.Cell} :
    (s : K.toConeComplex.Cell) ≤ (t : K.toConeComplex.Cell) ↔ s ≤ t :=
  Iff.rfl

/-- The face maps of the cone complex are the given monoid maps. -/
theorem projMonoid_toConeComplex {s t : K.Cell} (h : s ≤ t) (a : K.monoid t) :
    K.toConeComplex.projMonoid h a = K.map h a :=
  Subtype.ext (proj_apply h a)

end FaceMapComplex

end Singularity
