/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.RegularLocalRing.Defs
import Singularity.Algebra.T6DimensionFormula
import Singularity.Monomialization.Chart.Refinement
import Singularity.Statements.Embedded

/-!
# The ring of a regular local chart is regular

Lemma 13.1.8(a) of Volume 10 of the handbook: let `C = (R; x; y; w)` be a regular local chart of a subfield `L` of `Ω`. Then `R` is a regular local ring of dimension `r + c`, and `x, y` is a regular system of parameters.

The proof follows the book. The local ring `R_B` of an affine model `B` is local, with maximal ideal `{f : |f| < 1}`, and it is the localization of `B` at its elements of absolute value `1`. So it is a Noetherian local domain essentially of finite type over `k`, with fraction field `L`. The residue map `R_B → κ` has kernel the maximal ideal, so it embeds the residue field `κ(R)` into `κ`. By (C3) every residue is separable, hence algebraic, over the residues of `w`, so `trdeg_k κ(R) ≤ s`. The formula D1 (Lemma 3.43.2) gives `dim R + trdeg_k κ(R) = trdeg_k L = r + c + s` by (C4), so `dim R ≥ r + c`. By (C1) the `r + c` elements `x, y` generate the maximal ideal, and Krull's height theorem gives `dim R ≤ r + c`. So `dim R = r + c`, `trdeg_k κ(R) = s`, and `R` is regular with regular system of parameters `x, y`.

## Main results

* `isUnit_localRing_iff`: Lemma 13.1.8(b) in the ring `R_B`: its units are its elements with `|f| = 1`.
* `isLocalRing_localRing`, `mem_maximalIdeal_localRing`: `R_B` is a local ring with maximal ideal `{f : |f| < 1}`.
* `essFiniteType_localRing`: `R_B` is essentially of finite type over `k`.
* `residueHom`: the residue map `R_B → κ`, with kernel the maximal ideal (`residueHom_eq_zero_iff`).
* `IsRegularLocalChart.isRegularLocalRing`, `IsRegularLocalChart.ringKrullDim_ring`, `IsRegularLocalChart.isRegularSystemOfParameters`: Lemma 13.1.8(a).
* `IsRegularLocalChart.coords_injective`: the coordinates `z, y` are `r + c` distinct elements of `R`.
* `IsRegularLocalChart.trdeg_residueField`: the residue field of `R` has transcendence degree `s` over `k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section LocalRing

variable {A : Subalgebra k (HahnSeries ℝ κ)}

/-- Lemma 13.1.8(b) in the ring `R_B`: when `|b| ≤ 1` on `B`, an element `f` of `R_B` is a unit exactly when `|f| = 1`. -/
theorem isUnit_localRing_iff (hA : ∀ a ∈ A, absVal a ≤ 1) {f : localRing A} :
    IsUnit f ↔ absVal (f : HahnSeries ℝ κ) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := absVal_le_one_of_mem_localRing hA u.1.2
    have h2 := absVal_le_one_of_mem_localRing hA u⁻¹.1.2
    have h : absVal (u.1 : HahnSeries ℝ κ) * absVal (u⁻¹.1 : HahnSeries ℝ κ) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one]
    refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
    exact ((mul_le_of_le_one_right zero_le h2).trans_lt hlt).ne h
  · intro h
    have hf0 : (f : HahnSeries ℝ κ) ≠ 0 := fun h0 => by simp [h0] at h
    exact isUnit_iff_exists_inv.2 ⟨⟨_, inv_mem_localRing f.2 h⟩, Subtype.ext (mul_inv_cancel₀ hf0)⟩

/-- The ring `R_B` is a local ring when `|b| ≤ 1` on `B` (Definition 13.1.3): its non-units are its elements with `|f| < 1`, and these are closed under sums. -/
theorem isLocalRing_localRing (hA : ∀ a ∈ A, absVal a ≤ 1) : IsLocalRing (localRing A) := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [mem_nonunits_iff, isUnit_localRing_iff hA] at ha hb ⊢
  have ha' := lt_of_le_of_ne (absVal_le_one_of_mem_localRing hA a.2) ha
  have hb' := lt_of_le_of_ne (absVal_le_one_of_mem_localRing hA b.2) hb
  exact ((absVal.map_add _ _).trans_lt (max_lt ha' hb')).ne

/-- The maximal ideal of `R_B` is `{f : |f| < 1}`, when `|b| ≤ 1` on `B` (Definition 13.1.3). -/
theorem mem_maximalIdeal_localRing (hA : ∀ a ∈ A, absVal a ≤ 1) [hR : IsLocalRing (localRing A)]
    {f : localRing A} :
    f ∈ IsLocalRing.maximalIdeal (localRing A) ↔ absVal (f : HahnSeries ℝ κ) < 1 :=
  (IsLocalRing.mem_maximalIdeal f).trans ((not_congr (isUnit_localRing_iff hA)).trans
    (absVal_le_one_of_mem_localRing hA f.2).lt_iff_ne.symm)

/-- The ring `R_B` is essentially of finite type over `k` when `B` is finitely generated and `|b| ≤ 1` on `B`: it is the localization of `B` at its elements of absolute value `1` (Definition 13.1.3). -/
theorem essFiniteType_localRing (hA : ∀ a ∈ A, absVal a ≤ 1) (hfg : A.FG) :
    Algebra.EssFiniteType k (localRing A) := by
  let M : Submonoid A :=
    { carrier := {s | absVal (s : HahnSeries ℝ κ) = 1}
      mul_mem' := fun {a b} (ha : absVal (a : HahnSeries ℝ κ) = 1)
          (hb : absVal (b : HahnSeries ℝ κ) = 1) =>
        show absVal ((a * b : A) : HahnSeries ℝ κ) = 1 by
          rw [MulMemClass.coe_mul, map_mul, ha, hb, one_mul]
      one_mem' := show absVal (1 : HahnSeries ℝ κ) = 1 from map_one _ }
  let : Algebra A (localRing A) :=
    (Subalgebra.inclusion fun _ => mem_localRing_of_mem).toAlgebra
  have : IsScalarTower k A (localRing A) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization M (localRing A) :=
    { map_units := fun s => (isUnit_localRing_iff hA).2 s.2
      surj := fun f => by
        obtain ⟨a, ha, s, hs, hs1, hf⟩ := f.2
        have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
        refine ⟨(⟨a, ha⟩, ⟨⟨s, hs⟩, hs1⟩), Subtype.ext ?_⟩
        show (f : HahnSeries ℝ κ) * s = a
        rw [hf, div_mul_cancel₀ a hs0]
      exists_of_eq := fun {x y} h => ⟨1, by
        rw [Submonoid.coe_one, one_mul, one_mul]
        exact Subtype.ext (congrArg (fun z : localRing A => (z : HahnSeries ℝ κ)) h)⟩ }
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  have : Algebra.EssFiniteType A (localRing A) := .of_isLocalization (localRing A) M
  exact .comp k A (localRing A)

/-- The residue map `R_B → κ`, `f ↦ f̄`, a map of `k`-algebras when `|b| ≤ 1` on `B` (proof of Lemma 13.1.8(a)). -/
noncomputable def residueHom (hA : ∀ a ∈ A, absVal a ≤ 1) : localRing A →ₐ[k] κ where
  toFun f := residue (f : HahnSeries ℝ κ)
  map_one' := by simpa using residue_C (1 : κ)
  map_mul' f g := residue_mul (absVal_le_one_of_mem_localRing hA f.2)
    (absVal_le_one_of_mem_localRing hA g.2)
  map_zero' := by simpa using residue_C (0 : κ)
  map_add' f g := residue_add _ _
  commutes' c := by
    show residue (algebraMap k (HahnSeries ℝ κ) c) = algebraMap k κ c
    rw [HahnSeries.algebraMap_apply]
    exact residue_C _

theorem residueHom_apply (hA : ∀ a ∈ A, absVal a ≤ 1) (f : localRing A) :
    residueHom hA f = residue (f : HahnSeries ℝ κ) :=
  rfl

/-- The kernel of the residue map `R_B → κ` is `{f : |f| < 1}`, the maximal ideal of `R_B` (proof of Lemma 13.1.8(a)). -/
theorem residueHom_eq_zero_iff (hA : ∀ a ∈ A, absVal a ≤ 1) {f : localRing A} :
    residueHom hA f = 0 ↔ absVal (f : HahnSeries ℝ κ) < 1 :=
  ⟨fun h => lt_of_le_of_ne (absVal_le_one_of_mem_localRing hA f.2)
    fun h1 => residue_ne_zero_of_absVal_eq_one h1 h, residue_eq_zero_of_absVal_lt_one⟩

end LocalRing

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
  (hC : IsRegularLocalChart L C)
include hC

/-- The ring `R` of a regular local chart is a local ring (Lemma 13.1.8(a)). -/
theorem isLocalRing : IsLocalRing C.ring :=
  isLocalRing_localRing hC.model.2.2.2

/-- The ring `R` of a regular local chart is essentially of finite type over `k` (Lemma 13.1.8(a)). -/
theorem essFiniteType : Algebra.EssFiniteType k C.ring :=
  essFiniteType_localRing hC.model.2.2.2 hC.model.1

/-- The ring `R` of a regular local chart is Noetherian (Lemma 13.1.8(a)). -/
theorem isNoetherianRing : IsNoetherianRing C.ring :=
  have := essFiniteType hC
  Algebra.EssFiniteType.isNoetherianRing k C.ring

/-- The coordinates `x, y` of a regular local chart, as elements of its ring `R`. -/
def coords : Fin C.r ⊕ Fin C.c → C.ring :=
  Sum.elim (fun i => ⟨C.z i, hC.z_mem i⟩) fun j => ⟨C.y j, hC.y_mem j⟩

/-- By (C1) the coordinates `x, y` generate the maximal ideal of `R` (Lemma 13.1.8(a)). -/
theorem span_coords [IsLocalRing C.ring] :
    Ideal.span (Set.range (coords hC)) = IsLocalRing.maximalIdeal C.ring := by
  have hA := hC.model.2.2.2
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i | j, rfl⟩
    · exact (mem_maximalIdeal_localRing hA (hR := ‹_›)).2 (hC.absVal_z_lt_one i)
    · exact (mem_maximalIdeal_localRing hA (hR := ‹_›)).2 (hC.absVal_y_lt_one j)
  · intro f hf
    obtain ⟨g, h, hg, hh, hfe⟩ :=
      (hC.maximalIdeal f f.2).1 ((mem_maximalIdeal_localRing hA (hR := ‹_›)).1 hf)
    have hf' : f = ∑ i, (⟨g i, hg i⟩ : C.ring) * coords hC (Sum.inl i) +
        ∑ j, (⟨h j, hh j⟩ : C.ring) * coords hC (Sum.inr j) := by
      apply Subtype.ext
      simp only [coords, Sum.elim_inl, Sum.elim_inr, AddMemClass.coe_add,
        AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
      exact hfe
    rw [hf']
    exact Ideal.add_mem _
      (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩))
      (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩))

/-- The maximal ideal of `R` is generated by at most `r + c` elements (Lemma 13.1.8(a)). -/
theorem spanFinrank_maximalIdeal_le [IsLocalRing C.ring] :
    (IsLocalRing.maximalIdeal C.ring).spanFinrank ≤ C.r + C.c := by
  classical
  rw [← span_coords hC, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

/-- By (C3) the residue field of `R` is algebraic over the residues of `w`, so its transcendence degree over `k` is at most `s` (Lemma 13.1.8(a)). -/
theorem trdeg_residueField_le [IsLocalRing C.ring] :
    Algebra.trdeg k (IsLocalRing.ResidueField C.ring) ≤ C.s := by
  classical
  have hA := hC.model.2.2.2
  let φ : C.ring →ₐ[k] κ := residueHom hA
  have hker : ∀ f ∈ IsLocalRing.maximalIdeal C.ring, φ f = 0 := fun f hf =>
    (residueHom_eq_zero_iff hA).2 ((mem_maximalIdeal_localRing hA (hR := ‹_›)).1 hf)
  let ψ : IsLocalRing.ResidueField C.ring →ₐ[k] κ := Ideal.Quotient.liftₐ _ φ hker
  have hψ : Function.Injective ψ := ψ.toRingHom.injective
  let w' : Fin C.s → IsLocalRing.ResidueField C.ring := fun l =>
    IsLocalRing.residue C.ring ⟨C.w l, hC.w_mem l⟩
  let S := Algebra.adjoin k (Set.range w')
  let T := Algebra.adjoin k (Set.range fun l => residue (C.w l))
  have hST : S.map ψ = T := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  let g : S →ₐ[k] T := (ψ.comp S.val).codRestrict T fun x => by
    rw [← hST]
    exact Subalgebra.mem_map.2 ⟨x, x.2, rfl⟩
  have hg : Function.Surjective g := by
    rintro ⟨t, ht⟩
    rw [← hST] at ht
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 ht
    exact ⟨⟨x, hx⟩, rfl⟩
  have : Algebra.IsAlgebraic S (IsLocalRing.ResidueField C.ring) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective x
    refine IsAlgebraic.of_ringHom_of_comp_eq (f := (g : S →+* T))
      (g := (ψ : IsLocalRing.ResidueField C.ring →+* κ)) ?_ hg hψ (RingHom.ext fun _ => rfl)
    show IsAlgebraic T (residue (f : HahnSeries ℝ κ))
    open IntermediateField.algebraAdjoinAdjoin in
    exact (IsFractionRing.isAlgebraic_iff T
      (IntermediateField.adjoin k (Set.range fun l => residue (C.w l))) κ).2
      (hC.residue_isSeparable f f.2).isIntegral.isAlgebraic
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range w')).trans ?_
  simpa using Cardinal.mk_range_le_lift (f := w')

/-- The dimension formula D1 for `R`: `dim R = r + c` and `trdeg_k κ(R) = s` (Lemma 13.1.8(a)). -/
theorem ringKrullDim_ring_and_trdeg [IsLocalRing C.ring] :
    ringKrullDim C.ring = (C.r + C.c : ℕ) ∧
      Algebra.trdeg k (IsLocalRing.ResidueField C.ring) = C.s := by
  have := essFiniteType hC
  have := IsRegularLocalChart.isNoetherianRing hC
  have hsub : ∀ f : C.ring, (f : HahnSeries ℝ κ) ∈ L := fun f => hC.model.localRing_subset f.2
  let i : C.ring →+* L :=
    { toFun := fun f => ⟨f, hsub f⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra C.ring L := i.toAlgebra
  have : IsScalarTower k C.ring L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul C.ring L := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun a b h => Subtype.ext (congrArg (fun z : L => (z : HahnSeries ℝ κ)) h)
  have : IsFractionRing C.ring L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hC.model.2.2.1 z z.2
    exact ⟨⟨a, mem_localRing_of_mem ha⟩, ⟨b, mem_localRing_of_mem hb⟩,
      Subtype.ext (by rw [hz]; rfl)⟩
  obtain ⟨d, t, hd, ht, hL⟩ :=
    Singularity.Algebra.exists_ringKrullDim_eq_and_trdeg_eq_add k (R := C.ring) L
  have h1 : C.r + C.c + C.s = d + t := by exact_mod_cast hC.card_eq_trdeg.trans hL
  have h2 : t ≤ C.s := by
    have := trdeg_residueField_le hC
    rw [ht] at this
    exact_mod_cast this
  have h3 : d ≤ C.r + C.c := by
    have h := (ringKrullDim_le_spanFinrank_maximalIdeal C.ring).trans
      (Nat.cast_le.2 (spanFinrank_maximalIdeal_le hC) : (_ : WithBot ℕ∞) ≤ _)
    rw [hd] at h
    exact_mod_cast h
  refine ⟨by rw [hd]; congr 1; omega, by rw [ht]; congr 1; omega⟩

/-- **Lemma 13.1.8(a), the dimension.** The ring `R` of a regular local chart has dimension `r + c`. -/
theorem ringKrullDim_ring : ringKrullDim C.ring = (C.r + C.c : ℕ) :=
  have := IsRegularLocalChart.isLocalRing hC
  (ringKrullDim_ring_and_trdeg hC).1

/-- The residue field of the ring `R` of a regular local chart has transcendence degree `s` over `k` (proof of Lemma 13.1.8(a)). -/
theorem trdeg_residueField [IsLocalRing C.ring] :
    Algebra.trdeg k (IsLocalRing.ResidueField C.ring) = C.s :=
  (ringKrullDim_ring_and_trdeg hC).2

/-- **Lemma 13.1.8(a).** The ring `R` of a regular local chart is a regular local ring. -/
theorem isRegularLocalRing : IsRegularLocalRing C.ring := by
  have := IsRegularLocalChart.isLocalRing hC
  have := IsRegularLocalChart.isNoetherianRing hC
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le C.ring ?_
  rw [ringKrullDim_ring hC]
  exact_mod_cast spanFinrank_maximalIdeal_le hC

/-- **Lemma 13.1.8(a), the parameters.** The coordinates `x, y` of a regular local chart form a regular system of parameters of `R`. -/
theorem isRegularSystemOfParameters [IsLocalRing C.ring] [DecidableEq C.ring] :
    IsRegularSystemOfParameters (Finset.univ.image (coords hC)) := by
  have := IsRegularLocalChart.isNoetherianRing hC
  have hspan : Ideal.span ((Finset.univ.image (coords hC) : Finset C.ring) : Set C.ring) =
      IsLocalRing.maximalIdeal C.ring := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, span_coords hC]
  refine ⟨hspan, ?_⟩
  have hle : (Finset.univ.image (coords hC)).card ≤ C.r + C.c :=
    Finset.card_image_le.trans (by simp)
  have hge : ringKrullDim C.ring ≤ ((Finset.univ.image (coords hC)).card : WithBot ℕ∞) := by
    refine (ringKrullDim_le_spanFinrank_maximalIdeal C.ring).trans ?_
    rw [← hspan]
    exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans
      (Set.ncard_coe_finset _).le
  rw [ringKrullDim_ring hC] at hge ⊢
  have : C.r + C.c ≤ (Finset.univ.image (coords hC)).card := by exact_mod_cast hge
  exact_mod_cast le_antisymm hle this

/-- The coordinates `z, y` of a regular local chart are `r + c` distinct elements of its ring `R`, since they form a regular system of parameters of a ring of dimension `r + c` (Lemma 13.1.8(a)). -/
theorem coords_injective : Function.Injective (coords hC) := by
  classical
  have := IsRegularLocalChart.isLocalRing hC
  have h := (IsRegularLocalChart.isRegularSystemOfParameters hC).2
  rw [IsRegularLocalChart.ringKrullDim_ring hC] at h
  have hcard : (Finset.univ.image (IsRegularLocalChart.coords hC)).card =
      (Finset.univ : Finset (Fin C.r ⊕ Fin C.c)).card := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast h
  exact fun a b hab => Finset.injOn_of_card_image_eq hcard (Finset.mem_coe.2 (Finset.mem_univ a))
    (Finset.mem_coe.2 (Finset.mem_univ b)) hab

end IsRegularLocalChart

end Singularity.Monomialization
