/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.CorankZero
import Singularity.Charts.Proof.PushPoint

/-!
# A reference chart for a push

Let `C₁` be a monomial chart of `K ⊆ Ω = HahnSeries ℝ κ`, let `0 < |u| < 1`, and let
`Q : K(u) → Ω` be a `k`-embedding with `Q u = u`. The pushed chart `Cu = Charts.pushChart Q C₁`
has the coordinates of `C₁` moved by `Q` and the new monomial coordinate `u`.

## Main declarations

* `Charts.pushChartIdx`: the coordinates of `Cu`, indexed by `Option C₁.Idx` (`none` for `u`).
* `Charts.coe_adjoin_pushImageChart_model`: `Q(A₁)[u]` is the image of `A₁[u]` under `Q`.
* `Charts.exists_pushRefChart`: when `Q(K(u))` has local monomialization, a monomial chart `R₁`
  of `Q(K(u))` with the hypotheses of `Charts.PushedJacobianBound` on its reference chart. It
  dominates `Cu` and has monomial denominators over `Q(A₁)[u]`. Local monomialization is applied
  to `Q(A₁)[u]`, adapting `u` and the images of the coordinates `z` and of the non-zero
  generators of the model of a finer chart `C₃`.

This is part of the row 4 port of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **The index of the pushed chart.** The coordinates of `pushChart Q hC` are the images of
those of `C` and the new monomial coordinate `u`. They are indexed by `Option C.Idx`: `none` is
`u`, the last monomial coordinate, and `some l` is the coordinate `l` of `C`. -/
noncomputable def pushChartIdx {K : IntermediateField k (HahnSeries ℝ κ)} {u : HahnSeries ℝ κ}
    (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ) {C : Chart k κ} (hC : IsRegularLocalChart K C) :
    Option C.Idx ≃ (pushChart Q hC).Idx :=
  show Option (Fin C.r ⊕ (Fin C.c ⊕ Fin C.s)) ≃ Fin (C.r + 1) ⊕ (Fin C.c ⊕ Fin C.s) from
  { toFun := fun o => o.elim (.inl (Fin.last C.r)) (Sum.elim (fun i => .inl i.castSucc) .inr)
    invFun := Sum.elim (fun i => Fin.lastCases none (fun i => some (Sum.inl i)) i)
      (fun j => some (Sum.inr j))
    left_inv := by
      rintro (_ | (i | j))
      · simp
      · simp
      · rfl
    right_inv := by
      rintro (i | j)
      · induction i using Fin.lastCases <;> simp
      · rfl }

/-- The coordinate `some l` of the pushed chart is the image under `Q` of the coordinate `l` of
`C`. -/
theorem pushChart_coord_pushChartIdx_some {K : IntermediateField k (HahnSeries ℝ κ)}
    {u : HahnSeries ℝ κ} (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ) {C : Chart k κ}
    (hC : IsRegularLocalChart K C) (l : C.Idx) (f : adjoinTuple K ![u])
    (hf : (f : HahnSeries ℝ κ) = C.coord l) :
    (pushChart Q hC).coord (pushChartIdx Q hC (some l)) = Q f := by
  rcases l with i | j | j
  · exact (snocChart_z_castSucc (S := pushImageChart Q hC) (a := u) i).trans
      (congrArg Q (Subtype.ext hf.symm))
  · show Q ⟨C.y j, _⟩ = Q f
    exact congrArg Q (Subtype.ext hf.symm)
  · show Q ⟨C.w j, _⟩ = Q f
    exact congrArg Q (Subtype.ext hf.symm)

/-- The normalizer `some l` of the pushed chart is the image under `Q` of the normalizer `l` of
`C`. -/
theorem pushChart_normalizer_pushChartIdx_some {K : IntermediateField k (HahnSeries ℝ κ)}
    {u : HahnSeries ℝ κ} (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ) {C : Chart k κ}
    (hC : IsRegularLocalChart K C) (l : C.Idx) (f : adjoinTuple K ![u])
    (hf : (f : HahnSeries ℝ κ) = C.normalizer l) :
    (pushChart Q hC).normalizer (pushChartIdx Q hC (some l)) = Q f := by
  rcases l with i | j
  · exact (snocChart_z_castSucc (S := pushImageChart Q hC) (a := u) i).trans
      (congrArg Q (Subtype.ext hf.symm))
  · show (1 : HahnSeries ℝ κ) = Q f
    rw [show f = 1 from Subtype.ext hf, map_one]

/-- The coordinate `none` of the pushed chart is `u`. -/
theorem pushChart_coord_pushChartIdx_none {K : IntermediateField k (HahnSeries ℝ κ)}
    {u : HahnSeries ℝ κ} (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ) {C : Chart k κ}
    (hC : IsRegularLocalChart K C) : (pushChart Q hC).coord (pushChartIdx Q hC none) = u :=
  show (snocChart (pushImageChart Q hC) u).z (Fin.last _) = u from snocChart_z_last

/-- The normalizer `none` of the pushed chart is `u`. -/
theorem pushChart_normalizer_pushChartIdx_none {K : IntermediateField k (HahnSeries ℝ κ)}
    {u : HahnSeries ℝ κ} (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ) {C : Chart k κ}
    (hC : IsRegularLocalChart K C) : (pushChart Q hC).normalizer (pushChartIdx Q hC none) = u :=
  show (snocChart (pushImageChart Q hC) u).z (Fin.last _) = u from snocChart_z_last

/-- The algebra `Q(A)[u]`, for the affine model `A` of `C`, is the image under `Q` of the
elements of `K(u)` in `A[u]`. -/
theorem coe_adjoin_pushImageChart_model {K : IntermediateField k (HahnSeries ℝ κ)}
    {u : HahnSeries ℝ κ} {Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ} {C : Chart k κ}
    (hC : IsRegularLocalChart K C) (hQu : Q (adjoinParam K u) = u) :
    ((Algebra.adjoin k (((pushImageChart Q hC).model : Set (HahnSeries ℝ κ)) ∪ Set.range ![u]) :
      Subalgebra k (HahnSeries ℝ κ)) : Set (HahnSeries ℝ κ)) =
      Q '' {f | (f : HahnSeries ℝ κ) ∈ C.model ⊔ Algebra.adjoin k {u}} := by
  set A := Algebra.adjoin k (((pushImageChart Q hC).model : Set (HahnSeries ℝ κ)) ∪
    Set.range ![u])
  ext y
  refine ⟨fun hy => ?_, ?_⟩
  · let B : Subalgebra k (adjoinTuple K ![u]) :=
      (C.model ⊔ Algebra.adjoin k {u}).comap (adjoinTuple K ![u]).val
    have hle : A ≤ B.map Q := by
      refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · intro x hx
        obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hx
        exact Subalgebra.mem_map.2 ⟨⟨a, le_adjoinTuple K ![u] (hC.model.2.1 a.2)⟩,
          (le_sup_left : C.model ≤ C.model ⊔ Algebra.adjoin k {u}) a.2, rfl⟩
      · rintro _ ⟨i, rfl⟩
        rw [Fin.fin_one_eq_zero i]
        exact Subalgebra.mem_map.2 ⟨adjoinParam K u,
          (le_sup_right : Algebra.adjoin k {u} ≤ C.model ⊔ Algebra.adjoin k {u})
            (Algebra.subset_adjoin (Set.mem_singleton u)), hQu⟩
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 (hle hy)
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    have hle : C.model ⊔ Algebra.adjoin k {u} ≤ (A.comap Q).map (adjoinTuple K ![u]).val := by
      refine sup_le (fun a ha => Subalgebra.mem_map.2 ⟨⟨a, le_adjoinTuple K ![u] (hC.model.2.1 ha)⟩,
        (Subalgebra.mem_comap _ _ _).2 (Algebra.subset_adjoin (Or.inl ((AlgHom.mem_range _).2
          ⟨⟨a, ha⟩, rfl⟩))), rfl⟩) (Algebra.adjoin_le (Set.singleton_subset_iff.2
            (Subalgebra.mem_map.2 ⟨adjoinParam K u, (Subalgebra.mem_comap _ _ _).2 ?_, rfl⟩)))
      rw [hQu]
      exact Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩)
    obtain ⟨g, hg, hgf⟩ := Subalgebra.mem_map.1 (hle hf)
    rw [← Subtype.ext hgf]
    exact (Subalgebra.mem_comap _ _ _).1 hg

/-- **A reference chart for the push.** Let `C₁` be a monomial chart of `K` whose ring lies in
that of the regular local chart `C₃`, with the monomials of `C₁` monomials of `C₃`. Let
`Q : K(u) → Ω` fix `u`, keep `|·|` on the monomials of `C₃`, and map the ring of `C₃` into the
closed unit ball and its elements of absolute value less than `1` into the open one. If
`0 < |u| < 1` and `Q(K(u))` has local monomialization, there is a monomial chart `R₁` of `Q(K(u))`
whose ring contains the image of the ring of `C₃`, with the images of the monomials of `C₃` and
`u` monomials of `R₁`, with monomial denominators over `Q(A₁)[u]`, and dominating the pushed
chart of `C₁`. -/
theorem exists_pushRefChart {K : IntermediateField k (HahnSeries ℝ κ)} {C₁ C₃ : Chart k κ}
    {u : HahnSeries ℝ κ} {Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ}
    (hC₁ : IsMonomialChart K C₁) (hC₃ : IsRegularLocalChart K C₃)
    (h13 : (C₁.ring : Set (HahnSeries ℝ κ)) ⊆ C₃.ring)
    (h13m : ∀ f, IsMonomial C₁ f → IsMonomial C₃ f) (hQu : Q (adjoinParam K u) = u)
    (hiso : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring → IsMonomial C₃ f →
      absVal (Q f) = absVal (f : HahnSeries ℝ κ))
    (hcen : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring →
      absVal (Q f) ≤ 1 ∧ (absVal (f : HahnSeries ℝ κ) < 1 → absVal (Q f) < 1))
    (hu0 : u ≠ 0) (hu1 : absVal u < 1) (hLMQ : HasLM Q.fieldRange) :
    ∃ R₁ : Chart k κ, IsMonomialChart Q.fieldRange R₁ ∧
      (∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring →
        Q f ∈ R₁.ring ∧ (IsMonomial C₃ f → IsMonomial R₁ (Q f))) ∧
      IsMonomial R₁ u ∧
      HasMonomialDenominators R₁
        (Q '' {f | (f : HahnSeries ℝ κ) ∈ C₁.model ⊔ Algebra.adjoin k {u}}) ∧
      R₁.Dominates (pushChart Q hC₁.toIsRegularLocalChart) := by
  classical
  have hC₁R := hC₁.toIsRegularLocalChart
  have hv := absVal_push_of_mem_ring hC₁R h13 h13m hiso hcen
  have hK : ∀ {x : HahnSeries ℝ κ}, x ∈ C₃.ring → x ∈ adjoinTuple K ![u] := fun hx =>
    le_adjoinTuple K ![u] (hC₃.model.localRing_subset hx)
  -- the affine model `Q(A₁)[u]` of `Q(K(u))`
  set A := Algebra.adjoin k (((pushImageChart Q hC₁R).model : Set (HahnSeries ℝ κ)) ∪
    Set.range ![u])
  have hA : IsAffineModelIn Q.fieldRange A := by
    rw [fieldRange_eq_adjoinOne hQu, ← adjoinTuple_eq_adjoinOne]
    exact isAffineModelIn_adjoinTuple (isAffineModelIn_pushImageChart hC₁R hv) fun i => by
      simpa [Fin.fin_one_eq_zero i] using hu1.le
  -- the adapted elements: `u`, and `Q` of the generators of `A₃` and of the coordinates `z₃`
  obtain ⟨G, hG⟩ := hC₃.model.1
  set G₃ := G ∪ Finset.univ.image C₃.z
  have hG₃ : ∀ x ∈ G₃, x ∈ C₃.ring := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact mem_localRing_of_mem (hG ▸ Algebra.subset_adjoin hx)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hC₃.z_mem i
  let ι : HahnSeries ℝ κ → adjoinTuple K ![u] := fun x =>
    if h : x ∈ C₃.ring then ⟨x, hK h⟩ else 0
  have hι : ∀ x (hx : x ∈ C₃.ring), ι x = ⟨x, hK hx⟩ := fun x hx => dite_eq_left hx
  let Ψ : Finset (HahnSeries ℝ κ) := insert u ((G₃.filter (· ≠ 0)).image fun x => Q (ι x))
  have hΨ : ∀ ψ ∈ Ψ, ψ ∈ Q.fieldRange ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_insert.1 hψ with hψ | hψ
    · rw [hψ]
      exact ⟨AlgHom.mem_fieldRange.2 ⟨_, hQu⟩, hu0⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hψ
    obtain ⟨hx, hx0⟩ := Finset.mem_filter.1 hx
    refine ⟨AlgHom.mem_fieldRange.2 ⟨_, rfl⟩, (map_ne_zero Q).2 fun h => hx0 ?_⟩
    rw [hι x (hG₃ x hx)] at h
    exact congrArg Subtype.val h
  obtain ⟨R₁, hR₁, hAd, had⟩ := hLMQ A hA Ψ hΨ
  have hz := hR₁.z_ne_zero
  have hadx : ∀ x ∈ G₃, ∀ hx : x ∈ C₃.ring, x ≠ 0 → IsAdapted R₁ (Q ⟨x, hK hx⟩) := by
    intro x hx hxR hx0
    have h : IsAdapted R₁ (Q (ι x)) := had _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun x => Q (ι x)) (Finset.mem_filter.2 ⟨hx, hx0⟩)))
    rwa [hι x hxR] at h
  -- `Q` maps the model of `C₃` into the ring of `R₁`
  have hmod : ∀ x (hx : x ∈ C₃.model), Q ⟨x, hK (mem_localRing_of_mem hx)⟩ ∈ R₁.ring := by
    suffices h : C₃.model ≤ (R₁.ring.comap Q).map (adjoinTuple K ![u]).val from fun x hx => by
      obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 (h hx)
      exact hg
    rw [← hG]
    refine Algebra.adjoin_le fun x hx => ?_
    have hxR := hG₃ x (Finset.mem_union_left _ hx)
    refine Subalgebra.mem_map.2 ⟨⟨x, hK hxR⟩, ?_, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · show Q 0 ∈ R₁.ring
      simp
    exact (hadx x (Finset.mem_union_left _ hx) hxR hx0).2.1 (hcen ⟨x, hK hxR⟩ hxR).1
  -- `Q` maps the ring of `C₃` into the ring of `R₁`: the denominators are monomials of `C₃`
  have hring : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring → Q f ∈ R₁.ring := by
    intro f hf
    obtain ⟨a, ha, s, hs, hs1, hfe⟩ := hf
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
    have hsm : IsMonomial C₃ s := isMonomial_of_isUnitIn
      ⟨mem_localRing_of_mem hs, hs0, inv_mem_localRing (mem_localRing_of_mem hs) hs1⟩
    have hQs : absVal (Q ⟨s, hK (mem_localRing_of_mem hs)⟩) = 1 :=
      (hiso _ (mem_localRing_of_mem hs) hsm).trans hs1
    rw [show f = ⟨a, hK (mem_localRing_of_mem ha)⟩ / ⟨s, hK (mem_localRing_of_mem hs)⟩ from
      Subtype.ext (by rw [IntermediateField.coe_div]; exact hfe), map_div₀, div_eq_mul_inv]
    exact mul_mem (hmod a ha) (inv_mem_localRing (hmod s hs) hQs)
  -- `Q` maps the monomials of `C₃` to monomials of `R₁`
  have hmono : ∀ f : adjoinTuple K ![u], IsMonomial C₃ f → IsMonomial R₁ (Q f) := by
    rintro f ⟨e, ⟨he, he0, hei⟩, m, hfe⟩
    have heU : IsUnitIn R₁.ring (Q ⟨e, hK he⟩) := by
      refine ⟨hring _ he, (map_ne_zero Q).2 fun h => he0 (congrArg Subtype.val h), ?_⟩
      rw [← map_inv₀]
      exact hring _ (by rw [IntermediateField.coe_inv]; exact hei)
    rw [show f = ⟨e, hK he⟩ * ∏ i, ⟨C₃.z i, hK (hC₃.z_mem i)⟩ ^ m i from
      Subtype.ext (by push_cast; exact hfe), map_mul, map_prod]
    refine isMonomial_mul hz (isMonomial_of_isUnitIn heU) (isMonomial_prod hz _ fun i _ => ?_)
    rw [map_zpow₀]
    exact isMonomial_zpow hz (hadx _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))) (hC₃.z_mem i) (hC₃.z_ne_zero i)).1 (m i)
  have hCuz : ∀ j : Fin ((pushImageChart Q hC₁R).r + 1),
      (snocChart (pushImageChart Q hC₁R) u).z j ∈ R₁.ring ∧
        IsMonomial R₁ ((snocChart (pushImageChart Q hC₁R) u).z j) := by
    refine Fin.lastCases ?_ fun i => ?_
    · rw [snocChart_z_last]
      exact ⟨hAd.1 (Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩)),
        (had u (Finset.mem_insert_self _ _)).1⟩
    · rw [snocChart_z_castSucc]
      have hz₁ := le_adjoinTuple K ![u] (hC₁R.model.localRing_subset (hC₁R.z_mem i))
      exact ⟨hring ⟨_, hz₁⟩ (h13 (hC₁R.z_mem i)),
        hmono ⟨_, hz₁⟩ (h13m _ (isMonomial_z (C := C₁) i))⟩
  have hAC : A ≤ (pushChart Q hC₁R).model := by
    show A ≤ Algebra.adjoin k (((pushImageChart Q hC₁R).model : Set (HahnSeries ℝ κ)) ∪
      Set.range (snocChart (pushImageChart Q hC₁R) u).z)
    refine Algebra.adjoin_mono (Set.union_subset_union_right _ ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.last _, by simp [Fin.fin_one_eq_zero i, snocChart_z_last]⟩
  have hCuR : (pushChart Q hC₁R).model ≤ R₁.ring := by
    show Algebra.adjoin k (((pushImageChart Q hC₁R).model : Set (HahnSeries ℝ κ)) ∪
      Set.range (snocChart (pushImageChart Q hC₁R) u).z) ≤ R₁.ring
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hAd.1 (Algebra.subset_adjoin
      (Or.inl hx))) ?_)
    rintro _ ⟨j, rfl⟩
    exact (hCuz j).1
  refine ⟨R₁, hR₁, fun f hf => ⟨hring f hf, hmono f⟩, (had u (Finset.mem_insert_self _ _)).1,
    by rw [← coe_adjoin_pushImageChart_model hC₁R hQu]; exact hAd,
    ⟨localRing_le_localRing hCuR, fun f hf => ?_⟩, fun j => (hCuz j).2⟩
  obtain ⟨b, hb, hbm, hfb⟩ := hAd.2 f hf
  exact ⟨b, mem_localRing_of_mem (hAC hb), hbm, mem_localRing_of_mem (hAC hfb)⟩

end Singularity.Charts
