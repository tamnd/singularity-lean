/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselFamily
import Singularity.Charts.Proof.Presentable

/-!
# Extension of points to a Hensel closure is a Henselian family

Let `E ≤ D ≤ Hens(E)` be subrings of `Ω`, with `D ≤ 𝒪` local and normal. A point `ρ` of `D` has a
chosen extension `hensExt ρ` to `Hens(E)`: a local contraction that agrees with `ρ` on `D` when
one exists, and the inclusion otherwise. At a local contraction `ρ` an extension exists, by the
specialization of the presentable elements over `D`, and it is unique, since two local
contractions of `Hens(E)` that agree on `E` are equal.

Every element `x` of `Hens(E)` is at distance `< 1` from an element of `D`, so the residue rings
of `D` and of `Hens(E)` for their open unit balls are isomorphic, which gives a residue map
`hensRes` from `Hens(E)` to the residue ring of `D`. The family `ρ ↦ hensExt ρ` is Henselian over
`hensRes` (`HenselFun.isHenselFamily_hensExt`): a presentation `x = q(Y)` of `x` over `D` is a
Hensel system with `hensExt ρ x = q^ρ(y)` at every solution `y` over `ρ`. Composed with a Henselian
family `T` of points of `D`, the extension of `T π` is a local contraction that extends `T π` at
every admissible `π` (`HenselFun.IsHenselFamily.hensExt_extends`).

This is part of block B4 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.HenselFun

variable {κ : Type u} [Field κ] {E D : Subring (HahnSeries ℝ κ)}

/-- The **extension** of a point `ρ` of `D` to a ring `H ≥ D`: a local contraction of `H` that
agrees with `ρ` on `D`, chosen when one exists, and the inclusion of `H` otherwise. -/
noncomputable def hensExt {H : Subring (HahnSeries ℝ κ)} (hDH : D ≤ H)
    (ρ : D →+* HahnSeries ℝ κ) : H →+* HahnSeries ℝ κ := by
  classical
  exact if h : ∃ σ : H →+* HahnSeries ℝ κ, IsLocalContraction σ ∧
      ∀ x : D, σ (Subring.inclusion hDH x) = ρ x then h.choose else H.subtype

/-- **Uniqueness.** For `E ≤ D ≤ Hens(E)`, every local contraction of `Hens(E)` that agrees with
`ρ` on `D` is the extension of `ρ`. -/
theorem hensExt_eq (hED : E ≤ D) (hDH : D ≤ hensClosure E) {ρ : D →+* HahnSeries ℝ κ}
    {σ : hensClosure E →+* HahnSeries ℝ κ} (hσ : IsLocalContraction σ)
    (hσρ : ∀ x : D, σ (Subring.inclusion hDH x) = ρ x) : hensExt hDH ρ = σ := by
  have h : ∃ σ' : hensClosure E →+* HahnSeries ℝ κ, IsLocalContraction σ' ∧
      ∀ x : D, σ' (Subring.inclusion hDH x) = ρ x := ⟨σ, hσ, hσρ⟩
  rw [hensExt, dite_eq_left h]
  exact ringHom_ext_hensClosure h.choose_spec.1 hσ fun x hx =>
    (h.choose_spec.2 ⟨x, hED hx⟩).trans (hσρ ⟨x, hED hx⟩).symm

section Local

variable (hED : E ≤ D) (hDH : D ≤ hensClosure E)
  (hD : D ≤ Valuation.integer (absVal (κ := κ)))
  (hloc : ∀ x ∈ D, absVal x = 1 → x⁻¹ ∈ D)

include hED hloc in
/-- For a local `D`, `Hens(E)` lies in the presentable elements over `D`. -/
theorem hensClosure_le_presentableSubring_of_le : hensClosure E ≤ presentableSubring hD :=
  (hensClosure_mono hED).trans (hensClosure_le_presentableSubring hD hloc)

include hED hD in
/-- For `E ≤ D ≤ 𝒪`, `Hens(E) ≤ 𝒪`. -/
theorem hensClosure_le_integer_of_le : hensClosure E ≤ Valuation.integer (absVal (κ := κ)) :=
  hensClosure_le_integer (hED.trans hD)

/-- The open unit ball of `D` is the trace of that of `Hens(E)`. -/
theorem comap_ballIdeal_inclusion :
    (ballIdeal (hensClosure_le_integer_of_le hED hD)).comap (Subring.inclusion hDH) =
      ballIdeal hD :=
  Ideal.ext fun _ => by simp only [Ideal.mem_comap, mem_ballIdeal, Subring.coe_inclusion]

include hDH in
/-- The map of residue rings for the open unit balls induced by the inclusion of `D` into
`Hens(E)`. -/
noncomputable def hensResMap :
    D ⧸ ballIdeal hD →+* hensClosure E ⧸ ballIdeal (hensClosure_le_integer_of_le hED hD) :=
  Ideal.quotientMap (ballIdeal (hensClosure_le_integer_of_le hED hD))
    (Subring.inclusion hDH) (comap_ballIdeal_inclusion hED hDH hD).ge

include hloc in
/-- The map of residue rings is bijective: the open unit ball of `D` is the trace of that of
`Hens(E)`, and every element of `Hens(E)` is at distance `< 1` from an element of `D`. -/
theorem hensResMap_bijective : Function.Bijective (hensResMap hED hDH hD) := by
  refine ⟨Ideal.quotientMap_injective' (comap_ballIdeal_inclusion hED hDH hD).le,
    fun y => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨S, hS⟩ := hensClosure_le_presentableSubring_of_le hED hD hloc x.2
  obtain ⟨b, hb, hxb⟩ := PresentedSystem.exists_sub_lt_of_presents hS
  refine ⟨Ideal.Quotient.mk _ ⟨b, hb⟩, ?_⟩
  rw [hensResMap, Ideal.quotientMap_mk, Ideal.Quotient.eq, mem_ballIdeal,
    AddSubgroupClass.coe_sub, Valuation.map_sub_swap]
  exact hxb

include hDH in
/-- The residue rings of `D` and `Hens(E)` for their open unit balls are isomorphic. -/
noncomputable def hensResEquiv :
    D ⧸ ballIdeal hD ≃+* hensClosure E ⧸ ballIdeal (hensClosure_le_integer_of_le hED hD) :=
  RingEquiv.ofBijective (hensResMap hED hDH hD) (hensResMap_bijective hED hDH hD hloc)

include hDH in
/-- The **residue map** of `Hens(E)` to the residue ring of `D` for its open unit ball. -/
noncomputable def hensRes : hensClosure E →+* D ⧸ ballIdeal hD :=
  (hensResEquiv hED hDH hD hloc).symm.toRingHom.comp (Ideal.Quotient.mk _)

/-- The residue isomorphism sends the class of `a ∈ D` to the class of `a` in `Hens(E)`. -/
theorem hensResEquiv_mk (a : D) :
    hensResEquiv hED hDH hD hloc (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (Subring.inclusion hDH a) := by
  rw [hensResEquiv, RingEquiv.ofBijective_apply, hensResMap, Ideal.quotientMap_mk]

variable {hED hDH hD hloc} in
/-- An element `a` of `D` whose class is the residue of `x ∈ Hens(E)` is at distance `< 1` from
`x`. -/
theorem absVal_sub_lt_of_hensRes {x : hensClosure E} {a : D}
    (h : Ideal.Quotient.mk (ballIdeal hD) a = hensRes hED hDH hD hloc x) :
    absVal ((x : HahnSeries ℝ κ) - (a : HahnSeries ℝ κ)) < 1 := by
  have h' := congrArg (hensResEquiv hED hDH hD hloc) h
  rw [hensResEquiv_mk, show hensRes hED hDH hD hloc x =
    (hensResEquiv hED hDH hD hloc).symm (Ideal.Quotient.mk _ x) from rfl,
    RingEquiv.apply_symm_apply] at h'
  have h'' : absVal ((a : HahnSeries ℝ κ) - (x : HahnSeries ℝ κ)) < 1 :=
    Ideal.Quotient.eq.1 h'
  rwa [Valuation.map_sub_swap] at h''

variable [IsIntegrallyClosed D]

/-- At a local contraction `ρ` of a local normal `D`, the extension of `ρ` to `Hens(E)` is the
specialization of the presentable elements over `D`, restricted to `Hens(E)`. -/
theorem hensExt_eq_specialize {ρ : D →+* HahnSeries ℝ κ} (hρ : IsLocalContraction ρ) :
    hensExt hDH ρ = (specialize (hB := hD) hρ).comp
      (Subring.inclusion (hensClosure_le_presentableSubring_of_le hED hD hloc)) := by
  have h := isLocalContraction_specialize (hB := hD) hρ
  exact hensExt_eq hED hDH ⟨fun x => h.1 _, fun x hx => h.2 _ hx⟩
    fun x => specialize_coe hρ x

include hED hD hloc in
/-- At a local contraction `ρ` of a local normal `D`, the extension of `ρ` to `Hens(E)` is a local
contraction. -/
theorem isLocalContraction_hensExt {ρ : D →+* HahnSeries ℝ κ} (hρ : IsLocalContraction ρ) :
    IsLocalContraction (hensExt hDH ρ) := by
  have h := isLocalContraction_specialize (hB := hD) hρ
  rw [hensExt_eq_specialize hED hDH hD hloc hρ]
  exact ⟨fun x => h.1 _, fun x hx => h.2 _ hx⟩

include hED hD hloc in
/-- At a local contraction `ρ` of a local normal `D`, the extension of `ρ` agrees with `ρ` on
`D`. -/
theorem hensExt_inclusion {ρ : D →+* HahnSeries ℝ κ} (hρ : IsLocalContraction ρ) (x : D) :
    hensExt hDH ρ (Subring.inclusion hDH x) = ρ x := by
  rw [hensExt_eq_specialize hED hDH hD hloc hρ]
  exact specialize_coe hρ x

/-- **Lemma H.** For `E ≤ D ≤ Hens(E)` with `D ≤ 𝒪` local and normal, the extension of points of
`D` to `Hens(E)` is a Henselian family over the residue map `hensRes`, for the open unit balls of
`D` and of `Hens(E)`. -/
theorem isHenselFamily_hensExt :
    IsHenselFamily (ballIdeal hD) (ballIdeal (hensClosure_le_integer_of_le hED hD))
      (fun ρ => hensExt hDH ρ) (hensRes hED hDH hD hloc) := by
  refine ⟨fun x a h => ?_, fun x hx => ?_⟩
  · have hxa := absVal_sub_lt_of_hensRes h
    obtain ⟨S, q, hq⟩ :=
      mem_presentableSubring.1 (hensClosure_le_presentableSubring_of_le hED hD hloc x.2)
    refine ⟨S.sys, q, ?_, fun ρ hρ y hy => ?_⟩
    · have hb := S.absVal_sub_aeval_lt q
      rw [hq] at hb
      show absVal (((aeval S.sys.y₀ q : D) : HahnSeries ℝ κ) - (a : HahnSeries ℝ κ)) < 1
      rw [show ((aeval S.sys.y₀ q : D) : HahnSeries ℝ κ) - (a : HahnSeries ℝ κ) =
          (((aeval S.sys.y₀ q : D) : HahnSeries ℝ κ) - (x : HahnSeries ℝ κ)) +
            ((x : HahnSeries ℝ κ) - (a : HahnSeries ℝ κ)) by ring]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hxa)
      rwa [Valuation.map_sub_swap]
    · have hρ' := (isAdmissiblePoint_ballIdeal_iff (hB := hD)).1 hρ
      beta_reduce
      rw [hensExt_eq_specialize hED hDH hD hloc hρ', RingHom.comp_apply]
      exact specialize_eq hρ' S q hq hy
  · show (hensResEquiv hED hDH hD hloc).symm (Ideal.Quotient.mk _ x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]

include hED hloc in
/-- **The stage point is a ring hom at every admissible point.** This is the clause "the stage
point is a ring hom at every admissible `π`" of item O-a of block B4.5c (FLAG 1). For a Henselian
family `T` of points of `D` over `(A, I)`, at every admissible `π` the extension of `T π` to
`Hens(E)` is a local contraction that agrees with `T π` on `D`. So it is the genuine extension of
`T π`, never the junk branch (the inclusion of `Hens(E)`). -/
theorem IsHenselFamily.hensExt_extends {A : Type u} [CommRing A] {I : Ideal A}
    {T : (A →+* HahnSeries ℝ κ) → (D →+* HahnSeries ℝ κ)} {τ : D →+* A ⧸ I}
    (hT : IsHenselFamily I (ballIdeal hD) T τ) {π : A →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint I π) :
    IsLocalContraction (hensExt hDH (T π)) ∧
      ∀ x : D, hensExt hDH (T π) (Subring.inclusion hDH x) = T π x := by
  have hρ := (isAdmissiblePoint_ballIdeal_iff (hB := hD)).1 (hT.isAdmissiblePoint hπ)
  exact ⟨isLocalContraction_hensExt hED hDH hD hloc hρ, hensExt_inclusion hED hDH hD hloc hρ⟩

/-- The extension to `Hens(E)` of a Henselian family of points of `D` is a Henselian family, over
the residue map induced by `hensRes`, by Lemma H and composition. -/
theorem IsHenselFamily.comp_hensExt {A : Type u} [CommRing A] {I : Ideal A}
    {T : (A →+* HahnSeries ℝ κ) → (D →+* HahnSeries ℝ κ)} {τ : D →+* A ⧸ I}
    (hT : IsHenselFamily I (ballIdeal hD) T τ) :
    IsHenselFamily I (ballIdeal (hensClosure_le_integer_of_le hED hD))
      (fun π => hensExt hDH (T π))
      ((Ideal.Quotient.lift _ τ hT.2).comp (hensRes hED hDH hD hloc)) :=
  hT.comp (isHenselFamily_hensExt hED hDH hD hloc)

end Local

end Singularity.Charts.HenselFun
