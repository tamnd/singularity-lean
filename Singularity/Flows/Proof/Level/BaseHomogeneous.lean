/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.BaseTranslate
import Singularity.Flows.Proof.Level.Isometric.Embed
import Singularity.Flows.Proof.Level.Isometric.TowerMap

/-!
# Homogeneity of the base factor

This file is step H2 of the homogeneity of the base factor, item F23 of the plan for Statement F
(issue #1434). Step H1 (`Level/BaseTranslate.lean`) translates the Taylor map `tay'` of the base
field `K'` of level data by a point `a` of the open unit polydisc of a big extension `E`, and
shows that its value `θ_a` at `a` is isometric and fixes `P₀`. Here `θ_a` extends to an isometric
automorphism `g` of `E`, and `(g, X + a)` conjugates the factorisation `β` of the base map to
itself. So `β` is homogeneous at every point of the open unit polydisc (Theorem H).

## Main results

* `Singularity.Hull.BigIsometricExtension.exists_algEquiv_of_subfield`: an isometric ring map on
  a subfield of `P` over `k`, with fewer elements than the residue field of `E`, extends to an
  isometric `k`-automorphism of `E`.
* `Singularity.Model.LevelData.exists_algEquiv_translateAt`: `θ_a` extends to an isometric
  `k`-automorphism of `E`.
* `Singularity.Model.LevelData.isHomogeneousEverywhere_β`: Theorem H, the factorisation `β` of
  the base map is homogeneous everywhere, with no families.

## Proof

Let `F` be the subfield and `ψ` the ring map. The image of `F` in `E` is an intermediate field of
transcendence degree at most `#F` over `k`, which is less than the residue transcendence degree
`#res(E)` of `E`. The map `ψ` on the image is isometric and `k`-linear, so it extends to an
isometric `k`-automorphism of `E` (`Singularity.LargeField.exists_algEquiv_of_trdeg_lt` with
source and target `E`). For `θ_a`, the field `K'` lies in the small field `KK`, contains `k`
through `P₀`, and `θ_a` fixes `P₀`. For Theorem H, take `τ = X + a`: the translate of `β_m =
tay'(η(t_m))` by `a` is `g(β_m)` by H1, and the clauses on families are empty.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Cardinal

universe u

namespace Singularity

namespace Hull

variable {k P : Type u} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0}

/-- **Isometric maps of small subfields extend to automorphisms.** Let `k` have characteristic
`p`, let `E` be a big isometric extension of `(P, w)`, and let `F` be a subfield of `P` containing
`k` with fewer elements than the residue field of `E`. Then every isometric ring map `ψ : F → E`
that is the identity on `k` extends to an isometric `k`-automorphism `g` of `E`: `g(i(x)) = ψ(x)`
for `x ∈ F`.

Not vacuous: for `ψ` the embedding `i` on `F`, the identity of `E` is such a `g`. -/
theorem BigIsometricExtension.exists_algEquiv_of_subfield (p : ℕ) [Fact p.Prime] [CharP P p]
    (E : BigIsometricExtension k w) {F : Subfield P} (hk : ∀ c : k, algebraMap k P c ∈ F)
    (hF : #F < #(LargeField.ResidueField E.val)) (ψ : F →+* E.Q) (hψ : ∀ x, E.val (ψ x) = w x)
    (hψk : ∀ c : k, ψ ⟨algebraMap k P c, hk c⟩ = algebraMap k E.Q c) :
    ∃ g : E.Q ≃ₐ[k] E.Q, (∀ x, E.val (g x) = E.val x) ∧ ∀ x : F, g (E.i x) = ψ x := by
  let _ : Algebra k F := ((algebraMap k P).codRestrict F hk).toAlgebra
  let φ : F →ₐ[k] E.Q :=
    { toRingHom := (E.i : P →+* E.Q).comp F.subtype
      commutes' := fun c => E.i.commutes c }
  let ψ' : F →ₐ[k] E.Q :=
    { toRingHom := ψ
      commutes' := fun c => hψk c }
  have : CharP E.Q p := charP_of_injective_ringHom (E.i : P →+* E.Q).injective p
  let e : F ≃ₐ[k] φ.fieldRange := AlgHom.equivFieldRange φ
  have hkF : #k < #(LargeField.ResidueField E.val) :=
    (mk_le_of_injective (algebraMap k F).injective).trans_lt hF
  have hM : Algebra.trdeg k φ.fieldRange <
      Algebra.trdeg (LargeField.resBase E.val k) (LargeField.ResidueField E.val) := by
    rw [LargeField.trdeg_resBase_eq_cardinalMk E.isLarge hkF]
    refine (LargeField.trdeg_le_cardinalMk' k φ.fieldRange).trans_lt ?_
    rw [← mk_congr e.toEquiv]
    exact hF
  let σ : φ.fieldRange →ₐ[k] E.Q := ψ'.comp e.symm.toAlgHom
  have hσe : ∀ x : F, σ (e x) = ψ x := fun x => by
    show ψ' (e.symm (e x)) = ψ x
    rw [e.symm_apply_apply]
    rfl
  have hσ : ∀ y, E.val (σ y) = E.val (y : E.Q) := fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hσe, hψ, AlgHom.equivFieldRange_apply_coe]
    exact (E.val_i x).symm
  obtain ⟨g, hg, hgM⟩ := LargeField.exists_algEquiv_of_trdeg_lt E.isLarge E.isLarge p rfl hM σ hσ
  refine ⟨g, hg, fun x => ?_⟩
  have h := hgM (e x)
  rw [hσe, AlgHom.equivFieldRange_apply_coe] at h
  exact h

end Hull

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ) (E : BigIsometricExtension k w) {a : Fin j → E.Q}

/-- A subfield of the field `KK` of the hull setting has fewer elements than the residue field of
every big extension. -/
theorem cardinalMk_lt_of_le_KK {F : Subfield P} (hF : F ≤ Y.T.KK) :
    #F < #(LargeField.ResidueField E.val) :=
  (mk_le_mk_of_subset (show (F : Set P) ⊆ Y.T.KK from hF)).trans_lt
    (Y.T.isSmallSet.1.trans_le (cardinalMk_residueField_le (φ := (E.i : P →+* E.Q)) E.val_i))

/-- **The automorphism of a translation.** The value `θ_a` of the Taylor map `tay'` at a point
`a` of the open unit polydisc of `E` extends to an isometric `k`-automorphism `g` of `E`:
`g(i(x)) = θ_a(x)` for `x ∈ K'`.

Not vacuous: at `a = 0`, `θ_a` is the embedding `i` and the identity of `E` is such a `g`. -/
theorem exists_algEquiv_translateAt [Fact p.Prime] [CharP P p] (ha : InOpenUnitPolydisc E.val a) :
    ∃ g : E.Q ≃ₐ[k] E.Q, (∀ x, E.val (g x) = E.val x) ∧
      ∀ x : Y.T.K', g (E.i x) = Y.translateAt E ha x := by
  have hk : ∀ c : k, algebraMap k P c ∈ Y.T.K' := fun c => Y.T.P₀_le (Y.T.algebraMap_mem c)
  exact E.exists_algEquiv_of_subfield p hk (Y.cardinalMk_lt_of_le_KK E Y.T.K'_le)
    (Y.translateAt E ha) (Y.valuation_translateAt E ha) fun c =>
      (Y.translateAt_of_mem_P₀ E ha (Y.T.algebraMap_mem c)).trans (E.i.commutes c)

/-- **Theorem H.** The factorisation `β` of the base map is homogeneous everywhere, with no
families: over every big extension `E`, every point `a` of the open unit polydisc is the centre
of the translation `X + a`, which with an isometric automorphism of `E` conjugates `β` to itself.
The automorphism is the one of `exists_algEquiv_translateAt`, and the conjugation is H1's
description of the translated Taylor map (`translateTay'_eq_map`). -/
theorem isHomogeneousEverywhere_β [Fact p.Prime] [CharP P p] :
    PowerSeriesModel.IsHomogeneousEverywhere k w Y.β ∅ := by
  intro E a ha
  obtain ⟨g, hg, hgi⟩ := Y.exists_algEquiv_translateAt E ha
  refine ⟨(g : E.Q ≃+* E.Q), pointShift a, fun m => ?_, hg,
    isUnitPolydiscAutomorphism_pointShift ha, fun m => ?_, by simp, by simp⟩
  · simp [pointShift]
  · dsimp only
    rw [Y.β_eq m (Y.map_t_mem_K' m)]
    change Y.translateTay' E ha ⟨_, Y.map_t_mem_K' m⟩ = _
    rw [Y.translateTay'_eq_map E ha (g := (g : E.Q →+* E.Q)) hgi]
    rfl

end LevelData

end Model

end Singularity
