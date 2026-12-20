/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.BaseHomogeneous

/-!
# The generic embedding is conjugate to the embedding of the model

This file is part of item F26 of the plan for Statement F (issue #1434). A level tower `L` of a
model over `η : K → P`, in a big isometric extension `E` of `(P, w)`, comes with a second isometric
embedding `η' : K → E`, the generic embedding, with values in the small field `KK`. Here an
isometric `k`-automorphism of `E` moves the embedding `i ∘ η` of `K` onto `η'`.

## Main definitions

* `Singularity.Model.TaylorDataPointConjugate`: for every level tower with Taylor data there is an
  isometric `k`-automorphism `g` of `E` with `g(i(η(h))) = η'(h)` for every `h ∈ K`.

## Main results

* `Singularity.Model.LevelTower.cardinalMk_lt_residueField`: `K` has fewer elements than the
  residue field of `E`.
* `Singularity.Model.LevelTower.exists_algEquiv_apply_eq`: the automorphism `g` exists for every
  level tower; Taylor data are not used.
* `Singularity.Model.taylorDataPointConjugate`: the step holds.

## Proof

The image `F = η(K)` is a subfield of `P` containing the image of `k`, and `η` is an isomorphism of
`K` onto `F`. Since `η'` maps `K` injectively into the small field `KK`, `F` has fewer elements
than the residue field of `E`. The ring map `ψ : F → E` with `ψ(η(h)) = η'(h)` is isometric,
because `|η'(h)| = |η(h)|`, and it is the identity on `k`, because `η` and `η'` are `k`-linear. So
`ψ` extends to an isometric `k`-automorphism of `E`
(`Singularity.Hull.BigIsometricExtension.exists_algEquiv_of_subfield`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity

namespace Model

open Hull

variable (k : Type u) [Field k] (p : ℕ)

/-- **The embedding of the model is conjugate to the generic embedding** (step of item F26). For
every level tower `L` with Taylor data in a big extension `E`, some isometric `k`-automorphism of
`E` carries the embedding `i ∘ η` of `K` to the generic embedding `η'` of `L`. -/
def TaylorDataPointConjugate : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    ∀ (E : BigIsometricExtension k w) [ExpChar E.Q p] (L : LevelTower S hj W E), L.TaylorData →
      ∃ g : E.Q ≃ₐ[k] E.Q, (∀ x, E.val (g x) = E.val x) ∧ ∀ h, g (E.i (η h)) = L.η' h

namespace LevelTower

variable {k p} {K P : Type u} [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p]

/-- The field `K` has fewer elements than the residue field of `E`, since the generic embedding
`η'` maps it injectively into the small field `KK`. -/
theorem cardinalMk_lt_residueField (L : LevelTower S hj W E) :
    #K < #(LargeField.ResidueField E.val) :=
  (mk_le_of_injective (f := fun h => (⟨L.η' h, L.map_mem_KK h⟩ : L.KK)) fun _ _ hab =>
    L.η'.injective (congrArg Subtype.val hab)).trans_lt L.isSmallSet.1

/-- **The generic embedding is a conjugate of `i ∘ η`.** For a level tower `L` in the big extension
`E`, some isometric `k`-automorphism `g` of `E` satisfies `g(i(η(h))) = η'(h)` for every `h ∈ K`. -/
theorem exists_algEquiv_apply_eq [CharP K p] (L : LevelTower S hj W E) :
    ∃ g : E.Q ≃ₐ[k] E.Q, (∀ x, E.val (g x) = E.val x) ∧ ∀ h, g (E.i (η h)) = L.η' h := by
  have : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one E.Q p).resolve_right (CharP.char_ne_one (R := K) p)⟩
  have : CharP P p := charP_of_injective_ringHom (η : K →+* P).injective p
  let F : Subfield P := (η : K →+* P).fieldRange
  let c : K →+* F := (η : K →+* P).codRestrict F fun h => RingHom.mem_fieldRange.2 ⟨h, rfl⟩
  have hc : Function.Surjective c := fun x => by
    obtain ⟨h, hh⟩ := RingHom.mem_fieldRange.1 x.2
    exact ⟨h, Subtype.ext hh⟩
  let e : K ≃+* F := RingEquiv.ofBijective c ⟨c.injective, hc⟩
  let ψ : F →+* E.Q := (L.η' : K →+* E.Q).comp (e.symm : F →+* K)
  have hψ : ∀ h, ψ (e h) = L.η' h := fun h => by
    show L.η' (e.symm (e h)) = L.η' h
    rw [e.symm_apply_apply]
  have hk : ∀ a : k, algebraMap k P a ∈ F := fun a =>
    RingHom.mem_fieldRange.2 ⟨algebraMap k K a, η.commutes a⟩
  have hψk : ∀ a : k, ψ ⟨algebraMap k P a, hk a⟩ = algebraMap k E.Q a := fun a => by
    rw [show (⟨algebraMap k P a, hk a⟩ : F) = e (algebraMap k K a) from
      Subtype.ext (η.commutes a).symm, hψ, L.η'.commutes]
  obtain ⟨g, hg, hgF⟩ := E.exists_algEquiv_of_subfield p hk
    ((mk_congr e.toEquiv).symm.trans_lt L.cardinalMk_lt_residueField) ψ
    (fun x => by
      obtain ⟨h, rfl⟩ := e.surjective x
      rw [hψ]
      exact L.valuation_η' h) hψk
  exact ⟨g, hg, fun h => (hgF (e h)).trans (hψ h)⟩

end LevelTower

/-- **The step `TaylorDataPointConjugate` holds**: it is
`Singularity.Model.LevelTower.exists_algEquiv_apply_eq` for the level tower, and the Taylor data
are not used. -/
theorem taylorDataPointConjugate : TaylorDataPointConjugate k p := by
  intro K _ _ _ v n t s j hj P _ _ w η κ S W β _ E _ L _
  exact L.exists_algEquiv_apply_eq

end Model

end Singularity
