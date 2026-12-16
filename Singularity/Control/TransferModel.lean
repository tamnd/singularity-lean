/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ValueTransfer

/-!
# Transfer at the local rings of a model

This file proves Lemma 9.3.6 of Volume 10 of the handbook in the form of the book, for the local ring `R` of a point of a normal scheme of finite type over an F-finite field `k`.

Let `φ : R → R'` be a ring map to a Noetherian local ring `R'` with a log chart for `P'`, such that `V(φ(m) R') ⊆ V(P')` for every boundary section `m` of `R`, that is `P' ⊆ √(φ(m) R')` whenever `π R ⊆ √(m R)`. Then `Tc_{R'}(φ(J) R') ⊆ φ(Tc_R(J)) R'` for every ideal `J` of `R`. The monomials of a log chart of `R` are boundary sections, so this is `taylorCoeffIdeal_map_le`, with the lifting property of `R` (`hasLogLifting_comap`).

## Main results

* `taylorCoeffIdeal_map_le_of_finiteType`: Lemma 9.3.6, `Tc_{R'}(φ(J) R') ⊆ φ(Tc_R(J)) R'`.
* `seminormIdeal_taylorCoeffIdeal_map_le_of_finiteType`: Lemma 9.3.6, the inequality of values for a seminorm bounded by `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {p : ℕ} {W V : Scheme.{u}} {R' : Type u} [CommRing R'] [IsLocalRing R']
  [IsNoetherianRing R'] {P' : Ideal R'} {C' : LogChart R' P'} {s' : ℕ} {b' : Fin s' → R'}
  {τ' : R' →+* MvPowerSeries (C'.TaylorVars s') R'}

/-- Lemma 9.3.6 of Volume 10 of the handbook. Let `W` be a normal scheme of finite type over an F-finite field `k` of characteristic `p`, `g : W ⟶ V` a morphism, `π` an ideal sheaf on `V`, and `R` the local ring of `W` at `x`, with a log chart `C` for `π R`, lifts `b` of an absolute `p`-basis of the residue field and a log Taylor map `τ`. Let `φ : R → R'` be a ring map to a Noetherian local ring with a log chart `C'` for `P'` and a log Taylor map `τ'`, such that `P' ⊆ √(φ(m) R')` for every boundary section `m` of `R`. Then `Tc_{R'}(φ(J) R') ⊆ φ(Tc_R(J)) R'` for every ideal `J` of `R`. -/
theorem taylorCoeffIdeal_map_le_of_finiteType [Fact p.Prime]
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p)
    (h : W ⟶ Spec (.of k)) [LocallyOfFiniteType h] [QuasiCompact h]
    (hnormal : ∀ x : W, IsDomain (W.presheaf.stalk x) ∧ IsIntegrallyClosed (W.presheaf.stalk x))
    (g : W ⟶ V) (π : V.IdealSheafData) (x : W)
    (C : LogChart (W.presheaf.stalk x) (pullbackIdealAt g π x)) {s : ℕ}
    (b : Fin s → W.presheaf.stalk x)
    (hb : ∃ _ : ExpChar (ResidueField (W.presheaf.stalk x)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m)))
    {τ : W.presheaf.stalk x →+* MvPowerSeries (C.TaylorVars s) (W.presheaf.stalk x)}
    (hτ : IsLogTaylorMap C b τ) (hτ' : IsLogTaylorMap C' b' τ')
    (φ : W.presheaf.stalk x →+* R')
    (hφ : ∀ m, pullbackIdealAt g π x ≤ (Ideal.span {m}).radical →
      P' ≤ (Ideal.span {φ m}).radical)
    (J : Ideal (W.presheaf.stalk x)) :
    taylorCoeffIdeal τ' (J.map φ) ≤ (taylorCoeffIdeal τ J).map φ :=
  taylorCoeffIdeal_map_le (hasLogLifting_comap k hk h (fun y => (hnormal y).1) g π x C b hb)
    (natCast_eq_zero_stalk k h x) hτ hτ' φ (fun a => hφ _ (C.le_radical_span_mono a)) J

/-- Lemma 9.3.6 of Volume 10 of the handbook, the inequality of values: in the setting of `taylorCoeffIdeal_map_le_of_finiteType`, `|Tc_{R'}(φ(J) R')|_v ≤ |φ(Tc_R(J)) R'|_v` for every seminorm `v` on `R'` bounded by `1`. -/
theorem seminormIdeal_taylorCoeffIdeal_map_le_of_finiteType [Fact p.Prime]
    (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (h : W ⟶ Spec (.of k)) [LocallyOfFiniteType h] [QuasiCompact h]
    (hnormal : ∀ x : W, IsDomain (W.presheaf.stalk x) ∧ IsIntegrallyClosed (W.presheaf.stalk x))
    (g : W ⟶ V) (π : V.IdealSheafData) (x : W)
    (C : LogChart (W.presheaf.stalk x) (pullbackIdealAt g π x)) {s : ℕ}
    (b : Fin s → W.presheaf.stalk x)
    (hb : ∃ _ : ExpChar (ResidueField (W.presheaf.stalk x)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m)))
    {τ : W.presheaf.stalk x →+* MvPowerSeries (C.TaylorVars s) (W.presheaf.stalk x)}
    (hτ : IsLogTaylorMap C b τ) (hτ' : IsLogTaylorMap C' b' τ')
    (φ : W.presheaf.stalk x →+* R')
    (hφ : ∀ m, pullbackIdealAt g π x ≤ (Ideal.span {m}).radical →
      P' ≤ (Ideal.span {φ m}).radical)
    (J : Ideal (W.presheaf.stalk x)) {v : MulRingSeminorm R'} (hv : ∀ y, v y ≤ 1) :
    seminormIdeal v (taylorCoeffIdeal τ' (J.map φ)) ≤
      seminormIdeal v ((taylorCoeffIdeal τ J).map φ) :=
  seminormIdeal_mono hv
    (taylorCoeffIdeal_map_le_of_finiteType k hk h hnormal g π x C b hb hτ hτ' φ hφ J)

end Singularity
