/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.RecentreTranslate

/-!
# Chain rules for recentred series

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. A leaf disc at a point `c` of the open unit disc uses the recentred
series `H(c + T) - H(c)` (`Singularity.Polydisc.recentreTail`) and the translates
`F_m(x + X) - F_m(x)` (`Singularity.Polydisc.shiftTail`). To pass leaf discs through compositions,
recentring and translating must commute with substitution. Writing `f_c` for `f(c + T) - f(c)` and
`F_x` for `F(x + X) - F(x)`, this file proves `(Z(u))_c = Z_(u(c))(u_c)`, `(A(B))_c = A_(B(c))(B_c)`
and `(Z(S))_x = Z_(S(x))(S_x)`.

## Main results

* `Singularity.Polydisc.recentreTail_subst`: one variable into many, `(Z(u))_c = Z_(u(c))(u_c)`.
* `Singularity.Polydisc.recentreTail_powerSeriesSubst`: one variable into one variable,
  `(A(B))_c = A_(B(c))(B_c)`.
* `Singularity.Polydisc.shiftTail_subst`: families, `(Z(S))_x = Z_(S(x))(S_x)`.

## Proof

Over a perfect field of characteristic `p`, `H(c + T) - H(c)` is the translate of `H` at the value
at `c` without its constant term (`Singularity.Polydisc.recentre_eq_translate`), and
`F(x + X) - F(x)` is the same for the value at `x` (`Singularity.Polydisc.comp_pointShift_eq_translate`).
The value at `z` after substituting `G` is the value at `G(z)`
(`Singularity.Model.valueAt_subst`), so the chain rule for translates
(`Singularity.Polydisc.translateFamily_substBounded`) gives all three identities.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section RecentreChain

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- Substituting integral series without constant terms keeps integral coefficients. -/
theorem hasIntegralCoeffs_subst {σ τ : Type*} [Finite σ] {G : σ → MvPowerSeries τ P}
    (hG : ∀ m, HasIntegralCoeffs w (G m) ∧ constantCoeff (G m) = 0) {f : MvPowerSeries σ P}
    (hf : HasIntegralCoeffs w f) : HasIntegralCoeffs w (subst G f) :=
  (unitNorm_subst_le hG hf.isUnitBounded).1.hasIntegralCoeffs
    ((unitNorm_subst_le hG hf.isUnitBounded).2.trans hf.unitNorm_le_one)

/-- The values at `z` after substituting `G` are the values at the point `G(z)`. -/
theorem valueRingHom_comp_substBounded (hsc : IsSphericallyComplete w) {σ τ : Type*} [Fintype σ]
    [Fintype τ] {G : σ → MvPowerSeries τ P}
    (hG : ∀ m, HasIntegralCoeffs w (G m) ∧ constantCoeff (G m) = 0) {z : τ → P}
    (hz : InOpenUnitPolydisc w z) :
    (valueRingHom hsc (unitBoundedSubring τ w).subtype (fun b => b.2) hz).comp
        (substBounded G hG) =
      valueRingHom hsc (unitBoundedSubring σ w).subtype (fun b => b.2)
        (Model.inOpenUnitPolydisc_valueAt_of_constantCoeff hsc (fun m => (hG m).1)
          (fun m => (hG m).2) hz) := by
  ext f
  exact (congrArg (valueAt w z) (coe_substBounded G hG f)).trans
    (Model.valueAt_subst hsc (fun m => (hG m).1) (fun m => (hG m).2) f.2 hz)

/-- For integral series in one variable, the translates at the value at `c` are the recentred
series `H(c + T) - H(c)`. -/
theorem translateFamily_eq_recentreTail (hsc : IsSphericallyComplete w) {ι : Type*}
    (g : ι → unitBoundedSubring Unit w) (hg : ∀ i, HasIntegralCoeffs w (g i).1) {c : P}
    (hc : w c < 1) (i : ι) :
    translateFamily (valueRingHom hsc (unitBoundedSubring Unit w).subtype (fun b => b.2)
      (z := fun _ : Unit => c) fun _ => hc) g i = recentreTail w c (g i).1 := by
  rw [translateFamily, recentreTail, constantCoeff_recentre hsc (hg i) hc,
    recentre_eq_translate hsc (hg i) hc]
  rfl

variable {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p]

include p

/-- In characteristic `p` over a perfect field, the translates `F_m(x + X) - F_m(x)` are the
translates at the value at `x`. -/
theorem shiftTail_eq_translateFamily (hsc : IsSphericallyComplete w) {j : ℕ} {x : Fin j → P}
    (hx : InOpenUnitPolydisc w x) {ι : Type*} (g : ι → unitBoundedSubring (Fin j) w) (m : ι) :
    shiftTail w x (fun m => (g m).1) m =
      translateFamily (valueRingHom hsc (unitBoundedSubring (Fin j) w).subtype (fun b => b.2) hx)
        g m := by
  rw [shiftTail, translateFamily, comp_pointShift_eq_translate hsc (p := p) hx]
  rfl

/-- **Chain rule, one variable into many.** For a family `u` of integral series in one variable
without constant terms, integral `Z_m` and `|c| < 1`, recentring `Z_m(u)` at `c` gives the
translate of `Z_m` at the point `u(c)` with the recentred `u` substituted. -/
theorem recentreTail_subst (hsc : IsSphericallyComplete w) {j : ℕ} {ι : Type*}
    {u : Fin j → PowerSeries P} (hu : ∀ i, HasIntegralCoeffs w (u i) ∧ constantCoeff (u i) = 0)
    {Z : ι → MvPowerSeries (Fin j) P} (hZ : ∀ m, HasIntegralCoeffs w (Z m)) {c : P}
    (hc : w c < 1) (m : ι) :
    recentreTail w c (subst u (Z m)) =
      subst (fun i => recentreTail w c (u i))
        (shiftTail w (fun i => valueAt w (fun _ : Unit => c) (u i)) Z m) := by
  set ψ := valueRingHom hsc (unitBoundedSubring Unit w).subtype (fun b => b.2)
    (z := fun _ : Unit => c) fun _ => hc
  set g : ι → unitBoundedSubring (Fin j) w := fun m => ⟨Z m, (hZ m).isUnitBounded⟩
  have hL : recentreTail w c (subst u (Z m)) =
      translateFamily ψ (fun m => substBounded u hu (g m)) m := by
    rw [translateFamily_eq_recentreTail hsc _
      (fun m => by rw [coe_substBounded]; exact hasIntegralCoeffs_subst hu (hZ m)) hc,
      coe_substBounded]
  have hfam : (translateFamily ψ fun i => substBounded u hu ⟨X i, Singularity.isUnitBounded_X i⟩) =
      fun i => recentreTail w c (u i) := funext fun i => by
    rw [translateFamily_eq_recentreTail hsc _
      (fun i => by rw [substBounded_X]; exact (hu i).1) hc, substBounded_X]
  rw [hL, translateFamily_substBounded (p := p), hfam,
    valueRingHom_comp_substBounded hsc hu (fun _ => hc),
    ← shiftTail_eq_translateFamily hsc (p := p)]

/-- **Chain rule, one variable into one variable.** For `B` integral without constant term, `A`
integral and `|c| < 1`, recentring `A(B)` at `c` gives `A` recentred at `B(c)` with `B` recentred
at `c` substituted. -/
theorem recentreTail_powerSeriesSubst (hsc : IsSphericallyComplete w) {B : PowerSeries P}
    (hB : HasIntegralCoeffs w B ∧ constantCoeff B = 0) {A : PowerSeries P}
    (hA : HasIntegralCoeffs w A) {c : P} (hc : w c < 1) :
    recentreTail w c (PowerSeries.subst B A) =
      PowerSeries.subst (recentreTail w c B)
        (recentreTail w (valueAt w (fun _ : Unit => c) B) A) := by
  set ψ := valueRingHom hsc (unitBoundedSubring Unit w).subtype (fun b => b.2)
    (z := fun _ : Unit => c) fun _ => hc
  have hb : w (valueAt w (fun _ : Unit => c) B) < 1 :=
    Model.inOpenUnitPolydisc_valueAt_of_constantCoeff hsc (r := fun _ : Unit => B)
      (fun _ => hB.1) (fun _ => hB.2) (fun _ => hc) ()
  set g : Unit → unitBoundedSubring Unit w := fun _ => ⟨A, hA.isUnitBounded⟩
  have hL : recentreTail w c (PowerSeries.subst B A) =
      translateFamily ψ (fun m => substBounded (fun _ : Unit => B) (fun _ => hB) (g m)) () := by
    rw [translateFamily_eq_recentreTail hsc _
      (fun m => by rw [coe_substBounded]; exact hasIntegralCoeffs_subst (fun _ => hB) hA) hc,
      coe_substBounded]
    rfl
  have hfam : (translateFamily ψ fun i =>
      substBounded (fun _ : Unit => B) (fun _ => hB) ⟨X i, Singularity.isUnitBounded_X i⟩) =
      fun _ => recentreTail w c B := funext fun i => by
    rw [translateFamily_eq_recentreTail hsc _
      (fun i => by rw [substBounded_X]; exact hB.1) hc, substBounded_X]
  rw [hL, translateFamily_substBounded (p := p), hfam,
    valueRingHom_comp_substBounded hsc (fun _ => hB) (fun _ => hc),
    translateFamily_eq_recentreTail hsc g (fun _ => hA) hb]
  rfl

/-- **Chain rule for families.** For a family `S` of integral series without constant terms, a
bounded family `Z` and a point `x` of the open unit polydisc, the translates of `Z(S)` at `x` are
the translates of `Z` at the point `S(x)` with the translates of `S` at `x` substituted. -/
theorem shiftTail_subst (hsc : IsSphericallyComplete w) {j : ℕ} {ι : Type*} {x : Fin j → P}
    (hx : InOpenUnitPolydisc w x) {S : Fin j → MvPowerSeries (Fin j) P}
    (hS : ∀ i, HasIntegralCoeffs w (S i) ∧ constantCoeff (S i) = 0)
    {Z : ι → MvPowerSeries (Fin j) P} (hZ : ∀ m, IsUnitBounded w (Z m)) (m : ι) :
    shiftTail w x (fun m => subst S (Z m)) m =
      subst (shiftTail w x S) (shiftTail w (fun i => valueAt w x (S i)) Z m) := by
  set g : ι → unitBoundedSubring (Fin j) w := fun m => ⟨Z m, hZ m⟩
  have hL : shiftTail w x (fun m => subst S (Z m)) m =
      translateFamily (valueRingHom hsc (unitBoundedSubring (Fin j) w).subtype (fun b => b.2) hx)
        (fun m => substBounded S hS (g m)) m :=
    (congrArg (shiftTail w x · m) (funext fun m => (coe_substBounded S hS (g m)).symm)).trans
      (shiftTail_eq_translateFamily hsc (p := p) hx _ m)
  have hfam : (translateFamily
      (valueRingHom hsc (unitBoundedSubring (Fin j) w).subtype (fun b => b.2) hx)
      fun i => substBounded S hS ⟨X i, Singularity.isUnitBounded_X i⟩) = shiftTail w x S :=
    funext fun i => (shiftTail_eq_translateFamily hsc (p := p) hx _ i).symm.trans
      (congrArg (shiftTail w x · i) (funext fun i => substBounded_X S hS i))
  rw [hL, translateFamily_substBounded (p := p), hfam,
    valueRingHom_comp_substBounded hsc hS hx, ← shiftTail_eq_translateFamily hsc (p := p)]

end RecentreChain

end Polydisc

end Singularity
