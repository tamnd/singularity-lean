/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.Transitivity

/-!
# The Gauss point as a point of the link

This file states the facts about the Gauss point `η_I(w)` of Section 9.2 of Volume 10 of the handbook that the patching system of a frame (Section 11.3) uses, as one named input, `GaussPointOnLink p π`. Its fields are Propositions 9.2.2(3), 9.2.2(4), 9.2.4 (through the independence of choices, Proposition 9.2.2(2)) and 9.2.5(5), each stated as in the book, so that each one can be proved on its own.

The file `Singularity.Control.GaussPoint` proves Proposition 9.2.2(1) and (4) for one log Taylor map, and `controls_iff_gaussIdealValue` is Proposition 9.2.4 for one log Taylor map. What is missing is that the Gauss point does not depend on the choices (Proposition 9.2.2(2)) and that it is a point of the link `L(X, π)` (Proposition 9.2.2(3)). These rest on Lemma 9.1.6(1) and Lemma 9.1.8, which are not proved here.

## Main definitions

* `GaussPointOnLink p π`: the Gauss point `η_I(w) ∈ L(X, π)` of a good admissible ideal `I` at `w ∈ L(X, π)`, with Propositions 9.2.2(3), 9.2.2(4), 9.2.4 and 9.2.5(5), as a named input. It is not proved here.

## Main results

* `GaussPointOnLink.idealNorm_eq_of_isGoodAt`: `|I|_η = |I|_w` for a good admissible `I`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- The Gauss point of Section 9.2 of Volume 10 of the handbook, as a named input for the pair `(X, π)`: for an admissible ideal sheaf `I` that is good at a point `w` of the link `L(X, π)`, a point `η_I(w)` of `L(X, π)` with the properties of Propositions 9.2.2(3), 9.2.2(4), 9.2.4 and 9.2.5(5). The point does not depend on any choices, which is Proposition 9.2.2(2). The book proves these from Lemma 9.1.6(1), Lemma 9.1.8 and the computation of Taylor coefficients of boundary sections. They are not proved here. -/
structure GaussPointOnLink (p : ℕ) (π : X.IdealSheafData) where
  /-- Definition 9.2.1 and Proposition 9.2.2(3): the Gauss point `η_I(w)`, a point of `L(X, π)`. It is defined when the centre of `w` on `X_I` is log regular, that is when `I` is good at `w` (Proposition 9.2.5(4)). -/
  point (I : X.IdealSheafData) (w : LinkPoint X π) : IsAdmissible π I →
    IsGoodAt p π I w.toBethPoint → LinkPoint X π
  /-- Proposition 9.2.2(3): `|m|_η = |m|_w` for a boundary section `m`. Here `m` is a global section of `X` with `V(m) ⊆ V(π)`. -/
  idealNorm_boundarySection (I : X.IdealSheafData) (w : LinkPoint X π)
    (hI : IsAdmissible π I) (hw : IsGoodAt p π I w.toBethPoint) (m : Γ(X, ⊤))
    (hm : IsAdmissible π (Scheme.IdealSheafData.ofIdealTop (Ideal.span {m}))) :
    (point I w hI hw).idealNorm (Scheme.IdealSheafData.ofIdealTop (Ideal.span {m})) =
      w.idealNorm (Scheme.IdealSheafData.ofIdealTop (Ideal.span {m}))
  /-- Proposition 9.2.2(4): `|J|_w ≤ |Tc(J)|_w = |J|_η` for every ideal sheaf `J`. -/
  idealNorm_le (I : X.IdealSheafData) (w : LinkPoint X π) (hI : IsAdmissible π I)
    (hw : IsGoodAt p π I w.toBethPoint) (J : X.IdealSheafData) :
    w.idealNorm J ≤ (point I w hI hw).idealNorm J
  /-- Proposition 9.2.4, with the Gauss point independent of choices by Proposition 9.2.2(2): if the centre of `w` on `X_I` is log regular, then `I ▷_w J` if and only if `|J|_η = |J|_w`, for admissible `J`. -/
  controlsAt_iff (I : X.IdealSheafData) (w : LinkPoint X π) (hI : IsAdmissible π I)
    (hw : IsGoodAt p π I w.toBethPoint) (J : X.IdealSheafData) (hJ : IsAdmissible π J) :
    ControlsAt p π I J w.toBethPoint ↔ (point I w hI hw).idealNorm J = w.idealNorm J
  /-- Proposition 9.2.5(5), in the case `a = 𝒪_X`: if `I ▷_w 𝒪_X`, then `I ▷_w I`. -/
  controlsAt_self (I : X.IdealSheafData) (w : LinkPoint X π) (hI : IsAdmissible π I)
    (hw : IsGoodAt p π I w.toBethPoint) : ControlsAt p π I I w.toBethPoint

namespace GaussPointOnLink

variable {p : ℕ} {π : X.IdealSheafData} (G : GaussPointOnLink p π)

/-- `|I|_η = |I|_w` for the Gauss point `η = η_I(w)` of a good admissible `I`. -/
theorem idealNorm_eq_of_isGoodAt {I : X.IdealSheafData} {w : LinkPoint X π}
    (hI : IsAdmissible π I) (hw : IsGoodAt p π I w.toBethPoint) :
    (G.point I w hI hw).idealNorm I = w.idealNorm I :=
  (G.controlsAt_iff I w hI hw I hI).1 (G.controlsAt_self I w hI hw)

end GaussPointOnLink

end Singularity
