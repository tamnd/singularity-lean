/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Tate.Algebra
import Singularity.Flows.Proof.Tate.DivisionBound
import Singularity.Flows.Proof.Tate.Translation
import Singularity.Flows.Proof.Tate.TaylorNewton
import Singularity.Flows.Proof.Tate.NewtonLimit
import Singularity.Flows.Proof.Tate.NewtonApprox
import Singularity.Flows.Proof.Tate.SmoothCommonZeros
import Singularity.Flows.Proof.Tate.PolyDivision
import Singularity.Flows.Proof.Tate.DistinguishedStep
import Singularity.Flows.Proof.Tate.DistinguishedDivision
import Singularity.Flows.Proof.Tate.FibreBasis
import Singularity.Flows.Proof.Tate.FibreSpectrum
import Singularity.Flows.Proof.Tate.ArcBound
import Singularity.Flows.Proof.Tate.Descent

/-!
# Restricted series in the proof of Statement F

Division with sup-norm bounds in submodules of tuples of restricted series over a complete
ultrametric field (`Tate/DivisionBound.lean`).
The Tate algebra `K⟨X⟩` of restricted series as a `K`-subalgebra, with composition by admissible
families of restricted series and evaluation on the closed unit polydisc as `K`-algebra maps
(`Tate/Algebra.lean`).
Translation `f ↦ f(X + b)` by a point of the closed unit polydisc, a `K`-algebra endomorphism of
`K⟨X⟩` that preserves the sup norm, with linear coefficients given by partial derivatives
(`Tate/Translation.lean`).
Taylor estimates for restricted series on the closed unit polydisc, and one Newton step
`a - J(a)⁻¹ F(a)` with bounds on its size and on the values at the new point
(`Tate/TaylorNewton.lean`).
Newton iteration under a lower bound on the Jacobian determinant converges to a common zero near the
starting point, and nearby common zeros coincide (`Tate/NewtonLimit.lean`).
Restricted series under an isometric change of field, and families whose coefficients are close to
those of a family with Newton bounds share those bounds (`Tate/NewtonApprox.lean`).
Under a lower bound on the Jacobian determinant, the common zeros in the closed unit polydisc are
finitely many and have separable coordinates (`Tate/SmoothCommonZeros.lean`).
Division by a monic polynomial whose coefficients have norm at most `1` keeps coefficient bounds,
and gives `f = ∑_{i < D} c_i(g) X^i` with bounded `c_i` (`Tate/PolyDivision.lean`).
Distinguished series `H` of degree `D`, and one step of division by `H` that writes a restricted
series as `∑_{i < D} P_i(H) X^i` up to an error smaller by the tail bound
(`Tate/DistinguishedStep.lean`).
Division by a distinguished series `H` of degree `D`: every restricted series is
`∑_{i < D} c_i(H) X^i` with restricted `c_i` under the same coefficient bound
(`Tate/DistinguishedDivision.lean`).
The quotient of the Tate algebra in one variable by a distinguished series of degree `D` has the
basis `1, X, ..., X^(D-1)` (`Tate/FibreBasis.lean`).
Every point of the spectrum of the class of `X` in a quotient `E⟨X⟩ / (h)` is a zero of `h` in the
closed unit disc (`Tate/FibreSpectrum.lean`).
Fibre descent gives geometric bounds on series that factor through another (`Tate/ArcBound.lean`).
A restricted series constant on the fibres of a distinguished series `H` has a `p`-power that is
a restricted series in `H` (`Tate/Descent.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
