/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Adjunction
import Singularity.Monomialization.Chart.Divisors
import Singularity.Monomialization.Chart.Gauss
import Singularity.Monomialization.Chart.GaussInvariants
import Singularity.Monomialization.Chart.HenselRoot
import Singularity.Monomialization.Chart.LocalMonomialization
import Singularity.Monomialization.Chart.Monomial
import Singularity.Monomialization.Chart.OneModel
import Singularity.Monomialization.Chart.Refinement
import Singularity.Monomialization.Chart.Regular
import Singularity.Monomialization.Chart.StatementM
import Singularity.Monomialization.Chart.Toric
import Singularity.Monomialization.Chart.Trivial

/-!
# Charts and local monomialization

Sections 13.1 to 13.3 of Volume 10 of the handbook: the condition `LM_d(Ω)` of Definition 13.1.7 (`Chart/LocalMonomialization.lean`), and the units of a chart, Lemma 13.1.8(b), with products and powers of monomials (`Chart/Monomial.lean`), the regularity of the ring of a chart, Lemma 13.1.8(a) (`Chart/Regular.lean`), the primes `z_i` and the divisors of monomials, Lemma 13.1.8(c) and (d) (`Chart/Divisors.lean`), trivially valued fields, Proposition 13.1.9 (`Chart/Trivial.lean`), LM gives Statement M, Theorem 13.1.11 (`Chart/StatementM.lean`), and the bookkeeping for toric charts, Lemma 13.2.1, with the lattice part of toric refinement, Proposition 13.2.2(a) (`Chart/Toric.lean`), toric refinement, Proposition 13.2.2(b) (`Chart/Refinement.lean`), the kernel and the residue of toric adjunction, Proposition 13.2.3(a) and (b) (`Chart/Adjunction.lean`), one model suffices, Lemma 13.2.5 (`Chart/OneModel.lean`), and the first steps of Proposition 13.2.4, Gauss extensions: transcendence, the inverse and the values and residues of `F(a)` (`Chart/Gauss.lean`), and the transcendence degree, rational rank and residue transcendence degree of `F(a)` (`Chart/GaussInvariants.lean`), and Hensel roots and unit Hensel data, Definition 13.3.1 (`Chart/HenselRoot.lean`). Charts, monomials and local monomialization of one field are `Singularity.Charts.Chart`, `Singularity.Charts.IsMonomialChart` and `Singularity.Charts.HasLM` of `Singularity/Statements/StableChart.lean`.
-/
