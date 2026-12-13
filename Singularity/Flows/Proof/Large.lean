/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Close
import Singularity.Flows.Proof.Large.Defs
import Singularity.Flows.Proof.Large.Embedding
import Singularity.Flows.Proof.Large.Extension
import Singularity.Flows.Proof.Large.Gauss
import Singularity.Flows.Proof.Large.Graded
import Singularity.Flows.Proof.Large.Hahn
import Singularity.Flows.Proof.Large.Kaplansky
import Singularity.Flows.Proof.Large.Norm
import Singularity.Flows.Proof.Large.PowerSpan
import Singularity.Flows.Proof.Large.Realize
import Singularity.Flows.Proof.Large.RescaledUltra
import Singularity.Flows.Proof.Large.Residue
import Singularity.Flows.Proof.Large.RootSeparation
import Singularity.Flows.Proof.Large.Ultra

/-!
# Large valued fields

The big valued field in which the proof of Statement F takes place: the definitions of spherical completeness and of a large valued field (`Large/Defs.lean`), the Hahn field `κ((t^ℝ))` as a large valued field (`Large/Hahn.lean`), the isometric embedding of a valued function field into a large valued field (`Large/Embedding.lean`), and the extension of isometric embeddings of small subfields to isometric automorphisms of a large valued field (`Large/Extension.lean`). The extension uses residues of elements of absolute value at most one (`Large/Residue.lean`), the Gauss formulas with isometric extensions along algebraically independent tuples (`Large/Gauss.lean`) and Kaplansky's uniqueness of maximal immediate extensions (`Large/Kaplansky.lean`). For the homogeneity of `P`, maps of small subfields that move every nonzero element by less than its absolute value extend to simple extensions along the Gauss formulas (`Large/Close.lean`). With Kaplansky's uniqueness, an embedding of a subfield which is trivial on the graded ring extends to an automorphism trivial on the graded ring (`Large/Graded.lean`). The ultrapower of a valued field along an ultrafilter on `ℕ` (`Large/Ultra.lean`) and the isometric realization of countable data of an algebraically closed valued field in a large valued field (`Large/Realize.lean`) give the limit isometry of the uniform stabilisation. Two roots of a monic polynomial over an algebraically closed valued field that are closer than the bound given by the derivative are equal (`Large/RootSeparation.lean`), the Krasner step of the countable covering of a polydisc hull. The rescaled ultralimit of a sequence of valued fields is in `Large/RescaledUltra.lean`; it is used by step ET2 of item F33. The normed field of a large valued field, complete and ultrametric, with the closures and distance data of Theorem 19.2.6, is in `Large/Norm.lean`. Over a perfect field of characteristic `p`, every polynomial is a sum of monomials times `p ^ d`-th powers of polynomials of total degree divided by `p ^ d`, and polynomials of bounded total degree are dehomogenizations of homogeneous ones (`Large/PowerSpan.lean`).
-/
