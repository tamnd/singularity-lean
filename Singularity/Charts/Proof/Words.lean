/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.Absorbing
import Singularity.Charts.Proof.Words.Conjugate
import Singularity.Charts.Proof.Words.ConjugateProduct
import Singularity.Charts.Proof.Words.EvalShape
import Singularity.Charts.Proof.Words.FiberAction
import Singularity.Charts.Proof.Words.Generic
import Singularity.Charts.Proof.Words.LegalWord
import Singularity.Charts.Proof.Words.MoveSystem
import Singularity.Charts.Proof.Words.Shape

/-!
# Words of moves

Item Θ2e of issue #1435, the abstract part of the producer of Θ2: words of moves on classes of points, with generic parameters, in a frame that mentions no valued field.

* `Singularity.Charts.Proof.Words.Shape`: letters, words and their inverses, shapes of words with parameter slots, balanced shapes and defect words.
* `Singularity.Charts.Proof.Words.MoveSystem`: move systems, legal tuples, the stabilizer of a class and the fibre through it, the finite-rank-support group and its conjugation action, and words of moves.
* `Singularity.Charts.Proof.Words.Generic`: generic tuples and families of tuples over a set, characterized by the closure of the algebraic matroid, with no condition of finite rank; their existence, and their uniqueness up to automorphisms over an algebraically closed field.
* `Singularity.Charts.Proof.Words.FiberAction`: legal tuples are generic, the group acts on words with generic parameters, and the stabilizer of a class acts homogeneously on the algebraic matroid over the defining field, with supports of bounded rank for the finite-rank-support group.
* `Singularity.Charts.Proof.Words.LegalWord`: the run of a word of letters on classes, legal words and their inverses, and legal loops, which compose, invert, conjugate and move under the group.
* `Singularity.Charts.Proof.Words.EvalShape`: the run of a shape at block constants and a value, legal and additive shapes, and the defect word of an additive shape.
* `Singularity.Charts.Proof.Words.Absorbing`: the absorbing word. Supports of words over a base and their least rank, and a word of largest least support rank that absorbs every legal start move on the whole fibre of `grade`, when the parameter field is algebraically closed of infinite rank and the moves compose.
* `Singularity.Charts.Proof.Words.Conjugate`: conjugating words and conjugate words of moves, and the generic conjugate loops over a set: they exist, and two of them are conjugate by an element of the group fixing the class and the closure of the set.
* `Singularity.Charts.Proof.Words.ConjugateProduct`: the exchange of generic tuples, generic conjugate loops as quotients of two of them, and the extension of a permutation of a fibre by the identity.
-/
