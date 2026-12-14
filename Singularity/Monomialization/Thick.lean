/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Thick.Arc
import Singularity.Monomialization.Thick.Basic
import Singularity.Monomialization.Thick.Completion
import Singularity.Monomialization.Thick.Discrete
import Singularity.Monomialization.Thick.Gauss
import Singularity.Monomialization.Thick.Imperfect
import Singularity.Monomialization.Thick.PPowerCriterion
import Singularity.Monomialization.Thick.ValuedCompletion

/-!
# Bounded derivations and thick valuations

Chapters 16 and 17 of Volume 10 of the handbook: thick valuations, Definition 16.4.1, and bounded derivations, Definition 17.1.1 (`Thick/Basic.lean`), the forms of thickness, Theorem 16.4.2 (`Thick/Completion.lean`), with its steps about the completion for any valued field (`Thick/ValuedCompletion.lean`), discrete valuations, Proposition 16.4.3 (`Thick/Discrete.lean`), Gauss extensions of thick valuations, Proposition 16.4.5 (`Thick/Gauss.lean`), the `p`-th power criterion, Theorem 16.4.6 (`Thick/PPowerCriterion.lean`), an arc valuation that is not thick, Examples 16.4.4 and 16.4.8 (`Thick/Arc.lean`), and the need for a perfect ground field, Example 16.4.7 (`Thick/Imperfect.lean`).
-/
