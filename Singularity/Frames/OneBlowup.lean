/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.OneBlowup

/-!
# The one blowup is a strong resolution

This file shows how Theorem 12.3.1 gives a strong resolution: when the support of `B` is exactly the singular locus, the blowup of Theorem 12.3.1 is a strong resolution of `X` in the sense of `IsStrongResolution`.

## Main results

* `StrongResolutionOfGlobalRFFiniteInDim.isStrongResolution`: under the hypotheses of Theorem 12.3.1, a variety whose singular locus is the support of an ideal sheaf with empty interior has a strong resolution.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Theorem 12.3.1 gives a strong resolution. If `k` is F-finite of characteristic `p`, every trivial link frame over `k` of dimension at most `n` has global property (R), and the singular locus of a variety `X` of dimension at most `n` is the support of an ideal sheaf `B` with empty interior, then `X` has a strong resolution. -/
theorem StrongResolutionOfGlobalRFFiniteInDim.isStrongResolution {p n : ℕ} [Fact p.Prime]
    (h : StrongResolutionOfGlobalRFFiniteInDim.{u} p n) (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (hR : GlobalRTrivialInDim p n k) (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n)
    (B : X.IdealSheafData) (hB : (B.support : Set X) = (regularLocus X)ᶜ)
    (hint : interior (B.support : Set X) = ∅) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData), IsStrongResolution π J := by
  obtain ⟨W, π, 𝔞, h𝔞, hbl, hreg, hprop, E, hE, hsnc, -⟩ :=
    h k hk hR X f hX B hB.ge hint B le_rfl
  exact ⟨W, π, 𝔞, ⟨hbl, (h𝔞.trans hB).le, hreg, hprop, E, by rw [hE, h𝔞], hsnc⟩⟩

end Singularity
