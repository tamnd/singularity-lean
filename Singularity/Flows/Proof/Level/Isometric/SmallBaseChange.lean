/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.DeckBaseChange
import Singularity.Flows.Proof.Level.Isometric.Embed

/-!
# A small base change

This file proves the step `Singularity.Model.ExistsSmallBaseChange` of item F26 of the plan for Statement F (issue #1434) (`Singularity.Model.existsSmallBaseChange`). Let `S` be a model at a level of the descent over the large valued field `(P, w)`, for the embedding `η : K → P`.

* The big extension. By `Singularity.Hull.BigIsometricExtension.exists_lt_cardinalMk_residueField`, `P` lies in a big isometric extension `E₀` whose residue field has more elements than `K`. Then `η(K)` is a small set of `E₀`, since the residue field of a large valued field is uncountable (`Singularity.LargeField.aleph0_lt_cardinalMk_residueField`).
* The model. `S₀` is `S` mapped along `P → E₀`, a base change of `S` (`Singularity.Model.PowerSeriesModel.isBaseChange_map`). It has fibre coordinates and quotient coordinates of the kind of `S` (`Singularity.Model.IsLevelModel.of_isBaseChange`), and the deck properties when `S` has them (`Singularity.Model.PowerSeriesModel.DeckProperties.of_isBaseChange`), and finitely many deck transformations of `S₀` give finitely many of `S` (`Singularity.Model.PowerSeriesModel.deckTransformationsFinite_of_isBaseChange`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Cardinal

universe u

namespace Singularity

namespace Model

open Hull

variable (k : Type u) [Field k] (p : ℕ)

/-- **A small base change** (step of item F26). Every model at a level of the descent has a base change `S₀` to a big extension `E₀` in which `η(K)` is a small set, with fibre coordinates and quotient coordinates of the same kind, the deck properties when `S` has them, and finitely many deck transformations of `S₀` giving finitely many of `S`. -/
theorem existsSmallBaseChange : ExistsSmallBaseChange k p := by
  intro K _ _ _ v n t s j hj P _ _ w η κ S W β hS
  have hp : p ≠ 0 := hS.stateFrame.p_ne_zero
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp⟩
  have : CharP k p := ((algebraMap k K).charP_iff_charP p).2 inferInstance
  obtain ⟨E₀, -, -, -, hlt⟩ :=
    BigIsometricExtension.exists_lt_cardinalMk_residueField p (BigIsometricExtension.self hS.isLarge)
      #K
  have h₀ := S.isBaseChange_map E₀
  obtain ⟨hF, hQ⟩ := hS.of_isBaseChange h₀
  refine ⟨E₀, S.map E₀.i E₀.val_i, h₀,
    ⟨mk_range_le.trans_lt hlt, LargeField.aleph0_lt_cardinalMk_residueField E₀.isLarge⟩, hF,
    ⟨_, _, hQ⟩, fun hD => hD.of_isBaseChange hS.isLarge h₀,
    fun hfin hD => PowerSeriesModel.deckTransformationsFinite_of_isBaseChange hD h₀ hfin⟩

end Model

end Singularity
