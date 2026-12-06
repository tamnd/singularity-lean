/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G7GroundField.Statements
import Singularity.Valuation.T0OpenInDim

/-!
# The easy relations between the forms of target G7

This file proves the short relations between the statements of `Singularity.General.G7GroundField.Statements`, the case `m ≤ 3` of the ground field step, and the link between `Singularity.General.G7` and the field `ground` of the assembly `Singularity.T0OpenInDim.T0OpenKernelsInDim`. It does not prove `GF_m(p)` for any `m ≥ 4`.

* Target: G7, G7.2.
* Handbook: Volume 9, Section 14.5 and Section 14.10; Volume 10, Chapter 7.
* Status: the relations of this file are proved. The case `m ≤ 3` uses the cited theorems in transcendence degree 2 and 3 as hypotheses.
* Source: the target tree, Section 8 (G7); tracking issue #1238; issue #1258.

## Main results

* `groundFieldInDim_of_pointwise`: the pointwise form implies the global form.
* `groundFieldInDim_iff_acPerf_and_perfAll`: the global form is the conjunction of its two layers.
* `localUniformizationInDim_iff_algClosed_and_groundFieldInDim`: `LU(p, m)` is `LU^ac(p, m)` together with `GF_m(p)` (handbook Proposition 14.5.4).
* `descentInsInDim_of_localUniformizationInDim`, `descentGalInDim_of_localUniformizationInDim`: `LU(p, m)` gives each of the two descents. With this, `LU^ac(p, m)` and `GF_m(p)` give both descents (`descentInsInDim_and_descentGalInDim_of_groundFieldInDim`). This is the easy direction of handbook Theorem 14.10.3, part 3.
* `groundFieldInDim_le_one`: `GF_m(p)` for `m ≤ 1`, with no hypothesis.
* `groundFieldInDim_le_three`: `GF_m(p)` for `m ≤ 3` from the fields `two` and `three` of the assembly. `groundFieldInDim_le_three_of_cited` is the same from the cited theorems `Singularity.LocalUniformizationTrdegTwo` and `Singularity.localUniformization_three`.
* `g7_iff`: `Singularity.General.G7` is `GroundFieldInDim p m` for each prime `p` and each `m`.
* `g7_iff_ground`: with the cited theorems in transcendence degree 2 and 3, `Singularity.General.G7` is equivalent to the field `ground` of `Singularity.T0OpenInDim.T0OpenKernelsInDim p n` for each prime `p` and each `n`. So G7 asks exactly for the ground field hypothesis of the assembly.
* `t0OpenKernelsInDim_of_g7`: G7 fills the field `ground` of the assembly.

## What is not proved

The implication from the two descents to `GF_m(p)` (handbook Theorem 14.10.3, parts 1 and 2; arrow G2.7 of the target tree) is on paper and is not proved here. The converse implications from the global form to the pointwise form and to the descents without `LU^ac(p, m)` are not known.
-/

universe u

namespace Singularity.General.G7GroundField

open T0Statements T0OpenInDim

variable {p m : ℕ}

/-- **Local uniformization in transcendence degree `m` is local uniformization over each field.** `Singularity.LocalUniformizationInDim p m` holds if and only if `LocalUniformizationAtFieldInDim k m` holds for each field `k` of characteristic `p`. -/
theorem localUniformizationInDim_iff_atField :
    LocalUniformizationInDim.{u} p m ↔
      ∀ (k : Type u) [Field k] [CharP k p], LocalUniformizationAtFieldInDim k m :=
  ⟨fun h k _ _ K _ _ hK htr V _ _ => h k K hK htr V,
    fun h k K _ _ _ _ hK htr V _ _ => h k K hK htr V⟩

/-- **The pointwise form implies the global form.** If `GroundFieldAtField k m` holds for each field `k` of characteristic `p`, then `GroundFieldInDim p m` holds. The algebraic closure of `k` is an algebraically closed field of characteristic `p`. -/
theorem groundFieldInDim_of_pointwise (h : GroundFieldPointwiseInDim.{u} p m) :
    GroundFieldInDim.{u} p m := fun hac k K _ _ _ _ hK htr V _ _ =>
  h k (fun K' _ _ hK' htr' V' _ _ => hac (AlgebraicClosure k) K' hK' htr' V') K hK htr V

/-- **Local uniformization over each field gives it over the perfect fields.** -/
theorem localUniformizationPerfectInDim_of_localUniformizationInDim
    (h : LocalUniformizationInDim.{u} p m) : LocalUniformizationPerfectInDim.{u} p m :=
  fun k K _ _ _ _ _ hK htr V _ _ => h k K hK htr V

/-- **Local uniformization over the perfect fields gives it over the algebraically closed fields.** An algebraically closed field is perfect. -/
theorem localUniformizationAlgClosedInDim_of_perfectInDim
    (h : LocalUniformizationPerfectInDim.{u} p m) : LocalUniformizationAlgClosedInDim.{u} p m :=
  fun k K _ _ _ _ _ hK htr V _ _ => h k K hK htr V

/-- **The global form is the conjunction of its two layers.** `GroundFieldInDim p m` holds if and only if `GroundFieldAcPerfInDim p m` and `GroundFieldPerfAllInDim p m` both hold. For the first layer, `GF_m(p)` gives local uniformization over each field, so over the perfect fields. For the second layer, local uniformization over the perfect fields gives it over the algebraically closed fields, and `GF_m(p)` applies. -/
theorem groundFieldInDim_iff_acPerf_and_perfAll :
    GroundFieldInDim.{u} p m ↔ GroundFieldAcPerfInDim.{u} p m ∧ GroundFieldPerfAllInDim.{u} p m :=
  ⟨fun h => ⟨fun hac => localUniformizationPerfectInDim_of_localUniformizationInDim (h hac),
      fun hperf => h (localUniformizationAlgClosedInDim_of_perfectInDim hperf)⟩,
    fun h hac => h.2 (h.1 hac)⟩

/-- **Local uniformization gives the ground field step.** -/
theorem groundFieldInDim_of_localUniformizationInDim (h : LocalUniformizationInDim.{u} p m) :
    GroundFieldInDim.{u} p m := fun _ => h

/-- **Local uniformization over each field is the case of the algebraically closed fields with `GF_m(p)`** (Volume 9, Proposition 14.5.4 of the handbook). This is `Singularity.T0GroundField.localUniformizationInDim_iff_algClosed_and_ground` in the language of this folder. -/
theorem localUniformizationInDim_iff_algClosed_and_groundFieldInDim :
    LocalUniformizationInDim.{u} p m ↔
      LocalUniformizationAlgClosedInDim.{u} p m ∧ GroundFieldInDim.{u} p m :=
  ⟨fun h => ⟨LocalUniformizationAlgClosedInDim.of_localUniformizationInDim h, fun _ => h⟩,
    fun h => h.2 h.1⟩

/-- **Local uniformization gives the inseparable half.** If `LU(p, m)` holds, then `V` has local uniformization over `k`, and this gives the conclusion of each instance of `D^ins_m(p)` (Volume 9, Definition 14.10.2, status paragraph). -/
theorem descentInsInDim_of_localUniformizationInDim (h : LocalUniformizationInDim.{u} p m) :
    DescentInsInDim.{u} p m := by
  intro k K _ _ _ _ hK htr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V _ _ _ _ s hs _
  exact h k K hK htr V s hs

/-- **Local uniformization gives the Galois half.** If `LU(p, m)` holds, then `V` has local uniformization over `k`, and this gives the conclusion of each instance of `D^Gal_m(p)` (Volume 9, Definition 14.10.2, status paragraph). -/
theorem descentGalInDim_of_localUniformizationInDim (h : LocalUniformizationInDim.{u} p m) :
    DescentGalInDim.{u} p m := by
  intro k K _ _ _ _ _ hK htr _ _ _ _ _ _ _ _ _ _ _ _ _ V _ _ _ _ s hs _
  exact h k K hK htr V s hs

/-- **`LU^ac(p, m)` and `GF_m(p)` give both descents.** This is the easy direction of Volume 9, Theorem 14.10.3, part 3 of the handbook. The other direction is not proved in Lean. -/
theorem descentInsInDim_and_descentGalInDim_of_groundFieldInDim
    (hac : LocalUniformizationAlgClosedInDim.{u} p m) (hG : GroundFieldInDim.{u} p m) :
    DescentInsInDim.{u} p m ∧ DescentGalInDim.{u} p m :=
  ⟨descentInsInDim_of_localUniformizationInDim (hG hac),
    descentGalInDim_of_localUniformizationInDim (hG hac)⟩

/-- **`GF_m(p)` for `m ≤ 1`.** Local uniformization in transcendence degree 0 and 1 is proved (`Singularity.localUniformizationInDim_zero`, `Singularity.localUniformizationInDim_one`). -/
theorem groundFieldInDim_le_one (hm : m ≤ 1) : GroundFieldInDim.{u} p m := by
  interval_cases m
  · exact groundFieldInDim_of_localUniformizationInDim (localUniformizationInDim_zero p)
  · exact groundFieldInDim_of_localUniformizationInDim (localUniformizationInDim_one p)

/-- **`GF_m(p)` for `m ≤ 3` from the known inputs of the assembly** (Volume 9, Proposition 14.5.4, part 3 of the handbook). The hypotheses are the fields `two` and `three` of `Singularity.T0OpenInDim.T0OpenKernelsInDim p n`: local uniformization in transcendence degree 2 (Lipman) and 3 (Cossart and Piltant) at `p`. They are cited, not proved in Lean. With them, local uniformization holds in each transcendence degree `m ≤ 3` (`Singularity.T0Induction.localUniformizationInDim_lt_four_of`), and so `GF_m(p)` holds. -/
theorem groundFieldInDim_le_three (h2 : LocalUniformizationInDim.{u} p 2)
    (h3 : LocalUniformizationInDim.{u} p 3) (hm : m ≤ 3) : GroundFieldInDim.{u} p m :=
  groundFieldInDim_of_localUniformizationInDim
    (T0Induction.localUniformizationInDim_lt_four_of h2 h3 m (by omega))

/-- **`GF_m(p)` for `m ≤ 3` from the cited theorems.** For a prime `p`, the cited theorems `Singularity.LocalUniformizationTrdegTwo` (Lipman) and `Singularity.localUniformization_three` (Cossart and Piltant) give local uniformization in each transcendence degree `m ≤ 3` (`Singularity.T0Induction.localUniformizationInDim_le_three`). -/
theorem groundFieldInDim_le_three_of_cited (hp : p.Prime) (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u}) (hm : m ≤ 3) : GroundFieldInDim.{u} p m :=
  groundFieldInDim_of_localUniformizationInDim
    (T0Induction.localUniformizationInDim_le_three hp htwo hthree m hm)

/-- **The pointwise form for `m ≤ 3` from the known inputs of the assembly.** Local uniformization in transcendence degree `m ≤ 3` holds over each field of characteristic `p`, so it holds over `k`. -/
theorem groundFieldPointwiseInDim_le_three (h2 : LocalUniformizationInDim.{u} p 2)
    (h3 : LocalUniformizationInDim.{u} p 3) (hm : m ≤ 3) : GroundFieldPointwiseInDim.{u} p m :=
  fun k _ _ _ => localUniformizationInDim_iff_atField.1
    (T0Induction.localUniformizationInDim_lt_four_of h2 h3 m (by omega)) k

/-- **The two descents for `m ≤ 3` from the known inputs of the assembly** (Volume 9, Definition 14.10.2, status paragraph). -/
theorem descentInsInDim_and_descentGalInDim_le_three (h2 : LocalUniformizationInDim.{u} p 2)
    (h3 : LocalUniformizationInDim.{u} p 3) (hm : m ≤ 3) :
    DescentInsInDim.{u} p m ∧ DescentGalInDim.{u} p m :=
  have h := T0Induction.localUniformizationInDim_lt_four_of h2 h3 m (by omega)
  ⟨descentInsInDim_of_localUniformizationInDim h, descentGalInDim_of_localUniformizationInDim h⟩

/-- **G7 is the global form for each prime and each `m`.** This holds by definition. -/
theorem g7_iff : G7.{u} ↔ ∀ p m : ℕ, p.Prime → GroundFieldInDim.{u} p m :=
  Iff.rfl

/-- **G7 is the ground field hypothesis of the assembly.** Assume the cited theorems in transcendence degree 2 and 3. Then `Singularity.General.G7` holds if and only if, for each prime `p` and each `n`, the field `ground` of `Singularity.T0OpenInDim.T0OpenKernelsInDim p n` holds: `GF_m(p)` for each `m` with `4 ≤ m ≤ n`. The cases `m ≤ 3` of G7 come from `groundFieldInDim_le_three_of_cited`, and the case `m ≥ 4` comes from the field `ground` with `n = m`. -/
theorem g7_iff_ground (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u}) :
    G7.{u} ↔ ∀ p n : ℕ, p.Prime → ∀ m, 4 ≤ m → m ≤ n →
      LocalUniformizationAlgClosedInDim.{u} p m → LocalUniformizationInDim.{u} p m :=
  ⟨fun h p _ hp m _ _ => h p m hp, fun h p m hp => by
    rcases Nat.lt_or_ge m 4 with hm | hm
    · exact groundFieldInDim_le_three_of_cited hp htwo hthree (by omega)
    · exact h p m hp m hm le_rfl⟩

/-- **The field `ground` of the assembly is `GF_m(p)`.** For each `m` with `4 ≤ m ≤ n`, the field `ground` of `Singularity.T0OpenInDim.T0OpenKernelsInDim p n` is `GroundFieldInDim p m`. -/
theorem groundFieldInDim_of_t0OpenKernelsInDim {n : ℕ} (h : T0OpenKernelsInDim.{u} p n)
    (hm4 : 4 ≤ m) (hmn : m ≤ n) : GroundFieldInDim.{u} p m :=
  h.ground m hm4 hmn

/-- **G7 fills the field `ground` of the assembly.** For a prime `p`, G7 and the other four fields give `Singularity.T0OpenInDim.T0OpenKernelsInDim p n`. -/
theorem t0OpenKernelsInDim_of_g7 {n : ℕ} (h : G7.{u}) (hp : p.Prime)
    (h2 : LocalUniformizationInDim.{u} p 2) (h3 : LocalUniformizationInDim.{u} p 3)
    (hcell : ∀ m, 4 ≤ m → m ≤ n → ∀ r s : ℕ, r + s = m → 1 ≤ r → 2 ≤ s →
      LocalUniformizationCellAlgClosed.{u} p r s)
    (hpatch : PatchInDim.{u} p n) : T0OpenKernelsInDim.{u} p n where
  two := h2
  three := h3
  cell := hcell
  ground m _ _ := h p m hp
  patch := hpatch

/-- **The kernel G in transcendence degree 4 is `GF_4(p)` for each prime.** `Singularity.LocalUniformizationOfAlgClosedFour` is `GroundFieldInDim p 4` for each prime `p`. -/
theorem localUniformizationOfAlgClosedFour_iff :
    LocalUniformizationOfAlgClosedFour.{u} ↔ ∀ p : ℕ, p.Prime → GroundFieldInDim.{u} p 4 :=
  Iff.rfl

/-- **The reduction to perfect fields in transcendence degree 4 is the second layer.** `Singularity.LocalUniformizationOfPerfectFour` is `GroundFieldPerfAllInDim p 4` for each prime `p`. -/
theorem localUniformizationOfPerfectFour_iff :
    LocalUniformizationOfPerfectFour.{u} ↔ ∀ p : ℕ, p.Prime → GroundFieldPerfAllInDim.{u} p 4 :=
  Iff.rfl

end Singularity.General.G7GroundField
