/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5QFLevelState
import Singularity.Valuation.T5PolynomialChart

/-!
# The Krasner tower, the bound `v(π) ≥ κ` and the charts of a level, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It reduces the two named statements of `Singularity/Valuation/T5QFLevelState.lean` to smaller named statements, and it adds the bound `v(π) ≥ κ` of Construction 9.96.9, Step 3, of the handbook (Volume 9) to the level.

## The Krasner tower

`T5QFLevelState.IsKrasnerTower` asks, for each `y ≠ 0`, for a field `G ∈ Ext(F)`, a level `V` of `G` and `b ∈ V` with `V ⊆ F(b)` and `v(t - b) < v(y)`. This file proves it from two smaller named statements (`isKrasnerTower_of_hasKrasnerApprox`).

* `HasKrasnerApprox`: for each `y ≠ 0` there is `β ∈ F^h`, algebraic over `B`, with `v(t - β) < v(y)`. This is Definition 9.96.1, (R0), (R1) and (R4), with Lemma 9.96.3, part 3: `b_n ∈ V_n ⊆ F^h`, and `V_n = U(b_n)` is finite over `U`. Proposition 9.96.21 gives it at `F_ex`. It is not a consequence of Setting (H): Theorem 9.96.14 takes the tower as a hypothesis.
* `LevelsHavePropertyM`: M(`B(β)`) for each `β ∈ F^h` algebraic over `B`. This is Theorem 4.1.1, which Construction 9.96.9, Step 7, uses for `V = V_n`.

The level is `V = B(β)` and `G = F(β)` (`exists_level_of_mem`). The field `G` is finite over `F` and lies in `F^h`. The element `t` is transcendental over `B(β)`, because `B(β)` is algebraic over `B`, and `G = B(β)(t)`, because `F = B(t)`. Krasner's lemma is not needed for these steps. Mathlib has it (`IsKrasner`) for complete normed fields, and the file does not use it.

## The bound `v(π) ≥ κ`

`T5QFChartSplit.IsQFLevel` does not record the bound `v(π) ≥ κ` of Construction 9.96.9, Step 3, which `QFCoeffChoice` uses: the numbers `π/(β - β')` must have value `≥ 0`. `IsQFLevelKappa` adds it, for all pairs of distinct roots `β ≠ β'` of `Φ`. This is Step 3 with Lemma 9.96.6, part 2, which bounds `v(β - β')` by `κ` for all pairs. `IsQFLevelKappa.le_sub_root` gives Step 3 as stated: `v(π) ≥ v(b - β)` for each root `β ≠ b`.

The bound does not follow from `IsKrasnerTower`, which does not see the conjugates of `b`. It needs (R3): `v(t - b) > κ`. So the strengthened tower `IsKrasnerTowerKappa` adds (R3) in the form of Lemma 9.96.6, part 2: `v(t - b) > v(β - β')` for all pairs of distinct roots of the minimal polynomial of `b` over `F` (Lemma 9.96.3, part 1, says that it is also the minimal polynomial over `U`). The choice of `π` with `κ ≤ v(π) < v(t - b)` needs elements of `B` with values in each open interval. The handbook takes a monomial of `K_0`, since `Γ` is dense (Step 3). This is the hypothesis `hdense` of `exists_isQFLevelKappa`, and it is the missing hypothesis of the lemma. The proof follows the order of the handbook: first `b` (Step 2), then `π` (Step 3). The proof of `T5QFLevelState.exists_isQFLevel` chooses `π` first, and with this order the bound can fail.

## The charts of a level

`T5QFLevelState.IsQFChartRefinement` asks, for each state `(A, D)` of the level `V`, for a later state `(R_V, u)` with a regular system of parameters `(u, w)`, `w ∉ u` and `u ⊆ F`. This file proves it from the smaller named statement `IsLevelChart` (`isQFChartRefinement_of_isLevelChart`), which is Corollary 3.58.15, parts 1, 2 and 4, as Construction 9.96.9, Steps 9 to 12, uses it. It gives a subfield `E ⊆ V` whose elements come from `F` (in the handbook `E = K_0`), an element `ξ ∈ V` transcendental over `E` with `V = E(ξ)` and `v(ξ) > 0`, and a state `(R_K, y)` of `E` with a regular system of parameters `y`, such that the chart `R_V = R_K[ξ]_{(𝔪_K, ξ)}` is later than `(A, D)`. The file proves that `R_V` is a regular local ring with the regular system of parameters `(y, ξ)` and that `(R_V, y)` is a state (`T5PolynomialChart.exists_polynomialChart`), and that `ξ ∉ y`.

These are named statements, not axioms.

## Main definitions

* `krasnerLevel B β`: the field `B(β)`, as a subfield of `Ω` over `k`.
* `HasKrasnerApprox`, `HasKrasnerApproxKappa`, `LevelsHavePropertyM`, `IsKrasnerTowerKappa`, `IsLevelChart`: the named statements.
* `IsQFLevelKappa`: the level with the bound `v(π) ≥ κ`.

## Main results

* `exists_level_of_mem`: the level `B(β)` of `F(β)`.
* `isKrasnerTower_of_hasKrasnerApprox`: `IsKrasnerTower` from `HasKrasnerApprox` and `LevelsHavePropertyM`.
* `isKrasnerTowerKappa_of_hasKrasnerApproxKappa`, `IsKrasnerTowerKappa.isKrasnerTower`: the same with (R3).
* `exists_isQFLevelKappa`: the level with `v(π) ≥ κ`, from `IsKrasnerTowerKappa`.
* `isQFChartRefinement_of_isLevelChart`: `IsQFChartRefinement` from `IsLevelChart`.
* `exists_isQFLevelKappa_isQFState`, `exists_isQFLevelKappa_isQFState_of_approx`: the level with the bound and the state together.

## References

* The handbook, Volume 9: Section 9.96 (Setting (H), Definition 9.96.1, Lemmas 9.96.3 and 9.96.6, Example 9.96.5, Construction 9.96.9, Theorem 9.96.14, Proposition 9.96.21), Section 9.85 (Lemma 9.85.12, Theorem 9.85.14), Section 3.58 (Corollary 3.58.15) and Theorem 4.1.1.
-/

open Polynomial IsLocalRing Classical

namespace Singularity

namespace T5KrasnerTower

open T9Rules T5DescentStates T5DenseTower T5ChartSolves T5QFChartSplit T5QFLevelState
  T5PolynomialChart

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {W : ValuationSubring Ω}

/-! ### The level `B(β)` -/

section Level

/-- **The field `B(β)`** (Volume 9, Definition 9.96.1, (R1), of the handbook: `V_n = U(b_n)`). The subfield of `Ω` generated by `B` and `β`, as a subfield over `k`. -/
noncomputable def krasnerLevel (B : IntermediateField k F) (β : Ω) : IntermediateField k Ω :=
  (IntermediateField.adjoin B {β}).restrictScalars k

variable (W) in
/-- **Algebraic approximations of `t` in `F^h`** (Volume 9 of the handbook: Definition 9.96.1, (R0), (R1) and (R4), with Lemma 9.96.3, part 3). For each `y ≠ 0` there is `β ∈ F^h`, algebraic over `B`, with `v(t - β) < v(y)`. In the handbook `β = b_n ∈ V_n = U(b_n) ⊆ F^h`. Proposition 9.96.21 gives it at `F_ex`. This is a named statement, not an axiom. -/
def HasKrasnerApprox (B : IntermediateField k F) (t : F) : Prop :=
  ∀ y : Ω, y ≠ 0 → ∃ β : Ω, β ∈ henselizationOver (F := F) W ∧ IsAlgebraic B β ∧
    W.valuation (algebraMap F Ω t - β) < W.valuation y

variable (W) in
/-- **Algebraic approximations of `t` with (R3)** (Volume 9 of the handbook: Definition 9.96.1, (R0), (R1), (R3) and (R4), with Lemma 9.96.3, parts 1 and 3, and Lemma 9.96.6, part 2). As `HasKrasnerApprox`, and `v(t - β) > v(β₁ - β₂)` for any two distinct roots `β₁ ≠ β₂` of the minimal polynomial of `β` over `F`. This is a named statement, not an axiom. -/
def HasKrasnerApproxKappa (B : IntermediateField k F) (t : F) : Prop :=
  ∀ y : Ω, y ≠ 0 → ∃ β : Ω, β ∈ henselizationOver (F := F) W ∧ IsAlgebraic B β ∧
    W.valuation (algebraMap F Ω t - β) < W.valuation y ∧
    ∀ β₁ β₂ : Ω, aeval β₁ (minpoly F β) = 0 → aeval β₂ (minpoly F β) = 0 → β₁ ≠ β₂ →
      W.valuation (algebraMap F Ω t - β) < W.valuation (β₁ - β₂)

variable (k W) in
/-- **M on the levels** (Volume 9 of the handbook: Theorem 4.1.1, as Construction 9.96.9, Step 7, uses it). For each `β ∈ F^h` algebraic over `B`, the field `B(β)` has the property M. In Setting (H) the field `B(β)` has rank one, residue field `k` and value group `Γ ≅ ℤ^m`, so Theorem 4.1.1 applies. This is a named statement, not an axiom. -/
def LevelsHavePropertyM (B : IntermediateField k F) : Prop :=
  ∀ β : Ω, β ∈ henselizationOver (F := F) W → IsAlgebraic B β →
    HasPropertyM k (W.comap (algebraMap (krasnerLevel B β) Ω))

/-- **The level `B(β)` of `F(β)`** (Volume 9 of the handbook: Definition 9.96.1, (R1), and Lemma 9.96.3, parts 1 and 3). Let `t ∈ F` be transcendental over `B ⊆ F` with `F = B(t)`, let `β ∈ F^h` be algebraic over `B`, and let M(`B(β)`) hold. Then `G = F(β)` lies in `Ext(F)`, `B(β)` is a level of `G` (`T5DenseTower.IsLevel`), and `β` is an element `b` of the level with `B(β) ⊆ F(b)`. -/
theorem exists_level_of_mem {B : IntermediateField k F} {t : F} (htr : Transcendental B t)
    (hadj : IntermediateField.adjoin B {t} = ⊤) {β : Ω} (hβh : β ∈ henselizationOver (F := F) W)
    (hβ : IsAlgebraic B β) (hM : HasPropertyM k (W.comap (algebraMap (krasnerLevel B β) Ω))) :
    ∃ G ∈ henselExt F W, ∃ V : IntermediateField k G, IsLevel W B t G V ∧
      ∃ b : V, (∀ z : V, (z : G) ∈ IntermediateField.adjoin F {(b : G)}) ∧
        algebraMap G Ω (algebraMap V G b) = β := by
  have hβF : IsIntegral F β := (hβ.tower_top F).isIntegral
  set G : IntermediateField F Ω := IntermediateField.adjoin F {β} with hGdef
  have hβG : β ∈ G := IntermediateField.mem_adjoin_simple_self F β
  have hG : G ∈ henselExt F W :=
    ⟨IntermediateField.adjoin.finiteDimensional hβF, IntermediateField.adjoin_simple_le_iff.2 hβh⟩
  set E : IntermediateField B Ω := IntermediateField.adjoin B {β} with hEdef
  set L : IntermediateField k Ω := krasnerLevel B β with hLdef
  have hβL : β ∈ L := IntermediateField.mem_adjoin_simple_self B β
  have hEG : E ≤ G.restrictScalars B := IntermediateField.adjoin_simple_le_iff.2 hβG
  have hLG : ∀ z ∈ L, z ∈ G := fun z hz => hEG hz
  have hB : ∀ x : B, algebraMap F Ω x ∈ L := fun x => E.algebraMap_mem x
  -- The element `t` is transcendental over `B(β)`.
  have hTB : Transcendental B (algebraMap F Ω t) :=
    (transcendental_algebraMap_iff (algebraMap F Ω).injective).2 htr
  have hEalg : Algebra.IsAlgebraic B E := IntermediateField.isAlgebraic_adjoin_simple hβ.isIntegral
  have hTE : Transcendental E (algebraMap F Ω t) := fun h => hTB (h.restrictScalars B)
  have hTL : Transcendental L (algebraMap F Ω t) := hTE
  -- The field `F(β)` lies in `B(β)(t)`.
  set K' : IntermediateField L Ω := IntermediateField.adjoin L {algebraMap F Ω t} with hK'
  have hTK : algebraMap F Ω t ∈ K' := IntermediateField.mem_adjoin_simple_self L _
  have hLK : ∀ z ∈ L, z ∈ K' := fun z hz => K'.algebraMap_mem ⟨z, hz⟩
  have haevK : ∀ r : B[X], aeval (algebraMap F Ω t) r ∈ K' := by
    intro r
    rw [aeval_eq_sum_range]
    refine K'.sum_mem fun n _ => ?_
    rw [Algebra.smul_def]
    exact K'.mul_mem (hLK _ (E.algebraMap_mem _)) (pow_mem hTK n)
  have hFK : ∀ f : F, algebraMap F Ω f ∈ K' := by
    intro f
    have hf : f ∈ IntermediateField.adjoin B {t} := by
      rw [hadj]
      exact IntermediateField.mem_top
    obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff B _).1 hf
    rw [map_div₀, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply]
    exact K'.div_mem (haevK r) (haevK q)
  have hGK : G.toSubfield ≤ K'.toSubfield := by
    rw [hGdef, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro z (⟨f, rfl⟩ | hz)
    · exact hFK f
    · rw [Set.mem_singleton_iff.1 hz]
      exact hLK β hβL
  have hlev : IsLevel W B t G (L.comap (IsScalarTower.toAlgHom k G Ω)) :=
    isLevel_of_le L hLG hB hTL (fun z hz => hGK hz) hM
  -- The element `b = β`.
  refine ⟨G, hG, _, hlev, ⟨⟨β, hβG⟩, hβL⟩, fun z => ?_, rfl⟩
  have hz : ((z : G) : Ω) ∈ Algebra.adjoin F {β} := by
    have hz : ((z : G) : Ω) ∈ G := (z : G).2
    change ((z : G) : Ω) ∈ IntermediateField.adjoin F {β} at hz
    rwa [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβF.isAlgebraic] at hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨H, hH⟩ := hz
  have hzH : (z : G) = aeval (⟨β, hβG⟩ : G) H := by
    apply Subtype.ext
    rw [← hH]
    exact aeval_algHom_apply G.val (⟨β, hβG⟩ : G) H
  rw [hzH]
  apply IntermediateField.algebra_adjoin_le_adjoin
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨H, rfl⟩

/-- **A Krasner tower from approximations** (Volume 9 of the handbook: Definition 9.96.1, (R0), (R1) and (R4), Lemma 9.96.3 and Theorem 4.1.1). Let `t ∈ F` be transcendental over `B ⊆ F` with `F = B(t)`. If `t` has algebraic approximations in `F^h` (`HasKrasnerApprox`) and the fields `B(β)` have the property M (`LevelsHavePropertyM`), then `t` has a Krasner tower (`T5QFLevelState.IsKrasnerTower`). -/
theorem isKrasnerTower_of_hasKrasnerApprox {B : IntermediateField k F} {t : F}
    (htr : Transcendental B t) (hadj : IntermediateField.adjoin B {t} = ⊤)
    (happrox : HasKrasnerApprox W B t) (hM : LevelsHavePropertyM k W B) :
    IsKrasnerTower W B t := by
  intro y hy
  obtain ⟨β, hβh, hβ, hlt⟩ := happrox y hy
  obtain ⟨G, hG, V, hlev, b, hbF, hb⟩ := exists_level_of_mem htr hadj hβh hβ (hM β hβh hβ)
  exact ⟨G, hG, V, hlev, b, hbF, by rw [hb]; exact hlt⟩

variable (W) in
/-- **A Krasner tower with (R3)** (Volume 9 of the handbook: Definition 9.96.1, (R0), (R1), (R3) and (R4), with Lemma 9.96.3 and Lemma 9.96.6, part 2). As `T5QFLevelState.IsKrasnerTower`, and `v(t - b) > v(β₁ - β₂)` for any two distinct roots `β₁ ≠ β₂` of the minimal polynomial of `b` over `F`. This is the inequality `v(t - b) > κ` of (R3), with `κ` bounded by Lemma 9.96.6, part 2. This is a named statement, not an axiom. -/
def IsKrasnerTowerKappa (B : IntermediateField k F) (t : F) : Prop :=
  ∀ y : Ω, y ≠ 0 → ∃ G ∈ henselExt F W, ∃ V : IntermediateField k G, IsLevel W B t G V ∧
    ∃ b : V, (∀ z : V, (z : G) ∈ IntermediateField.adjoin F {(b : G)}) ∧
      W.valuation (algebraMap F Ω t - algebraMap G Ω (algebraMap V G b)) < W.valuation y ∧
      ∀ β₁ β₂ : Ω, aeval β₁ (minpoly F (algebraMap G Ω (algebraMap V G b))) = 0 →
        aeval β₂ (minpoly F (algebraMap G Ω (algebraMap V G b))) = 0 → β₁ ≠ β₂ →
        W.valuation (algebraMap F Ω t - algebraMap G Ω (algebraMap V G b)) <
          W.valuation (β₁ - β₂)

/-- A Krasner tower with (R3) is a Krasner tower. Forget (R3). -/
theorem IsKrasnerTowerKappa.isKrasnerTower {B : IntermediateField k F} {t : F}
    (h : IsKrasnerTowerKappa W B t) : IsKrasnerTower W B t := by
  intro y hy
  obtain ⟨G, hG, V, hlev, b, hbF, hb, -⟩ := h y hy
  exact ⟨G, hG, V, hlev, b, hbF, hb⟩

/-- **A Krasner tower with (R3) from approximations** (Volume 9 of the handbook: Definition 9.96.1, Lemmas 9.96.3 and 9.96.6, and Theorem 4.1.1). As `isKrasnerTower_of_hasKrasnerApprox`, with (R3). -/
theorem isKrasnerTowerKappa_of_hasKrasnerApproxKappa {B : IntermediateField k F} {t : F}
    (htr : Transcendental B t) (hadj : IntermediateField.adjoin B {t} = ⊤)
    (happrox : HasKrasnerApproxKappa W B t) (hM : LevelsHavePropertyM k W B) :
    IsKrasnerTowerKappa W B t := by
  intro y hy
  obtain ⟨β, hβh, hβ, hlt, hpair⟩ := happrox y hy
  obtain ⟨G, hG, V, hlev, b, hbF, hb⟩ := exists_level_of_mem htr hadj hβh hβ (hM β hβh hβ)
  exact ⟨G, hG, V, hlev, b, hbF, by rw [hb]; exact hlt, by rw [hb]; exact hpair⟩

end Level

/-! ### The level with the bound `v(π) ≥ κ` -/

section Kappa

/-- **The level with the bound `v(π) ≥ κ`** (Volume 9 of the handbook: Construction 9.96.9, Steps 2 and 3, with Lemma 9.96.6, part 2). The level `T5QFChartSplit.IsQFLevel`, and `v(π) ≥ v(β₁ - β₂)` (in additive notation) for any two distinct roots `β₁ ≠ β₂` of `Φ`. So the numbers `π/(β₁ - β₂)` of Construction 9.96.9, Step 5, have value `≥ 0`. -/
def IsQFLevelKappa (W : ValuationSubring Ω) (S : Finset F) {G : IntermediateField F Ω}
    (V : IntermediateField k G) (Φ : F[X]) (roots : Finset Ω) (b : V) (t₁ π : F) (ω : G)
    (πV : V) (num den : F → V[X]) : Prop :=
  IsQFLevel W S V Φ roots b t₁ π ω πV num den ∧
    ∀ β₁ ∈ roots, ∀ β₂ ∈ roots, β₁ ≠ β₂ →
      W.valuation (algebraMap F Ω π) ≤ W.valuation (β₁ - β₂)

/-- **Construction 9.96.9, Step 3, as stated: `v(π) ≥ κ`.** For each root `β ≠ b` of `Φ`, `v(π) ≥ v(b - β)` in additive notation. -/
theorem IsQFLevelKappa.le_sub_root {S : Finset F} {G : IntermediateField F Ω}
    {V : IntermediateField k G} {Φ : F[X]} {roots : Finset Ω} {b : V} {t₁ π : F} {ω : G}
    {πV : V} {num den : F → V[X]} (h : IsQFLevelKappa W S V Φ roots b t₁ π ω πV num den)
    {β : Ω} (hβ : β ∈ roots) (hne : β ≠ ((b : G) : Ω)) :
    W.valuation (algebraMap F Ω π) ≤ W.valuation (((b : G) : Ω) - β) :=
  h.2 _ h.1.2.2.2.1 _ hβ (Ne.symm hne)

omit [Algebra k Ω] [IsScalarTower k F Ω] in
/-- **The roots of `Φ` are the roots of the minimal polynomial.** If `Φ` is monic and irreducible over `F` and is the product of the factors `X - β` over a finite set `roots ∋ b`, then each `β ∈ roots` is a root of the minimal polynomial of `b` over `F`. -/
theorem aeval_minpoly_of_mem_roots {Φ : F[X]} {roots : Finset Ω} {b : Ω} (hmon : Φ.Monic)
    (hirr : Irreducible Φ) (hmap : Φ.map (algebraMap F Ω) = ∏ β ∈ roots, (X - C β))
    (hb : b ∈ roots) {β : Ω} (hβ : β ∈ roots) : aeval β (minpoly F b) = 0 := by
  have hev : ∀ x ∈ roots, aeval x Φ = 0 := by
    intro x hx
    rw [aeval_def, ← eval_map, hmap, eval_prod]
    exact Finset.prod_eq_zero hx (by rw [eval_sub, eval_X, eval_C, sub_self])
  rw [← minpoly.eq_of_irreducible_of_monic hirr (hev b hb) hmon]
  exact hev β hβ

/-- **The level with `v(π) ≥ κ`** (Volume 9 of the handbook: Construction 9.96.9, Steps 1, 2 and 3, with Theorem 9.85.14, Step 2, and Lemma 9.96.6, part 2). Let `t ∈ F` be transcendental over `B ⊆ F` with `F = B(t)`, let `Ω` be algebraically closed, and let `t` have a Krasner tower with (R3) (`IsKrasnerTowerKappa`). Let the values of `B` be dense: between two values `v(y₁) < v(y₂)` with `y₁ ≠ 0` (multiplicative notation) lies the value of an element of `B`. Then for each finite set `S ⊆ F^×` there is a level with the bound `v(π) ≥ κ` (`IsQFLevelKappa`), on a field `G ∈ Ext(F)` and a level `V` of `G`.

The density hypothesis is the missing hypothesis of the bound: the handbook takes a monomial `π ∈ K_0` with `κ ≤ v(π) < v(t - b)`, which exists because `Γ` is dense. The proof is the proof of `T5QFLevelState.exists_isQFLevel`, with the order of the choices of the handbook: first the bound `γ₁`, then `b` with `v(t - b) < γ₁` (Step 2), then `π` with `v(t - b) < v(π) < γ₁` and `v(π) < v(β₁ - β₂)` for all pairs of distinct roots (Step 3). -/
theorem exists_isQFLevelKappa [IsAlgClosed Ω] (B : IntermediateField k F) {t : F}
    (htr : Transcendental B t) (hadj : IntermediateField.adjoin B {t} = ⊤)
    (hdense : ∀ y₁ y₂ : Ω, y₁ ≠ 0 → W.valuation y₁ < W.valuation y₂ → ∃ π : B,
      W.valuation y₁ < W.valuation (algebraMap F Ω π) ∧
        W.valuation (algebraMap F Ω π) < W.valuation y₂)
    (htower : IsKrasnerTowerKappa W B t) (S : Finset F) (hS : ∀ s ∈ S, s ≠ 0) :
    ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (Φ : F[X]) (roots : Finset Ω) (b : V)
      (π : F) (ω : G) (πV : V) (num den : F → V[X]),
      IsQFLevelKappa W S V Φ roots b t π ω πV num den ∧ IsLevel W B t G V := by
  classical
  set ψ : B →+* Ω := (algebraMap F Ω).comp (algebraMap B F) with hψ
  set T := algebraMap F Ω t with hT
  -- Step 1: the elements of `S` as quotients of polynomials over `B`.
  have hrep : ∀ s : F, ∃ r q : B[X], s = aeval t r / aeval t q := by
    intro s
    have hs : s ∈ IntermediateField.adjoin B {t} := by
      rw [hadj]
      exact IntermediateField.mem_top
    rw [IntermediateField.mem_adjoin_simple_iff] at hs
    exact hs
  choose num den hnd using hrep
  have hev0 : ∀ H : B[X], H ≠ 0 → aeval t H ≠ 0 := fun H hH h => htr ⟨H, hH, h⟩
  have hnum0 : ∀ s ∈ S, num s ≠ 0 := by
    intro s hs h
    apply hS s hs
    rw [hnd s, h, map_zero, zero_div]
  have hden0 : ∀ s ∈ S, den s ≠ 0 := by
    intro s hs h
    apply hS s hs
    rw [hnd s, h, map_zero, div_zero]
  set Ps : Finset B[X] := S.image num ∪ S.image den with hPs
  have hPs0 : ∀ Q ∈ Ps, Q ≠ 0 := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hQ
      exact hnum0 s hs
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hQ
      exact hden0 s hs
  -- Step 2: the approximation.
  have hDT : ∀ H : B[X], (H.map ψ).eval T = algebraMap F Ω (aeval t H) := by
    intro H
    rw [eval_map, aeval_def, hom_eval₂]
  have hDT0 : ∀ H : B[X], H ≠ 0 → (H.map ψ).eval T ≠ 0 := by
    intro H hH
    rw [hDT]
    exact (_root_.map_ne_zero _).mpr (hev0 H hH)
  set N := Ps.sup natDegree with hN
  let p : B[X] × ℕ → W.ValueGroup → Prop := fun Qi γ => hasseDeriv Qi.2 Qi.1 ≠ 0 →
    (∀ y : Ω, W.valuation (y - T) < γ → W.valuation (((hasseDeriv Qi.2 Qi.1).map ψ).eval y) =
      W.valuation (((hasseDeriv Qi.2 Qi.1).map ψ).eval T)) ∧
    (1 ≤ Qi.2 → γ * W.valuation (((hasseDeriv Qi.2 Qi.1).map ψ).eval T) ≤
      W.valuation ((Qi.1.map ψ).eval T))
  have hpmono : ∀ Qi γ γ', γ' ≤ γ → p Qi γ → p Qi γ' := by
    intro Qi γ γ' hγ hp hne
    obtain ⟨h1, h2⟩ := hp hne
    exact ⟨fun y hy => h1 y (hy.trans_le hγ),
      fun hi => le_trans (mul_le_mul_of_nonneg_right hγ zero_le) (h2 hi)⟩
  obtain ⟨γ₁, hγ₁0, hγ₁1, hγ₁⟩ := exists_common_bound (Ps ×ˢ Finset.range (N + 1)) p hpmono
    (by
      rintro ⟨Q, i⟩ hQi
      have hQ : Q ∈ Ps := (Finset.mem_product.mp hQi).1
      by_cases hne : hasseDeriv i Q = 0
      · exact ⟨1, one_ne_zero, fun h => absurd hne h⟩
      have hD0 := hDT0 _ hne
      have hQ0 := hDT0 _ (hPs0 Q hQ)
      obtain ⟨γc, hγc0, hγc⟩ := exists_valuation_eval_eq W.valuation _ hD0
      have hv0 : W.valuation (((hasseDeriv i Q).map ψ).eval T) ≠ 0 :=
        (W.valuation.ne_zero_iff).mpr hD0
      have hvQ0 : W.valuation ((Q.map ψ).eval T) ≠ 0 := (W.valuation.ne_zero_iff).mpr hQ0
      refine ⟨min γc (W.valuation ((Q.map ψ).eval T) /
        W.valuation (((hasseDeriv i Q).map ψ).eval T)), ?_, fun _ => ⟨fun y hy => ?_, fun _ => ?_⟩⟩
      · rcases min_choice γc (W.valuation ((Q.map ψ).eval T) /
          W.valuation (((hasseDeriv i Q).map ψ).eval T)) with h | h <;> rw [h]
        · exact hγc0
        · exact div_ne_zero hvQ0 hv0
      · exact hγc y (hy.trans_le (min_le_left _ _))
      · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le) ?_
        exact ((le_div_iff₀ (zero_lt_iff.mpr hv0)).mp le_rfl))
  have hall : ∀ Q ∈ Ps, ∀ i, p (Q, i) γ₁ := by
    intro Q hQ i
    by_cases hi : i ∈ Finset.range (N + 1)
    · exact hγ₁ (Q, i) (Finset.mem_product.mpr ⟨hQ, hi⟩)
    · intro hne
      exfalso
      apply hne
      rw [Finset.mem_range, not_lt] at hi
      have hdeg : Q.natDegree ≤ N := Finset.le_sup (f := natDegree) hQ
      exact hasseDeriv_eq_zero_of_lt_natDegree Q i (by omega)
  obtain ⟨y₁, hy₁⟩ := W.valuation_surjective γ₁
  have hy₁0 : y₁ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy₁
    exact hγ₁0 hy₁.symm
  -- Step 2 of Construction 9.96.9: the level `b` with `v(t - b) < γ₁`.
  obtain ⟨G, hG, V, hlev, b, hbF, hb₁, hpair⟩ := htower y₁ hy₁0
  rw [hy₁] at hb₁
  set yb := algebraMap G Ω (algebraMap V G b) with hyb
  obtain ⟨Φ, roots, hmon, hirr, hmap, hroot⟩ := exists_minpoly_of_mem_henselExt hG (b : G)
  have hroots : ∀ β ∈ roots, aeval β (minpoly F yb) = 0 :=
    fun β hβ => aeval_minpoly_of_mem_roots hmon hirr hmap hroot hβ
  -- Step 3: the element `π` with `v(t - b) < v(π) < γ₁` and `v(π) < v(β₁ - β₂)`.
  set Y : Finset Ω := insert y₁ (((roots ×ˢ roots).filter (fun p => p.1 ≠ p.2)).image
    (fun p => p.1 - p.2)) with hY
  obtain ⟨y₂, hy₂Y, hy₂min⟩ := Finset.exists_min_image Y (fun y => W.valuation y)
    ⟨y₁, Finset.mem_insert_self _ _⟩
  have hTb0 : T - yb ≠ 0 := by
    intro h
    apply hlev.transcendental
    have : algebraMap F G t = algebraMap V G b := by
      apply (algebraMap G Ω).injective
      exact sub_eq_zero.1 h
    rw [this]
    exact isAlgebraic_algebraMap b
  have hlt₂ : W.valuation (T - yb) < W.valuation y₂ := by
    rcases Finset.mem_insert.1 hy₂Y with h | hy₂
    · rw [h, hy₁]
      exact hb₁
    · obtain ⟨⟨β₁, β₂⟩, hp, rfl⟩ := Finset.mem_image.1 hy₂
      obtain ⟨hp, hne⟩ := Finset.mem_filter.1 hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
      exact hpair β₁ β₂ (hroots β₁ h₁) (hroots β₂ h₂) hne
  obtain ⟨π, hπ1, hπ2⟩ := hdense (T - yb) y₂ hTb0 hlt₂
  have hπv : W.valuation (ψ π) < γ₁ := by
    rw [← hy₁]
    exact hπ2.trans_le (hy₂min y₁ (Finset.mem_insert_self _ _))
  have hb : W.valuation (T - yb) < W.valuation (ψ π) := hπ1
  have hvπ0 : W.valuation (ψ π) ≠ 0 := (lt_of_le_of_lt zero_le hπ1).ne'
  have hψπ : ψ π ≠ 0 := fun h => hvπ0 (by rw [h, map_zero])
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact hψπ (map_zero ψ)
  have hpairπ : ∀ β₁ ∈ roots, ∀ β₂ ∈ roots, β₁ ≠ β₂ →
      W.valuation (algebraMap F Ω π) ≤ W.valuation (β₁ - β₂) := by
    intro β₁ h₁ β₂ h₂ hne
    refine (hπ2.trans_le (hy₂min _ (Finset.mem_insert_of_mem ?_))).le
    exact Finset.mem_image.2
      ⟨(β₁, β₂), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h₁, h₂⟩, hne⟩, rfl⟩
  set φ := levelMap hlev.map_mem with hφ
  have hclose : W.valuation (yb - T) < γ₁ := by
    rw [Valuation.map_sub_swap]
    exact hb.trans hπv
  have hval : ∀ Q ∈ Ps, ∀ i, hasseDeriv i Q ≠ 0 →
      W.valuation (((hasseDeriv i Q).map ψ).eval yb) =
        W.valuation (((hasseDeriv i Q).map ψ).eval T) :=
    fun Q hQ i hne => ((hall Q hQ i) hne).1 yb hclose
  have happrox : ∀ Q ∈ Ps, IsApprox (W.comap (algebraMap G Ω)) (Q.map φ) b (φ π) := by
    intro Q hQ
    have hQ0 : hasseDeriv 0 Q ≠ 0 := by rw [hasseDeriv_zero']; exact hPs0 Q hQ
    have hQb := hval Q hQ 0 hQ0
    rw [hasseDeriv_zero'] at hQb
    have hQb0 : W.valuation ((Q.map ψ).eval yb) ≠ 0 := by
      rw [hQb]
      exact (W.valuation.ne_zero_iff).mpr (hDT0 Q (hPs0 Q hQ))
    refine ⟨fun h => hQb0 ?_, fun i hi => ?_⟩
    · rw [← algebraMap_eval_map_levelMap hlev.map_mem, h, map_zero, map_zero, map_zero]
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ← ValuationSubring.valuation_le_one_iff]
    by_cases hne : hasseDeriv i Q = 0
    · rw [approxCoeff, hasseDeriv_map, hne, Polynomial.map_zero, eval_zero, zero_mul, zero_div,
        map_zero, map_zero, map_zero]
      exact zero_le
    have hcoe : algebraMap G Ω (algebraMap V G (approxCoeff (Q.map φ) b (φ π) i)) =
        ((hasseDeriv i Q).map ψ).eval yb * ψ π ^ i / (Q.map ψ).eval yb := by
      rw [approxCoeff, hasseDeriv_map, map_div₀, map_mul, map_pow, map_div₀, map_mul, map_pow,
        algebraMap_eval_map_levelMap hlev.map_mem, algebraMap_eval_map_levelMap hlev.map_mem]
      rfl
    rw [hcoe, map_div₀, map_mul, map_pow, hval Q hQ i hne, hQb,
      div_le_iff₀ (zero_lt_iff.mpr ((W.valuation.ne_zero_iff).mpr (hDT0 Q (hPs0 Q hQ)))), one_mul]
    have hπ1 : W.valuation (ψ π) ≤ 1 := (hπv.trans_le hγ₁1).le
    calc W.valuation (((hasseDeriv i Q).map ψ).eval T) * W.valuation (ψ π) ^ i
        ≤ W.valuation (((hasseDeriv i Q).map ψ).eval T) * γ₁ :=
          mul_le_mul_of_nonneg_left ((pow_le_of_le_one zero_le hπ1 (by omega)).trans hπv.le)
            zero_le
      _ = γ₁ * W.valuation (((hasseDeriv i Q).map ψ).eval T) := mul_comm _ _
      _ ≤ W.valuation ((Q.map ψ).eval T) := ((hall Q hQ i) hne).2 hi
  have hφπ : φ π ≠ 0 := by
    intro h
    apply hψπ
    have : algebraMap G Ω (algebraMap V G (φ π)) = ψ π := rfl
    rw [← this, h, map_zero, map_zero]
  have hπG : algebraMap V G (φ π) ≠ 0 := (_root_.map_ne_zero _).mpr hφπ
  -- The element `ω = (t - b) / π`.
  set ω : G := (algebraMap F G t - algebraMap V G b) / algebraMap V G (φ π) with hω
  have hlin : aeval ω (C b + C (φ π) * X) = algebraMap F G t := by
    rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, hω]
    field_simp
    ring
  have hw : (W.comap (algebraMap G Ω)).valuation ω < 1 := by
    rw [valuation_comap_lt_one_iff, hω, map_div₀, map_sub, Valuation.map_div]
    change W.valuation (T - yb) / W.valuation (ψ π) < 1
    rw [div_lt_iff₀ (zero_lt_iff.mpr hvπ0), one_mul]
    exact hb
  have htrω : Transcendental V ω := by
    have h := hlev.transcendental
    rw [← hlin] at h
    exact (transcendental_aeval_iff.1 h).1
  have hgen : ∀ z : G, ∃ p q : V[X], z = aeval ω p / aeval ω q := by
    intro z
    have hz : z ∈ IntermediateField.adjoin V {algebraMap F G t} := by
      rw [hlev.adjoin_eq]
      exact IntermediateField.mem_top
    obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 hz
    exact ⟨r.comp (C b + C (φ π) * X), q.comp (C b + C (φ π) * X), by
      rw [aeval_comp, aeval_comp, hlin]⟩
  -- The polynomial in `b`.
  have hbV : ∀ z : V, ∃ H : F[X], (z : G) = aeval (b : G) H := by
    have := hG.1
    have hbi : IsIntegral F (b : G) := IsIntegral.of_finite F _
    intro z
    have hz := hbF z
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hbi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨H, hH⟩ := hz
    exact ⟨H, hH.symm⟩
  have hπF : (π : F) ≠ 0 := fun h => hπ0 (Subtype.ext h)
  refine ⟨G, hG, V, Φ, roots, b, π, ω, φ π, fun s => (num s).map φ, fun s => (den s).map φ,
    ⟨⟨hmon, hirr, hmap, hroot, hπF, ?_, htrω, hgen, hw, hbV, rfl, ?_, ?_, ?_⟩, hpairπ⟩, hlev⟩
  · show algebraMap F G t = algebraMap V G b + algebraMap V G (φ π) * ω
    rw [← hlin, map_add, map_mul, aeval_C, aeval_C, aeval_X]
  · intro s _
    rw [aeval_map_levelMap, aeval_map_levelMap, ← map_div₀, ← hnd s]
  · intro s hs
    exact happrox _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
  · intro s hs
    exact happrox _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))

end Kappa

/-! ### The charts of a level -/

section Chart

variable (W) in
/-- **The chart of a level** (Volume 9 of the handbook: Corollary 3.58.15, parts 1, 2 and 4, as Construction 9.96.9, Steps 9 to 12, and Proposition 9.96.10, part 1, use it). For each state `(A, D)` of `V` there are a subfield `E ⊆ V` whose elements come from `F`, an element `ξ ∈ V` transcendental over `E` with `V = E(ξ)` and `v(ξ) > 0` (additive notation), and a state `(R_K, y)` of `E` such that `y` is a regular system of parameters of `R_K`, with this property: the chart `R_V = R_K[ξ]_{(𝔪_K, ξ)}` (`T5PolynomialChart.IsPolynomialChart`) contains `A`, each element of `D` is a monomial of `(R_V, y)`, and the predicate `P` holds. In the handbook `E = K_0`, `ξ = (z - c)/μ`, and `D_K ⊆ y`. The predicate `P` is the predicate of `T5QFLevelState.IsQFChartRefinement`. This is a named statement, not an axiom. -/
def IsLevelChart {G : IntermediateField F Ω} (V : IntermediateField k G)
    (P : ∀ RV : Subalgebra k V, Finset RV → RV → Prop) : Prop :=
  ∀ (A : Subalgebra k V) (D : Finset A),
    IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) A D →
    ∃ E : IntermediateField k V, (∀ e : E, ∃ f : F, algebraMap F G f = ((e : V) : G)) ∧
      ∃ ξ : V, Transcendental E ξ ∧ (∀ z : V, ∃ p q : E[X], z = aeval ξ p / aeval ξ q) ∧
        ((W.comap (algebraMap G Ω)).comap (algebraMap V G)).valuation ξ < 1 ∧
        ∃ (RK : Subalgebra k E) (_ : IsLocalRing RK) (y : Finset RK),
          IsState (((W.comap (algebraMap G Ω)).comap (algebraMap V G)).comap
            (algebraMap E V)) RK y ∧ IsRegularSystemOfParameters y ∧
          ∀ (T : Subalgebra k V) (_ : IsLocalRing T) (ι : RK →+* T) (hξ : ξ ∈ T),
            (∀ a : RK, (ι a : V) = algebraMap E V a) → IsPolynomialChart RK ξ T →
            A ≤ T ∧ (∀ x ∈ D, IsMonomial T (y.image ι) (x : V)) ∧ P T (y.image ι) ⟨ξ, hξ⟩

/-- **`IsQFChartRefinement` from the chart of a level** (Volume 9 of the handbook: Corollary 3.58.15 and Proposition 9.96.10, part 1). The chart `R_V = R_K[ξ]_{(𝔪_K, ξ)}` of `IsLevelChart` is a regular local ring with the regular system of parameters `(y, ξ)`, and `(R_V, y)` is a state (`T5PolynomialChart.exists_polynomialChart`). The element `ξ` is not in `y`, since `ξ` is transcendental over `E ∋ y`. The elements of `y` come from `F`. -/
theorem isQFChartRefinement_of_isLevelChart {G : IntermediateField F Ω}
    {V : IntermediateField k G} {P : ∀ RV : Subalgebra k V, Finset RV → RV → Prop}
    (h : IsLevelChart W V P) : IsQFChartRefinement W V P := by
  intro A D hA
  obtain ⟨E, hEF, ξ, hξtr, hgen, hξv, RK, hloc, y, hRK, hy, hlater⟩ := h A D hA
  obtain ⟨T, hTloc, ι, hξT, hι, hchart, hstate, hrsop, -⟩ :=
    exists_polynomialChart (E := E) hξtr hgen hξv hRK
  obtain ⟨hAT, hmono, hP⟩ := hlater T hTloc ι hξT hι hchart
  have hrs : IsRegularSystemOfParameters (insert ⟨ξ, hξT⟩ (y.image ι)) := (hrsop y hy).1
  have hwu : (⟨ξ, hξT⟩ : T) ∉ y.image ι := by
    intro hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hmem
    have hξa : ξ = algebraMap E V a := by
      rw [← hι a, ha]
    exact hξtr (hξa ▸ isAlgebraic_algebraMap (a : E))
  have hstate' : IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) T (y.image ι) := by
    obtain ⟨hreg, hfin, hfrac, hTV, hdom, -⟩ := hstate
    refine ⟨hreg, hfin, hfrac, hTV, hdom, {⟨ξ, hξT⟩}, Finset.disjoint_singleton_right.2 hwu, ?_⟩
    convert hrs using 1
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨T, hTloc, y.image ι, ⟨ξ, hξT⟩, ⟨hstate', hAT, hmono⟩, hrs, hwu, ?_, hP⟩
  intro z hz
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
  rw [hι a]
  exact hEF a

end Chart

/-! ### The level with the bound and the state together -/

section Both

/-- **The level with `v(π) ≥ κ` and the state** (Volume 9 of the handbook: Construction 9.96.9, Steps 1 to 12, Theorem 9.85.14, Steps 2 and 3, Lemma 9.96.6, part 2, and Lemma 9.100.5, parts 1 and 2). Under the hypotheses of `exists_isQFLevelKappa`, let the charts of each level refine each state (`IsLevelChart`, with a predicate `P` that may depend on the level). Then for each finite set `S ⊆ F^×` there are a field `G ∈ Ext(F)` and a level with `IsQFLevelKappa`, and for this level a state with `IsQFState` for `Σ_V` and with `P`. -/
theorem exists_isQFLevelKappa_isQFState [IsAlgClosed Ω] (B : IntermediateField k F) {t : F}
    (htr : Transcendental B t) (hadj : IntermediateField.adjoin B {t} = ⊤)
    (hdense : ∀ y₁ y₂ : Ω, y₁ ≠ 0 → W.valuation y₁ < W.valuation y₂ → ∃ π : B,
      W.valuation y₁ < W.valuation (algebraMap F Ω π) ∧
        W.valuation (algebraMap F Ω π) < W.valuation y₂)
    (htower : IsKrasnerTowerKappa W B t)
    {P : ∀ (G : IntermediateField F Ω) (V : IntermediateField k G) (RV : Subalgebra k V),
      Finset RV → RV → Prop}
    (hchart : ∀ G ∈ henselExt F W, ∀ V : IntermediateField k G, IsLevel W B t G V →
      IsLevelChart W V (P G V))
    (S : Finset F) (hS : ∀ s ∈ S, s ≠ 0) :
    ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (Φ : F[X]) (roots : Finset Ω) (b : V)
      (π : F) (ω : G) (πV : V) (num den : F → V[X]),
      IsQFLevelKappa W S V Φ roots b t π ω πV num den ∧
      ∃ (RV : Subalgebra k V) (_ : IsLocalRing RV) (u : Finset RV) (wV : RV),
        IsQFState W RV u wV (sigmaV S num den b πV) ∧ P G V RV u wV := by
  obtain ⟨G, hG, V, Φ, roots, b, π, ω, πV, num, den, hlevel, hlev⟩ :=
    exists_isQFLevelKappa B htr hadj hdense htower S hS
  have hsig : ∀ x ∈ sigmaV S num den b πV, x ≠ 0 :=
    ne_zero_of_mem_sigmaV (fun s hs => (hlevel.1.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1)
      (fun s hs => (hlevel.1.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs).1)
  exact ⟨G, hG, V, Φ, roots, b, π, ω, πV, num, den, hlevel,
    exists_isQFState hlev.hasPropertyM
      (isQFChartRefinement_of_isLevelChart (hchart G hG V hlev)) hsig⟩

/-- **The level with `v(π) ≥ κ` and the state, from the smallest named statements** (Volume 9 of the handbook: Definition 9.96.1, Lemmas 9.96.3 and 9.96.6, Construction 9.96.9, Theorem 4.1.1 and Corollary 3.58.15). The conclusion of `exists_isQFLevelKappa_isQFState` holds under `HasKrasnerApproxKappa` (the tower, with (R3)), `LevelsHavePropertyM` (Theorem 4.1.1) and `IsLevelChart` (Corollary 3.58.15). -/
theorem exists_isQFLevelKappa_isQFState_of_approx [IsAlgClosed Ω] (B : IntermediateField k F)
    {t : F} (htr : Transcendental B t) (hadj : IntermediateField.adjoin B {t} = ⊤)
    (hdense : ∀ y₁ y₂ : Ω, y₁ ≠ 0 → W.valuation y₁ < W.valuation y₂ → ∃ π : B,
      W.valuation y₁ < W.valuation (algebraMap F Ω π) ∧
        W.valuation (algebraMap F Ω π) < W.valuation y₂)
    (happrox : HasKrasnerApproxKappa W B t) (hM : LevelsHavePropertyM k W B)
    {P : ∀ (G : IntermediateField F Ω) (V : IntermediateField k G) (RV : Subalgebra k V),
      Finset RV → RV → Prop}
    (hchart : ∀ G ∈ henselExt F W, ∀ V : IntermediateField k G, IsLevel W B t G V →
      IsLevelChart W V (P G V))
    (S : Finset F) (hS : ∀ s ∈ S, s ≠ 0) :
    ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (Φ : F[X]) (roots : Finset Ω) (b : V)
      (π : F) (ω : G) (πV : V) (num den : F → V[X]),
      IsQFLevelKappa W S V Φ roots b t π ω πV num den ∧
      ∃ (RV : Subalgebra k V) (_ : IsLocalRing RV) (u : Finset RV) (wV : RV),
        IsQFState W RV u wV (sigmaV S num den b πV) ∧ P G V RV u wV :=
  exists_isQFLevelKappa_isQFState B htr hadj hdense
    (isKrasnerTowerKappa_of_hasKrasnerApproxKappa htr hadj happrox hM) hchart S hS

end Both

end T5KrasnerTower

end Singularity
