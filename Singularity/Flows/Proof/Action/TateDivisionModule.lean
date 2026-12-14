/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.TateDivision

/-!
# Division with bounds for restricted submodules

Let `(P, w)` be a field with an absolute value `w : P → ℝ≥0`, `K'` a subfield and `M` a set of
`d`-tuples of restricted series in finitely many variables over `P` with coefficients in `K'`,
closed under differences and under multiplication of all components by one monomial with
coefficient in `K'` (`Singularity.Arc.IsRestrictedSubmodule`). This file gives finitely many
members `g_β` of `M`, normalized at a position `β`, with all coefficients at most `1` and
coefficients at most some `ε < 1` above `β`, such that every leading position of a member of `M`
lies above some `β` (`Singularity.Arc.IsRestrictedSubmodule.exists_leading_generators`).

This is the first part of item T1 of the Tate package for Statement F (issue #1434), the module
form of `Singularity.Arc.IsRestrictedIdeal.exists_leading_generators`.

## The argument

A position is a pair `(μ, i)` of an exponent and a component, compared by the key
`toLex (m.toSyn μ, i)` for a monomial order `m`. A leading position of a nonzero tuple is a
position of a coefficient of largest absolute value, the largest one in the key among those
(`Singularity.Arc.IsLeadPosVec`). For each component `i`, Dickson's lemma gives finitely many
minimal exponents among the leading positions in component `i`. Dividing a member with that
leading position by its leading coefficient gives `g_β`, and restrictedness gives one `ε < 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

open scoped NNReal

noncomputable section

namespace Singularity

namespace Arc

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) {σ : Type*}

/-- The set `M` of `d`-tuples of series over `P` is a restricted submodule over the subfield
`K'`: the components of its members have coefficients in `K'` and are restricted for `w`, and `M`
is closed under differences and under multiplication of all components by a monomial with
coefficient in `K'`. -/
structure IsRestrictedSubmodule (K' : Subfield P) (d : ℕ)
    (M : Set (Fin d → MvPowerSeries σ P)) : Prop where
  coeff_mem : ∀ x ∈ M, ∀ i μ, coeff μ (x i) ∈ K'
  finite : ∀ x ∈ M, ∀ i, ∀ δ : ℝ≥0, 0 < δ → {μ | δ ≤ w (coeff μ (x i))}.Finite
  sub_mem : ∀ x ∈ M, ∀ y ∈ M, x - y ∈ M
  monomial_mul_mem : ∀ ν, ∀ c ∈ K', ∀ x ∈ M, (fun i => monomial ν c * x i) ∈ M

/-- The position `π = (μ, i)` is a leading position of the tuple `x` for the monomial order `m`:
the coefficient of `x i` at `μ` is not zero and has the largest absolute value among all
coefficients of all components, and `π` has the largest key `toLex (m.toSyn μ, i)` among the
positions with that absolute value. -/
def IsLeadPosVec (m : MonomialOrder σ) {d : ℕ} (x : Fin d → MvPowerSeries σ P)
    (π : (σ →₀ ℕ) × Fin d) : Prop :=
  coeff π.1 (x π.2) ≠ 0 ∧ (∀ ρ : (σ →₀ ℕ) × Fin d, w (coeff ρ.1 (x ρ.2)) ≤ w (coeff π.1 (x π.2))) ∧
    ∀ ρ : (σ →₀ ℕ) × Fin d, w (coeff ρ.1 (x ρ.2)) = w (coeff π.1 (x π.2)) →
      toLex (m.toSyn ρ.1, ρ.2) ≤ toLex (m.toSyn π.1, π.2)

/-- Division data for `M`: a finite set `B` of positions, members `g β` of `M` with coefficient
`1` at `β`, all coefficients at most `1` and coefficients at most `ε < 1` at positions of larger
key, such that every leading position of a member of `M` lies above some `β ∈ B` in the same
component. -/
structure IsDivisionData (m : MonomialOrder σ) {d : ℕ} (M : Set (Fin d → MvPowerSeries σ P))
    (B : Finset ((σ →₀ ℕ) × Fin d)) (g : (σ →₀ ℕ) × Fin d → Fin d → MvPowerSeries σ P)
    (ε : ℝ≥0) : Prop where
  lt_one : ε < 1
  mem : ∀ β ∈ B, g β ∈ M
  coeff_self : ∀ β ∈ B, coeff β.1 (g β β.2) = 1
  coeff_le_one : ∀ β ∈ B, ∀ i ρ, w (coeff ρ (g β i)) ≤ 1
  coeff_le_eps : ∀ β ∈ B, ∀ ρ : (σ →₀ ℕ) × Fin d,
    toLex (m.toSyn β.1, β.2) < toLex (m.toSyn ρ.1, ρ.2) → w (coeff ρ.1 (g β ρ.2)) ≤ ε
  lead : ∀ x ∈ M, ∀ π, IsLeadPosVec w m x π → ∃ β ∈ B, β.2 = π.2 ∧ β.1 ≤ π.1

variable {w}

/-- The positions where a tuple of restricted series has a coefficient of absolute value at least
`δ > 0` form a finite set. -/
theorem finite_pos_of_forall_finite {d : ℕ} {x : Fin d → MvPowerSeries σ P}
    (hx : ∀ i, ∀ δ : ℝ≥0, 0 < δ → {μ | δ ≤ w (coeff μ (x i))}.Finite) {δ : ℝ≥0} (hδ : 0 < δ) :
    {ρ : (σ →₀ ℕ) × Fin d | δ ≤ w (coeff ρ.1 (x ρ.2))}.Finite := by
  refine (Set.finite_iUnion fun i => (hx i δ hδ).prod (Set.finite_singleton i)).subset ?_
  rintro ⟨μ, i⟩ h
  exact Set.mem_iUnion.2 ⟨i, h, rfl⟩

/-- A tuple of restricted series with a nonzero coefficient has a leading position. -/
theorem exists_isLeadPosVec (m : MonomialOrder σ) {d : ℕ} {x : Fin d → MvPowerSeries σ P}
    (hx : ∀ i, ∀ δ : ℝ≥0, 0 < δ → {μ | δ ≤ w (coeff μ (x i))}.Finite)
    {ρ₀ : (σ →₀ ℕ) × Fin d} (h₀ : coeff ρ₀.1 (x ρ₀.2) ≠ 0) : ∃ π, IsLeadPosVec w m x π := by
  classical
  set v : (σ →₀ ℕ) × Fin d → ℝ≥0 := fun ρ => w (coeff ρ.1 (x ρ.2))
  set κ : (σ →₀ ℕ) × Fin d → m.syn ×ₗ Fin d := fun ρ => toLex (m.toSyn ρ.1, ρ.2)
  have hδ : 0 < v ρ₀ := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact h₀
  set S := (finite_pos_of_forall_finite hx hδ).toFinset
  have hS : S.Nonempty := ⟨ρ₀, by simp [S, v]⟩
  obtain ⟨ρ₁, hρ₁, hmax⟩ := S.exists_max_image v hS
  set T := S.filter (fun ρ => v ρ = v ρ₁)
  have hT : T.Nonempty := ⟨ρ₁, by simp [T, hρ₁]⟩
  obtain ⟨π, hπ, hmaxk⟩ := T.exists_max_image κ hT
  simp only [T, Finset.mem_filter] at hπ
  have h1 : v ρ₀ ≤ v ρ₁ := by simpa [S, v] using hρ₁
  have hle : ∀ ρ, v ρ ≤ v π := by
    intro ρ
    rw [hπ.2]
    by_cases hρ : ρ ∈ S
    · exact hmax ρ hρ
    · have : v ρ < v ρ₀ := by simpa [S, v] using hρ
      exact (this.trans_le h1).le
  refine ⟨π, ?_, hle, ?_⟩
  · intro h0
    have := hle ρ₀
    simp only [v, h0, Valuation.map_zero] at this
    exact hδ.not_ge this
  · intro ρ hρ
    apply hmaxk
    have hρS : ρ ∈ S := by
      simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      change v ρ₀ ≤ v ρ
      rw [show v ρ = v π from hρ, hπ.2]
      exact h1
    simp only [T, Finset.mem_filter]
    exact ⟨hρS, (show v ρ = v π from hρ).trans hπ.2⟩

namespace IsRestrictedSubmodule

variable {K' : Subfield P} {d : ℕ} {M : Set (Fin d → MvPowerSeries σ P)}

/-- **Normalized leading generators of a restricted submodule.** For a restricted submodule `M`
of `d`-tuples of series in finitely many variables and a monomial order, there are a finite set
`B` of positions, members `g β` of `M` and `ε` with `1/2 ≤ ε < 1` forming division data: `g β`
has coefficient `1` at `β`, all coefficients at most `1` and coefficients at most `ε` at
positions of larger key, and every leading position of a member of `M` lies above some
`β ∈ B` in the same component. -/
theorem exists_leading_generators [Finite σ] (m : MonomialOrder σ)
    (hM : IsRestrictedSubmodule w K' d M) :
    ∃ (B : Finset ((σ →₀ ℕ) × Fin d)) (g : (σ →₀ ℕ) × Fin d → Fin d → MvPowerSeries σ P)
      (ε : ℝ≥0), IsDivisionData w m M B g ε ∧ 1 / 2 ≤ ε := by
  classical
  let D : Fin d → Set (σ →₀ ℕ) := fun i => {μ | ∃ x ∈ M, IsLeadPosVec w m x (μ, i)}
  let Mn : Fin d → Set (σ →₀ ℕ) := fun i => {μ | Minimal (· ∈ D i) μ}
  have hMn : ∀ i, (Mn i).Finite := fun i =>
    (setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn
      (Set.isPWO_of_wellQuasiOrderedLE _)
  let Bs : Set ((σ →₀ ℕ) × Fin d) := ⋃ i, Mn i ×ˢ {i}
  have hBs : Bs.Finite := Set.finite_iUnion fun i => (hMn i).prod (Set.finite_singleton i)
  have hBD : ∀ β ∈ Bs, ∃ x ∈ M, IsLeadPosVec w m x β := by
    rintro ⟨b, i⟩ hβ
    simp only [Bs, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff] at hβ
    obtain ⟨j, hb, rfl⟩ := hβ
    exact hb.prop
  choose! G hGM hGL using hBD
  let g : (σ →₀ ℕ) × Fin d → Fin d → MvPowerSeries σ P :=
    fun β j => monomial 0 (coeff β.1 (G β β.2))⁻¹ * G β j
  have hcf : ∀ β j ρ, coeff ρ (g β j) = (coeff β.1 (G β β.2))⁻¹ * coeff ρ (G β j) :=
    fun β j ρ => by simp [g]
  have hgM : ∀ β ∈ Bs, g β ∈ M := fun β hβ =>
    hM.monomial_mul_mem _ _ (K'.inv_mem (hM.coeff_mem _ (hGM β hβ) β.2 β.1)) _ (hGM β hβ)
  have hg1 : ∀ β ∈ Bs, coeff β.1 (g β β.2) = 1 := fun β hβ => by
    rw [hcf]; exact inv_mul_cancel₀ (hGL β hβ).1
  have hpos : ∀ β ∈ Bs, 0 < w (coeff β.1 (G β β.2)) := fun β hβ => by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact (hGL β hβ).1
  have hgle : ∀ β ∈ Bs, ∀ j ρ, w (coeff ρ (g β j)) ≤ 1 := fun β hβ j ρ => by
    rw [hcf, Valuation.map_mul, map_inv₀, inv_mul_le_iff₀ (hpos β hβ), mul_one]
    exact (hGL β hβ).2.1 (ρ, j)
  have hglt : ∀ β ∈ Bs, ∀ ρ : (σ →₀ ℕ) × Fin d,
      toLex (m.toSyn β.1, β.2) < toLex (m.toSyn ρ.1, ρ.2) → w (coeff ρ.1 (g β ρ.2)) < 1 :=
    fun β hβ ρ hρ => by
      rw [hcf, Valuation.map_mul, map_inv₀, inv_mul_lt_iff₀ (hpos β hβ), mul_one]
      refine lt_of_le_of_ne ((hGL β hβ).2.1 ρ) fun heq => ?_
      exact absurd ((hGL β hβ).2.2 ρ heq) (not_le.2 hρ)
  obtain ⟨ε, hε1, hε2, hεV⟩ := exists_lt_one_bound hBs.toFinset
    (fun β => (fun ρ : (σ →₀ ℕ) × Fin d => w (coeff ρ.1 (g β ρ.2))) ''
      {ρ | toLex (m.toSyn β.1, β.2) < toLex (m.toSyn ρ.1, ρ.2)})
    (fun β hβ => by
      have hβ' : β ∈ Bs := by simpa using hβ
      refine ((finite_pos_of_forall_finite (hM.finite _ (hgM β hβ')) (δ := 1 / 2)
        (by norm_num)).image fun ρ => w (coeff ρ.1 (g β ρ.2))).subset ?_
      rintro _ ⟨⟨ρ, -, rfl⟩, h2⟩
      exact ⟨ρ, h2, rfl⟩)
    (fun β hβ => by
      rintro _ ⟨ρ, hρ, rfl⟩
      exact hglt β (by simpa using hβ) ρ hρ)
  refine ⟨hBs.toFinset, g, ε, ⟨hε2, fun β hβ => hgM β (by simpa using hβ),
    fun β hβ => hg1 β (by simpa using hβ), fun β hβ => hgle β (by simpa using hβ),
    fun β hβ ρ hρ => hεV β hβ _ ⟨ρ, hρ, rfl⟩, ?_⟩, hε1⟩
  intro x hx π hπ
  have hD : π.1 ∈ D π.2 := ⟨x, hx, hπ⟩
  obtain ⟨b, hb, hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE (D π.2)).exists_le_minimal hD
  exact ⟨(b, π.2), by simpa [Bs, Mn] using hmin, rfl, hb⟩

end IsRestrictedSubmodule

/-- The zero tuple alone is a restricted submodule. -/
example (K' : Subfield P) (d : ℕ) :
    IsRestrictedSubmodule w K' d ({0} : Set (Fin d → MvPowerSeries σ P)) where
  coeff_mem x hx i μ := by rw [Set.mem_singleton_iff.1 hx]; simp
  finite x hx i δ hδ := by
    rw [Set.mem_singleton_iff.1 hx]
    refine Set.finite_empty.subset fun μ hμ => ?_
    simp only [Pi.zero_apply, map_zero, Set.mem_ofPred_eq] at hμ
    exact absurd hμ (not_le.2 hδ)
  sub_mem x hx y hy := by simp [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]
  monomial_mul_mem ν c hc x hx := by
    rw [Set.mem_singleton_iff.1 hx]; ext1 i; simp

/-- The constant tuple `1` in one component has the leading position `(0, 0)`. -/
example (m : MonomialOrder σ) :
    IsLeadPosVec w m (fun _ : Fin 1 => (1 : MvPowerSeries σ P)) (0, 0) := by
  classical
  refine ⟨by simp, fun ρ => ?_, fun ρ hρ => ?_⟩
  · simp only [coeff_one]
    split_ifs <;> simp_all
  · obtain ⟨μ, i⟩ := ρ
    dsimp only at hρ ⊢
    have hμ : μ = 0 := by
      by_contra h
      simp [coeff_one, h] at hρ
    rw [hμ, Subsingleton.elim i 0]

/-- The zero tuple alone has division data with no positions. -/
example (m : MonomialOrder σ) (d : ℕ) :
    IsDivisionData w m ({0} : Set (Fin d → MvPowerSeries σ P)) ∅ 0 0 where
  lt_one := zero_lt_one
  mem β hβ := by simp at hβ
  coeff_self β hβ := by simp at hβ
  coeff_le_one β hβ := by simp at hβ
  coeff_le_eps β hβ := by simp at hβ
  lead x hx π hπ := by
    rw [Set.mem_singleton_iff.1 hx] at hπ
    exact (hπ.1 (by simp)).elim

end Arc

end Singularity
