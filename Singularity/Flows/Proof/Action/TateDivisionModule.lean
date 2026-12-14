/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.TateDivision
import Singularity.Valuation.StepByPthRoot

/-!
# Division with bounds for restricted submodules

Let `(P, w)` be a field with an absolute value `w : P → ℝ≥0`, `K'` a subfield and `M` a set of
`d`-tuples of restricted series in finitely many variables over `P` with coefficients in `K'`,
closed under differences and under multiplication of all components by one monomial with
coefficient in `K'` (`Singularity.Arc.IsRestrictedSubmodule`). This file gives finitely many
members `g_β` of `M`, normalized at a position `β`, with all coefficients at most `1` and
coefficients at most some `ε < 1` above `β`, such that every leading position of a member of `M`
lies above some `β` (`Singularity.Arc.IsRestrictedSubmodule.exists_leading_generators`).
Division data give one round of division with a bound `N`: a member with coefficients at most
`N` is `∑ q_β g_β` up to a remainder in `M` with coefficients at most `ε N`
(`Singularity.Arc.IsRestrictedSubmodule.exists_division_le`). Over a sequentially complete subfield
the rounds converge: every member with coefficients at most `N` is `∑ c_β g_β` with restricted
series `c_β` with coefficients at most `N` (`Singularity.Arc.IsRestrictedSubmodule.exists_sum_eq`).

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

/-- Shifting a position by `ν` keeps the key order: if `(b + ν, i)` has a smaller key than
`(μ, j)` and `ν ≤ μ`, then `(b, i)` has a smaller key than `(μ - ν, j)`. -/
private theorem toLex_lt_of_add_lt (m : MonomialOrder σ) {d : ℕ} {b μ ν : σ →₀ ℕ} {i j : Fin d}
    (h : toLex (m.toSyn (b + ν), i) < toLex (m.toSyn μ, j)) (hν : ν ≤ μ) :
    toLex (m.toSyn b, i) < toLex (m.toSyn (μ - ν), j) := by
  obtain ⟨μ', rfl⟩ : ∃ μ', μ = μ' + ν := ⟨μ - ν, (tsub_add_cancel_of_le hν).symm⟩
  rw [add_tsub_cancel_right]
  rw [Prod.Lex.toLex_lt_toLex] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · rw [map_add, map_add] at h
    exact Or.inl (lt_of_add_lt_add_right h)
  · exact Or.inr ⟨by rw [add_right_cancel (m.toSyn.injective h1)], h2⟩

/-- For `ε < 1` and `v > 0` there is `n` with `ε ^ n * N < v`. -/
private theorem exists_pow_mul_lt_of_lt_one {ε N v : ℝ≥0} (hε : ε < 1) (hv : 0 < v) :
    ∃ n : ℕ, ε ^ n * N < v := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact ⟨0, by simpa using hv⟩
  have hN' : 0 < N := pos_iff_ne_zero.2 hN
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hv hN') hε
  exact ⟨n, (lt_div_iff₀ hN').1 hn⟩

/-- **A geometric limit in a complete subfield.** If `K'` is sequentially complete for `w` and the
steps of a sequence in `K'` are bounded by `ε ^ k * N` with `ε < 1`, the sequence has a limit `L`
in `K'` with `w (L - a k) ≤ ε ^ k * N` for every `k`. -/
theorem exists_limit_of_step_le {K' : Subfield P} (hK : IsSequentiallyComplete (w.comap K'.subtype))
    {a : ℕ → P} (ha : ∀ k, a k ∈ K') {ε N : ℝ≥0} (hε : ε < 1)
    (hstep : ∀ k, w (a (k + 1) - a k) ≤ ε ^ k * N) :
    ∃ L ∈ K', ∀ k, w (L - a k) ≤ ε ^ k * N := by
  have hmono : ∀ i j, i ≤ j → ε ^ j * N ≤ ε ^ i * N := fun i j hij =>
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one zero_le hε.le hij) zero_le
  have htail : ∀ i j, i ≤ j → w (a j - a i) ≤ ε ^ i * N := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      rw [← sub_add_sub_cancel (a (j + 1)) (a j) (a i)]
      exact (Valuation.map_add w _ _).trans (max_le ((hstep j).trans (hmono i j hij)) ih)
  obtain ⟨L, hL⟩ := hK (fun k => ⟨a k, ha k⟩) fun v hv => by
    obtain ⟨n, hn⟩ := exists_pow_mul_lt_of_lt_one (N := N) hε hv
    have key : ∀ i j, n ≤ i → i ≤ j → w (a j - a i) < v := fun i j hi hij =>
      (htail i j hij).trans_lt ((hmono n i hi).trans_lt hn)
    refine ⟨n, fun i j hi hj => ?_⟩
    change w (a i - a j) < v
    rcases le_total i j with h | h
    · rw [← Valuation.map_neg, neg_sub]; exact key i j hi h
    · exact key j i hj h
  refine ⟨L, L.2, fun i => not_lt.1 fun hlt => ?_⟩
  obtain ⟨n, hn⟩ := hL _ (pos_of_gt hlt)
  have h1 : w (a (max n i) - L) < w (L - a i) := hn _ (le_max_left _ _)
  rw [← Valuation.map_neg, neg_sub] at h1
  have h2 := (htail i (max n i) (le_max_right _ _)).trans_lt hlt
  have h3 := (Valuation.map_add w _ _).trans_lt (max_lt h1 h2)
  rw [sub_add_sub_cancel] at h3
  exact lt_irrefl _ h3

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

/-- **One round of division with bound `N`.** Let `(B, g, ε)` be division data for a restricted
submodule `M` with `ε > 0`, and let `x ∈ M` have all coefficients at most `N > 0`. Then `x` is
`∑_{β ∈ B} q_β g_β` up to a remainder in `M` with coefficients at most `ε N`, for polynomials
`q_β` with coefficients in `K'` of absolute value at most `N`. The proof is a well founded
induction on the multiset of keys of the positions with a coefficient above `ε N`, in the order
of Dershowitz and Manna. -/
theorem exists_division_le (hM : IsRestrictedSubmodule w K' d M) {m : MonomialOrder σ}
    {B : Finset ((σ →₀ ℕ) × Fin d)} {g : (σ →₀ ℕ) × Fin d → Fin d → MvPowerSeries σ P}
    {ε : ℝ≥0} (hD : IsDivisionData w m M B g ε) (hε : 0 < ε) {N : ℝ≥0} (hN : 0 < N)
    {x : Fin d → MvPowerSeries σ P} (hx : x ∈ M) (hxN : ∀ i μ, w (coeff μ (x i)) ≤ N) :
    ∃ q : (σ →₀ ℕ) × Fin d → MvPolynomial σ P,
      (∀ β μ, (q β).coeff μ ∈ K' ∧ w ((q β).coeff μ) ≤ N) ∧
      (fun i => x i - ∑ β ∈ B, (q β : MvPowerSeries σ P) * g β i) ∈ M ∧
      ∀ i μ, w (coeff μ (x i - ∑ β ∈ B, (q β : MvPowerSeries σ P) * g β i)) ≤ ε * N := by
  classical
  have hεN : 0 < ε * N := mul_pos hε hN
  let κ : (σ →₀ ℕ) × Fin d → m.syn ×ₗ Fin d := fun ρ => toLex (m.toSyn ρ.1, ρ.2)
  have hκ : Function.Injective κ := fun a b hab => by
    have h' := Prod.mk.inj (toLex.injective hab)
    exact Prod.ext (m.toSyn.injective h'.1) h'.2
  -- The finite set of positions where the coefficient exceeds `ε N`.
  let S : ∀ y ∈ M, Finset ((σ →₀ ℕ) × Fin d) := fun y hy =>
    ((finite_pos_of_forall_finite (hM.finite y hy) hεN).subset
      fun ρ (h : ε * N < w (coeff ρ.1 (y ρ.2))) => h.le).toFinset
  have hS : ∀ y (hy : y ∈ M) ρ, ρ ∈ S y hy ↔ ε * N < w (coeff ρ.1 (y ρ.2)) := fun y hy ρ =>
    Set.Finite.mem_toFinset _
  -- The measure: the multiset of the keys of the positions of `S y`.
  let meas : {y // y ∈ M} → Multiset (m.syn ×ₗ Fin d) := fun y => (S y.1 y.2).val.map κ
  have hwf : WellFounded (InvImage Multiset.IsDershowitzMannaLT meas) :=
    InvImage.wf _ Multiset.wellFounded_isDershowitzMannaLT
  suffices H : ∀ y : {y // y ∈ M}, (∀ i μ, w (coeff μ (y.1 i)) ≤ N) →
      ∃ q : (σ →₀ ℕ) × Fin d → MvPolynomial σ P,
        (∀ β μ, (q β).coeff μ ∈ K' ∧ w ((q β).coeff μ) ≤ N) ∧
        (fun i => y.1 i - ∑ β ∈ B, (q β : MvPowerSeries σ P) * g β i) ∈ M ∧
        ∀ i μ, w (coeff μ (y.1 i - ∑ β ∈ B, (q β : MvPowerSeries σ P) * g β i)) ≤ ε * N from
    H ⟨x, hx⟩ hxN
  intro y
  induction y using hwf.induction with
  | _ y ih =>
  intro hyN
  by_cases hemp : ∀ i μ, w (coeff μ (y.1 i)) ≤ ε * N
  · exact ⟨0, fun β μ => by simp [K'.zero_mem], by simp, by simpa using hemp⟩
  obtain ⟨i₀, μ₀, hμ₀⟩ : ∃ i μ, ε * N < w (coeff μ (y.1 i)) := by simpa using hemp
  have h₀ : coeff μ₀ (y.1 i₀) ≠ 0 := by
    intro h; simp [h] at hμ₀
  obtain ⟨π, hπ⟩ := exists_isLeadPosVec m (hM.finite _ y.2) (ρ₀ := (μ₀, i₀)) h₀
  obtain ⟨β, hβB, hβi, hβπ⟩ := hD.lead y.1 y.2 π hπ
  set c := coeff π.1 (y.1 π.2) with hc
  set ν := π.1 - β.1 with hν
  have hπeq : π.1 = β.1 + ν := by rw [hν, add_tsub_cancel_of_le hβπ]
  have hcK : c ∈ K' := hM.coeff_mem _ y.2 π.2 π.1
  have hcN : w c ≤ N := hyN π.2 π.1
  obtain ⟨h, hh⟩ : ∃ h : Fin d → MvPowerSeries σ P, h = fun j => monomial ν c * g β j :=
    ⟨_, rfl⟩
  have hcoeffh : ∀ ρ : (σ →₀ ℕ) × Fin d,
      coeff ρ.1 (h ρ.2) = if ν ≤ ρ.1 then c * coeff (ρ.1 - ν) (g β ρ.2) else 0 := fun ρ => by
    rw [hh]; exact coeff_monomial_mul _ _ _ _
  -- The coefficients of `h` are at most `N`, and at most `ε N` at keys above `π`.
  have hhN : ∀ ρ : (σ →₀ ℕ) × Fin d, w (coeff ρ.1 (h ρ.2)) ≤ N := fun ρ => by
    rw [hcoeffh]
    split_ifs
    · rw [Valuation.map_mul, ← mul_one N]
      exact mul_le_mul' hcN (hD.coeff_le_one β hβB _ _)
    · simp
  have hhε : ∀ ρ : (σ →₀ ℕ) × Fin d, κ π < κ ρ → w (coeff ρ.1 (h ρ.2)) ≤ ε * N := fun ρ hρ => by
    rw [hcoeffh]
    split_ifs with hle
    · rw [Valuation.map_mul, mul_comm ε]
      refine mul_le_mul' hcN (hD.coeff_le_eps β hβB (ρ.1 - ν, ρ.2) ?_)
      refine toLex_lt_of_add_lt m (b := β.1) (i := β.2) (μ := ρ.1) (j := ρ.2) ?_ hle
      rw [← hπeq, hβi]; exact hρ
    · simp
  have hhπ : coeff π.1 (h π.2) = c := by
    rw [hcoeffh]
    split_ifs with hle
    · rw [hπeq, add_tsub_cancel_right, ← hβi, hD.coeff_self β hβB, mul_one]
    · exact absurd (by rw [hπeq]; exact le_add_self) hle
  obtain ⟨y', hy'⟩ : ∃ y' : {y // y ∈ M}, y'.1 = y.1 - h :=
    ⟨⟨y.1 - h, hM.sub_mem _ y.2 _ (by rw [hh]; exact hM.monomial_mul_mem _ _ hcK _ (hD.mem β hβB))⟩,
      rfl⟩
  have hy'N : ∀ i μ, w (coeff μ (y'.1 i)) ≤ N := fun i μ => by
    rw [hy', Pi.sub_apply, map_sub]
    exact (Valuation.map_sub w _ _).trans (max_le (hyN i μ) (hhN (μ, i)))
  -- The measure decreases.
  have hdec : Multiset.IsDershowitzMannaLT (meas y') (meas y) := by
    have hπS : π ∈ S y.1 y.2 := (hS y.1 y.2 π).2 (hμ₀.trans_le (hπ.2.1 (μ₀, i₀)))
    have hπS' : π ∉ S y'.1 y'.2 := by
      rw [hS y'.1 y'.2, hy']
      simp [hhπ, ← hc]
    have hnew : ∀ ρ ∈ S y'.1 y'.2, ρ ∉ S y.1 y.2 → κ ρ < κ π := by
      intro ρ hρ' hρ
      rw [hS y'.1 y'.2] at hρ'
      rw [hS y.1 y.2, not_lt] at hρ
      rcases lt_trichotomy (κ ρ) (κ π) with hlt | heq | hgt
      · exact hlt
      · obtain rfl := hκ heq
        exact absurd ((hS y'.1 y'.2 _).2 hρ') hπS'
      · refine absurd hρ' (not_lt.2 ?_)
        rw [hy', Pi.sub_apply, map_sub]
        exact (Valuation.map_sub w _ _).trans (max_le hρ (hhε ρ hgt))
    set S₀ := S y.1 y.2
    set S₁ := S y'.1 y'.2
    have hX : S₁.val.filter (· ∈ S₀) = S₀.val.filter (· ∈ S₁) := by
      rw [Multiset.Nodup.ext (Multiset.Nodup.filter _ S₁.nodup) (Multiset.Nodup.filter _ S₀.nodup)]
      intro a
      simp only [Multiset.mem_filter, Finset.mem_val]
      exact and_comm
    have hπZ : κ π ∈ (S₀.val.filter (· ∉ S₁)).map κ :=
      Multiset.mem_map.2 ⟨π, Multiset.mem_filter.2 ⟨hπS, hπS'⟩, rfl⟩
    refine ⟨(S₁.val.filter (· ∈ S₀)).map κ, (S₁.val.filter (· ∉ S₀)).map κ,
      (S₀.val.filter (· ∉ S₁)).map κ, fun hZ => by simp [hZ] at hπZ, ?_, ?_, ?_⟩
    · change S₁.val.map κ = _
      rw [← Multiset.map_add, Multiset.filter_add_not]
    · change S₀.val.map κ = _
      rw [hX, ← Multiset.map_add, Multiset.filter_add_not]
    · intro z hz
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hz
      rw [Multiset.mem_filter] at hρ
      exact ⟨κ π, hπZ, hnew ρ hρ.1 hρ.2⟩
  obtain ⟨q', hq'K, hq'M, hq'ε⟩ := ih y' hdec hy'N
  have e : ∀ i, y.1 i - ∑ β' ∈ B, (((q' + Pi.single β (MvPolynomial.monomial ν c) :
      (σ →₀ ℕ) × Fin d → MvPolynomial σ P) β' : MvPolynomial σ P) : MvPowerSeries σ P) * g β' i =
      y'.1 i - ∑ β' ∈ B, (q' β' : MvPowerSeries σ P) * g β' i := fun i => by
    have hsingle : ∑ b ∈ B, (((Pi.single β (MvPolynomial.monomial ν c) :
        (σ →₀ ℕ) × Fin d → MvPolynomial σ P) b : MvPolynomial σ P) : MvPowerSeries σ P) *
        g b i = monomial ν c * g β i := by
      rw [Finset.sum_eq_single β (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
        (fun hn => absurd hβB hn), Pi.single_eq_same, MvPolynomial.coe_monomial]
    simp only [hy', hh, Pi.sub_apply, Pi.add_apply, MvPolynomial.coe_add, add_mul,
      Finset.sum_add_distrib, hsingle]
    ring
  refine ⟨q' + Pi.single β (MvPolynomial.monomial ν c), fun β' μ => ?_, ?_, fun i μ => ?_⟩
  · by_cases hβ' : β' = β
    · subst hβ'
      have e' : ((q' + Pi.single β' (MvPolynomial.monomial ν c) :
          (σ →₀ ℕ) × Fin d → MvPolynomial σ P) β').coeff μ =
          (q' β').coeff μ + if ν = μ then c else 0 := by
        simp [MvPolynomial.coeff_monomial]
      rw [e']
      split_ifs
      · exact ⟨K'.add_mem (hq'K _ μ).1 hcK,
          (Valuation.map_add w _ _).trans (max_le (hq'K _ μ).2 hcN)⟩
      · simpa using hq'K _ μ
    · simpa [Pi.single_eq_of_ne hβ'] using hq'K β' μ
  · simp only [e]; exact hq'M
  · rw [e]; exact hq'ε i μ

/-- **Exact representation from division data.** If `K'` is sequentially complete, `(B, g, ε)` is
division data for a restricted submodule `M` with `ε > 0` and `x ∈ M` has all coefficients at most
`N`, then `x i = ∑_{β ∈ B} c_β g_β i` for restricted series `c_β` with coefficients in `K'` of
absolute value at most `N`. The `c_β` are the limits of the partial sums of the rounds of
`exists_division_le` with the bounds `ε ^ k * N`. -/
theorem exists_sum_eq_of_isDivisionData (hM : IsRestrictedSubmodule w K' d M)
    (hK : IsSequentiallyComplete (w.comap K'.subtype)) {m : MonomialOrder σ}
    {B : Finset ((σ →₀ ℕ) × Fin d)} {g : (σ →₀ ℕ) × Fin d → Fin d → MvPowerSeries σ P}
    {ε : ℝ≥0} (hD : IsDivisionData w m M B g ε) (hε : 0 < ε)
    {x : Fin d → MvPowerSeries σ P} (hx : x ∈ M) {N : ℝ≥0}
    (hxN : ∀ i μ, w (coeff μ (x i)) ≤ N) :
    ∃ c : (σ →₀ ℕ) × Fin d → MvPowerSeries σ P,
      (∀ β, (∀ δ : ℝ≥0, 0 < δ → {μ | δ ≤ w (coeff μ (c β))}.Finite) ∧
        ∀ μ, coeff μ (c β) ∈ K' ∧ w (coeff μ (c β)) ≤ N) ∧
      ∀ i, x i = ∑ β ∈ B, c β * g β i := by
  classical
  rcases eq_or_ne N 0 with rfl | hN0
  · refine ⟨0, fun β => ⟨fun δ hδ => Set.finite_empty.subset fun μ hμ => ?_,
      fun μ => by simp [K'.zero_mem]⟩, fun i => ?_⟩
    · exact absurd (by simpa using hμ) (not_le.2 hδ)
    · ext μ
      simpa using le_zero_iff.1 (hxN i μ)
  have hNpos : 0 < N := pos_iff_ne_zero.2 hN0
  have hpos : ∀ k : ℕ, 0 < ε ^ k * N := fun k => mul_pos (pow_pos hε k) hNpos
  -- A total step function, from one round of division.
  have hstep : ∀ (N' : ℝ≥0) (y : Fin d → MvPowerSeries σ P),
      ∃ q : (σ →₀ ℕ) × Fin d → MvPolynomial σ P,
        y ∈ M → 0 < N' → (∀ i μ, w (coeff μ (y i)) ≤ N') →
          (∀ β μ, (q β).coeff μ ∈ K' ∧ w ((q β).coeff μ) ≤ N') ∧
          (fun i => y i - ∑ β ∈ B, (q β : MvPowerSeries σ P) * g β i) ∈ M ∧
          ∀ i μ, w (coeff μ (y i - ∑ β ∈ B, (q β : MvPowerSeries σ P) * g β i)) ≤ ε * N' := by
    intro N' y
    by_cases h : y ∈ M ∧ 0 < N' ∧ ∀ i μ, w (coeff μ (y i)) ≤ N'
    · obtain ⟨q, hq⟩ := hM.exists_division_le hD hε h.2.1 h.1 h.2.2
      exact ⟨q, fun _ _ _ => hq⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose Q hQ using hstep
  let X : ℕ → Fin d → MvPowerSeries σ P := fun k => Nat.rec x
    (fun k y i => y i - ∑ β ∈ B, (Q (ε ^ k * N) y β : MvPowerSeries σ P) * g β i) k
  have hXs : ∀ k, X (k + 1) = fun i =>
      X k i - ∑ β ∈ B, (Q (ε ^ k * N) (X k) β : MvPowerSeries σ P) * g β i := fun k => rfl
  have hinv : ∀ k, X k ∈ M ∧ ∀ i μ, w (coeff μ (X k i)) ≤ ε ^ k * N := by
    intro k
    induction k with
    | zero => exact ⟨hx, fun i μ => by rw [pow_zero, one_mul]; exact hxN i μ⟩
    | succ k ih =>
      obtain ⟨-, h2, h3⟩ := hQ _ _ ih.1 (hpos k) ih.2
      refine ⟨by rw [hXs]; exact h2, fun i μ => ?_⟩
      rw [hXs, pow_succ, mul_comm (ε ^ k) ε, mul_assoc]
      exact h3 i μ
  let q : ℕ → (σ →₀ ℕ) × Fin d → MvPolynomial σ P := fun k => Q (ε ^ k * N) (X k)
  have hq : ∀ k β μ, (q k β).coeff μ ∈ K' ∧ w ((q k β).coeff μ) ≤ ε ^ k * N := fun k =>
    (hQ _ _ (hinv k).1 (hpos k) (hinv k).2).1
  -- Partial sums and telescoping.
  let s : ℕ → (σ →₀ ℕ) × Fin d → MvPolynomial σ P := fun K β => ∑ k ∈ Finset.range K, q k β
  have htel : ∀ K i, x i - ∑ β ∈ B, (s K β : MvPowerSeries σ P) * g β i = X K i := by
    intro K
    induction K with
    | zero => intro i; show x i - _ = x i; simp [s]
    | succ K ih =>
      intro i
      rw [hXs]
      dsimp only
      rw [← ih i]
      simp only [s, q, Finset.sum_range_succ, MvPolynomial.coe_add, add_mul,
        Finset.sum_add_distrib]
      ring
  -- The limits of the coefficients of the partial sums.
  have hL : ∀ β μ, ∃ L ∈ K', ∀ k, w (L - (s k β).coeff μ) ≤ ε ^ k * N := fun β μ =>
    exists_limit_of_step_le hK
      (fun k => by
        simp only [s, MvPolynomial.coeff_sum]
        exact K'.sum_mem fun k _ => (hq k β μ).1)
      hD.lt_one fun k => by
        simp only [s]
        rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, Finset.sum_range_succ,
          add_sub_cancel_left]
        exact (hq k β μ).2
  choose L hLK hL using hL
  let c : (σ →₀ ℕ) × Fin d → MvPowerSeries σ P := fun β μ => L β μ
  have hc : ∀ β μ, coeff μ (c β) = L β μ := fun _ _ => rfl
  refine ⟨c, fun β => ⟨fun δ hδ => ?_, fun μ => ⟨hLK β μ, ?_⟩⟩, fun i => ?_⟩
  · obtain ⟨K, hKlt⟩ := exists_pow_mul_lt_of_lt_one (N := N) hD.lt_one hδ
    refine (s K β).support.finite_toSet.subset fun μ (hμ : δ ≤ w (coeff μ (c β))) => ?_
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro h0
    have := hL β μ K
    rw [h0, sub_zero, ← hc] at this
    exact absurd (this.trans_lt hKlt) (not_lt.2 hμ)
  · rw [hc]
    simpa [s] using hL β μ 0
  · ext μ
    rw [← sub_eq_zero]
    by_contra hne
    have hv : 0 < w (coeff μ (x i) - coeff μ (∑ β ∈ B, c β * g β i)) := by
      rwa [pos_iff_ne_zero, Ne, Valuation.zero_iff]
    obtain ⟨K, hKlt⟩ := exists_pow_mul_lt_of_lt_one (N := N) hD.lt_one hv
    have e : x i - ∑ β ∈ B, c β * g β i =
        X K i - ∑ β ∈ B, (c β - (s K β : MvPowerSeries σ P)) * g β i := by
      rw [← htel K i]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    have hcs : ∀ β, ∀ ν, w (coeff ν (c β - (s K β : MvPowerSeries σ P))) ≤ ε ^ K * N :=
      fun β ν => by rw [map_sub, MvPolynomial.coeff_coe, hc]; exact hL β ν K
    have hb := valuation_mvCoeff_sub_le ((hinv K).2 i)
      (valuation_mvCoeff_sum_le B fun β hβ ν =>
        valuation_mvCoeff_mul_le (hcs β) (hD.coeff_le_one β hβ i) ν) μ
    rw [← e, mul_one, max_self, map_sub] at hb
    exact absurd (hb.trans_lt hKlt) (lt_irrefl _)

/-- **Tate division for restricted submodules.** For a restricted submodule `M` of `d`-tuples of
series in finitely many variables over a sequentially complete subfield `K'`, there are finitely
many members `g β` of `M` with coefficients at most `1` such that every `x ∈ M` with coefficients
at most `N` is `∑_{β ∈ B} c_β g_β` with restricted series `c_β` with coefficients in `K'` of
absolute value at most `N`. -/
theorem exists_sum_eq [Finite σ] (m : MonomialOrder σ) (hM : IsRestrictedSubmodule w K' d M)
    (hK : IsSequentiallyComplete (w.comap K'.subtype)) :
    ∃ (B : Finset ((σ →₀ ℕ) × Fin d)) (g : (σ →₀ ℕ) × Fin d → Fin d → MvPowerSeries σ P),
      (∀ β ∈ B, g β ∈ M ∧ ∀ i ρ, w (coeff ρ (g β i)) ≤ 1) ∧
      ∀ x ∈ M, ∀ N : ℝ≥0, (∀ i μ, w (coeff μ (x i)) ≤ N) →
        ∃ c : (σ →₀ ℕ) × Fin d → MvPowerSeries σ P,
          (∀ β, (∀ δ : ℝ≥0, 0 < δ → {μ | δ ≤ w (coeff μ (c β))}.Finite) ∧
            ∀ μ, coeff μ (c β) ∈ K' ∧ w (coeff μ (c β)) ≤ N) ∧
          ∀ i, x i = ∑ β ∈ B, c β * g β i := by
  obtain ⟨B, g, ε, hD, hε⟩ := hM.exists_leading_generators m
  exact ⟨B, g, fun β hβ => ⟨hD.mem β hβ, hD.coeff_le_one β hβ⟩, fun x hx N hxN =>
    hM.exists_sum_eq_of_isDivisionData hK hD (lt_of_lt_of_le (by norm_num) hε) hx hxN⟩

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

/-- The hypotheses of `IsRestrictedSubmodule.exists_sum_eq` hold together on one object: for the
trivial valuation on any field `P`, the subfield `⊤` is sequentially complete (a Cauchy sequence is
eventually constant) and `{0}` is a restricted submodule of 1-tuples in one variable. -/
example [DecidableEq P] :
    IsRestrictedSubmodule (1 : Valuation P ℝ≥0) (⊤ : Subfield P) 1
        ({0} : Set (Fin 1 → MvPowerSeries (Fin 1) P)) ∧
      IsSequentiallyComplete ((1 : Valuation P ℝ≥0).comap (⊤ : Subfield P).subtype) := by
  refine ⟨⟨fun _ _ _ _ => Subfield.mem_top _, ?_, ?_, ?_⟩, fun a ha => ?_⟩
  · rintro x rfl i δ hδ
    exact Set.finite_empty.subset fun μ hμ => (not_le.2 hδ) (by simpa using hμ)
  · rintro x rfl y rfl
    simp
  · rintro ν c - x rfl
    rw [Set.mem_singleton_iff]
    ext1 i
    simp
  · obtain ⟨N, hN⟩ := ha 1 one_pos
    refine ⟨a N, fun ε hε => ⟨N, fun i hi => ?_⟩⟩
    have h := hN i N hi le_rfl
    rw [Valuation.comap_apply, Valuation.one_apply_lt_one_iff] at h
    rwa [Valuation.comap_apply, h, map_zero]

end Arc

end Singularity
