/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Basic.NNReal.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# One round of division with bounds in restricted series

Let `(P, w)` be a field with an absolute value `w : P → ℝ≥0`, `K'` a subfield and `I` a set of
series in finitely many variables over `P` that are restricted (for every `δ > 0` only finitely
many coefficients have absolute value at least `δ`) with coefficients in `K'`, closed under
differences and under multiplication by monomials with coefficients in `K'`
(`Singularity.Arc.IsRestrictedIdeal`). This file shows that there are finitely many members `g_β`
of `I` with coefficients of absolute value at most `1` and some `ε < 1` such that every member `x`
of `I` with coefficients of absolute value at most `1` is a combination `∑_β q_β g_β` with
polynomials `q_β` over `K'` of coefficients at most `1`, up to a remainder with coefficients at
most `ε` (`Singularity.Arc.IsRestrictedIdeal.exists_division`).

This is step 3 of item F37L of the plan for Statement F (issue #1434): it gives the uniform bound
of the defects of the approximate homomorphism lift.

## The argument

Fix a monomial order. A leading position of a nonzero restricted series `x` is a position `π`
where `|x_π|` is largest, and the largest one in the monomial order among those
(`Singularity.Arc.IsLeadPos`). By Dickson's lemma the leading positions of members of `I` lie
above finitely many minimal ones `β`. For each `β` take a member with leading position `β` and
divide it by its coefficient at `β`: this is `g_β`, with coefficient `1` at `β`, all coefficients at
most `1`, and coefficients less than `1` above `β`. Only finitely many of these exceed `1/2`, which
gives `ε < 1` bounding the coefficients of every `g_β` above `β`.

To divide `x`, look at the finite set `S(x)` of positions where `|x_μ| > ε`. If it is not empty, the
leading position `π` of `x` lies in it and above some `β`, `π = β + ν`. Subtracting `x_π X^ν g_β`
kills the coefficient at `π` and changes the coefficients above `π` only by terms of size at most
`ε`. So `π` leaves `S` and only positions below `π` enter it: `S` decreases in the
Dershowitz-Manna order, which is well founded.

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

/-- The set `I` of series over `P` is a restricted ideal over the subfield `K'`: its members have
coefficients in `K'` and are restricted for `w`, and `I` is closed under differences and under
multiplication by monomials with coefficients in `K'`. -/
structure IsRestrictedIdeal (K' : Subfield P) (I : Set (MvPowerSeries σ P)) : Prop where
  coeff_mem : ∀ x ∈ I, ∀ μ, coeff μ x ∈ K'
  finite : ∀ x ∈ I, ∀ δ : ℝ≥0, 0 < δ → {μ | δ ≤ w (coeff μ x)}.Finite
  sub_mem : ∀ x ∈ I, ∀ y ∈ I, x - y ∈ I
  monomial_mul_mem : ∀ ν, ∀ c ∈ K', ∀ x ∈ I, monomial ν c * x ∈ I

/-- The position `π` is a leading position of `x` for the monomial order `m`: the coefficient at
`π` is not zero and has the largest absolute value, and `π` is the largest position in the order
`m` among those with that absolute value. -/
def IsLeadPos (m : MonomialOrder σ) (x : MvPowerSeries σ P) (π : σ →₀ ℕ) : Prop :=
  coeff π x ≠ 0 ∧ (∀ ρ, w (coeff ρ x) ≤ w (coeff π x)) ∧
    ∀ ρ, w (coeff ρ x) = w (coeff π x) → m.toSyn ρ ≤ m.toSyn π

variable {w}

/-- A series with only finitely many coefficients of absolute value at least `δ`, for every
`δ > 0`, and some nonzero coefficient has a leading position. -/
theorem exists_isLeadPos (m : MonomialOrder σ) {x : MvPowerSeries σ P}
    (hx : ∀ δ : ℝ≥0, 0 < δ → {μ | δ ≤ w (coeff μ x)}.Finite) {μ₀ : σ →₀ ℕ}
    (h₀ : coeff μ₀ x ≠ 0) : ∃ π, IsLeadPos w m x π := by
  classical
  have hδ : 0 < w (coeff μ₀ x) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact h₀
  set S := (hx _ hδ).toFinset
  have hS : S.Nonempty := ⟨μ₀, by simp [S]⟩
  obtain ⟨ρ₁, hρ₁, hmax⟩ := S.exists_max_image (fun ρ => w (coeff ρ x)) hS
  set T := S.filter (fun ρ => w (coeff ρ x) = w (coeff ρ₁ x))
  have hT : T.Nonempty := ⟨ρ₁, by simp [T, hρ₁]⟩
  obtain ⟨π, hπ, hmaxk⟩ := T.exists_max_image m.toSyn hT
  simp only [T, Finset.mem_filter] at hπ
  have h1 : w (coeff μ₀ x) ≤ w (coeff ρ₁ x) := by simpa [S] using hρ₁
  have hle : ∀ ρ, w (coeff ρ x) ≤ w (coeff π x) := by
    intro ρ
    rw [hπ.2]
    by_cases hρ : ρ ∈ S
    · exact hmax ρ hρ
    · have : w (coeff ρ x) < w (coeff μ₀ x) := by simpa [S] using hρ
      exact (this.trans_le h1).le
  refine ⟨π, ?_, hle, ?_⟩
  · intro h0
    have := hle μ₀
    rw [h0, Valuation.map_zero] at this
    exact hδ.not_ge this
  · intro ρ hρ
    apply hmaxk
    have hρS : ρ ∈ S := by
      simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rw [hρ, hπ.2]
      exact h1
    simp only [T, Finset.mem_filter]
    exact ⟨hρS, hρ.trans hπ.2⟩

/-- The coefficients of a product are bounded by the product of the bounds. -/
theorem valuation_mvCoeff_mul_le [DecidableEq σ] {f g : MvPowerSeries σ P} {a b : ℝ≥0}
    (hf : ∀ μ, w (coeff μ f) ≤ a) (hg : ∀ μ, w (coeff μ g) ≤ b) (μ : σ →₀ ℕ) :
    w (coeff μ (f * g)) ≤ a * b := by
  rw [coeff_mul]
  refine Valuation.map_sum_le w fun p _ => ?_
  rw [Valuation.map_mul]
  exact mul_le_mul' (hf _) (hg _)

/-- The coefficients of a finite sum are bounded by a common bound of the summands. -/
theorem valuation_mvCoeff_sum_le {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ P}
    {a : ℝ≥0} (hf : ∀ i ∈ s, ∀ μ, w (coeff μ (f i)) ≤ a) (μ : σ →₀ ℕ) :
    w (coeff μ (∑ i ∈ s, f i)) ≤ a := by
  rw [map_sum]
  exact Valuation.map_sum_le w fun i hi => hf i hi μ

/-- The coefficients of a difference are bounded by the larger bound. -/
theorem valuation_mvCoeff_sub_le {f g : MvPowerSeries σ P} {a b : ℝ≥0}
    (hf : ∀ μ, w (coeff μ f) ≤ a) (hg : ∀ μ, w (coeff μ g) ≤ b) (μ : σ →₀ ℕ) :
    w (coeff μ (f - g)) ≤ max a b := by
  rw [map_sub]
  exact (Valuation.map_sub w _ _).trans (max_le_max (hf μ) (hg μ))

/-- There is `ε < 1` bounding finitely many values below `1`, each with a finite exceptional set
of values below `1/2`. -/
theorem exists_lt_one_bound {ι : Type*} (B : Finset ι) (V : ι → Set ℝ≥0)
    (hV : ∀ β ∈ B, (V β ∩ {v | 1 / 2 ≤ v}).Finite) (h1 : ∀ β ∈ B, ∀ v ∈ V β, v < 1) :
    ∃ ε : ℝ≥0, 1 / 2 ≤ ε ∧ ε < 1 ∧ ∀ β ∈ B, ∀ v ∈ V β, v ≤ ε := by
  classical
  have hfin : (⋃ β ∈ B, V β ∩ {v | 1 / 2 ≤ v}).Finite :=
    Set.Finite.biUnion B.finite_toSet fun β hβ => hV β hβ
  set F := hfin.toFinset
  refine ⟨max (1 / 2) (F.sup id), le_max_left _ _, max_lt (by norm_num) ?_, ?_⟩
  · rw [Finset.sup_lt_iff (by norm_num)]
    intro v hv
    simp only [F, Set.Finite.mem_toFinset, Set.mem_iUnion, Set.mem_inter_iff] at hv
    obtain ⟨β, hβ, hv, -⟩ := hv
    exact h1 β hβ v hv
  · intro β hβ v hv
    by_cases h2 : 1 / 2 ≤ v
    · refine le_max_of_le_right (Finset.le_sup (f := id) ?_)
      simp only [F, Set.Finite.mem_toFinset, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨β, hβ, hv, h2⟩
    · exact le_max_of_le_left (not_le.1 h2).le

namespace IsRestrictedIdeal

variable {K' : Subfield P} {I : Set (MvPowerSeries σ P)}

/-- **Normalized leading generators.** For a restricted ideal `I` in finitely many variables and a
monomial order, there are a finite set `B` of positions, members `g β` of `I` and `ε < 1` such that
`g β` has coefficient `1` at `β`, all coefficients at most `1` and coefficients at most `ε` above
`β`, and every leading position of a member of `I` lies above some `β ∈ B`. -/
theorem exists_leading_generators [Finite σ] (m : MonomialOrder σ) (hI : IsRestrictedIdeal w K' I) :
    ∃ (B : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ P) (ε : ℝ≥0), 1 / 2 ≤ ε ∧ ε < 1 ∧
      (∀ β ∈ B, g β ∈ I) ∧ (∀ β ∈ B, coeff β (g β) = 1) ∧
      (∀ β ∈ B, ∀ ρ, w (coeff ρ (g β)) ≤ 1) ∧
      (∀ β ∈ B, ∀ ρ, m.toSyn β < m.toSyn ρ → w (coeff ρ (g β)) ≤ ε) ∧
      ∀ x ∈ I, ∀ π, IsLeadPos w m x π → ∃ β ∈ B, β ≤ π := by
  classical
  let D : Set (σ →₀ ℕ) := {μ | ∃ x ∈ I, IsLeadPos w m x μ}
  let Mn : Set (σ →₀ ℕ) := {μ | Minimal (· ∈ D) μ}
  have hMn : Mn.Finite :=
    (setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn
      (Set.isPWO_of_wellQuasiOrderedLE _)
  have hBD : ∀ β ∈ Mn, ∃ x ∈ I, IsLeadPos w m x β := fun β hβ => hβ.prop
  choose! G hGI hGL using hBD
  let g : (σ →₀ ℕ) → MvPowerSeries σ P := fun β => monomial 0 (coeff β (G β))⁻¹ * G β
  have hcf : ∀ β ρ, coeff ρ (g β) = (coeff β (G β))⁻¹ * coeff ρ (G β) := fun β ρ => by
    simp [g]
  have hgI : ∀ β ∈ Mn, g β ∈ I := fun β hβ =>
    hI.monomial_mul_mem _ _ (K'.inv_mem (hI.coeff_mem _ (hGI β hβ) β)) _ (hGI β hβ)
  have hg1 : ∀ β ∈ Mn, coeff β (g β) = 1 := fun β hβ => by
    rw [hcf]; exact inv_mul_cancel₀ (hGL β hβ).1
  have hpos : ∀ β ∈ Mn, 0 < w (coeff β (G β)) := fun β hβ => by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact (hGL β hβ).1
  have hgle : ∀ β ∈ Mn, ∀ ρ, w (coeff ρ (g β)) ≤ 1 := fun β hβ ρ => by
    rw [hcf, Valuation.map_mul, map_inv₀, inv_mul_le_iff₀ (hpos β hβ), mul_one]
    exact (hGL β hβ).2.1 ρ
  have hglt : ∀ β ∈ Mn, ∀ ρ, m.toSyn β < m.toSyn ρ → w (coeff ρ (g β)) < 1 :=
    fun β hβ ρ hρ => by
      rw [hcf, Valuation.map_mul, map_inv₀, inv_mul_lt_iff₀ (hpos β hβ), mul_one]
      refine lt_of_le_of_ne ((hGL β hβ).2.1 ρ) fun heq => ?_
      exact absurd ((hGL β hβ).2.2 ρ heq) (not_le.2 hρ)
  obtain ⟨ε, hε1, hε2, hεV⟩ := exists_lt_one_bound hMn.toFinset
    (fun β => (fun ρ => w (coeff ρ (g β))) '' {ρ | m.toSyn β < m.toSyn ρ})
    (fun β hβ => by
      have hβ' : β ∈ Mn := by simpa using hβ
      refine ((hI.finite _ (hgI β hβ') (1 / 2) (by norm_num)).image
        (fun ρ => w (coeff ρ (g β)))).subset ?_
      rintro _ ⟨⟨ρ, -, rfl⟩, h2⟩
      exact ⟨ρ, h2, rfl⟩)
    (fun β hβ => by
      rintro _ ⟨ρ, hρ, rfl⟩
      exact hglt β (by simpa using hβ) ρ hρ)
  refine ⟨hMn.toFinset, g, ε, hε1, hε2, fun β hβ => hgI β (by simpa using hβ),
    fun β hβ => hg1 β (by simpa using hβ), fun β hβ => hgle β (by simpa using hβ),
    fun β hβ ρ hρ => hεV β hβ _ ⟨ρ, hρ, rfl⟩, ?_⟩
  intro x hx π hπ
  have hD : π ∈ D := ⟨x, hx, hπ⟩
  obtain ⟨b, hb, hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE D).exists_le_minimal hD
  exact ⟨b, by simpa [Mn] using hmin, hb⟩

/-- **One round of division with bounds.** For a restricted ideal `I` in finitely many variables
over a subfield `K'`, there are a finite set `B`, members `g β` of `I` with coefficients at most
`1` and `ε < 1` such that every member `x` of `I` with coefficients at most `1` is
`∑_{β ∈ B} q_β g_β` up to a remainder with coefficients at most `ε`, for polynomials `q_β` with
coefficients in `K'` of absolute value at most `1`. -/
theorem exists_division [Finite σ] (m : MonomialOrder σ) (hI : IsRestrictedIdeal w K' I) :
    ∃ (B : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ P) (ε : ℝ≥0), ε < 1 ∧
      (∀ β ∈ B, g β ∈ I ∧ ∀ ρ, w (coeff ρ (g β)) ≤ 1) ∧
      ∀ x ∈ I, (∀ μ, w (coeff μ x) ≤ 1) → ∃ q : (σ →₀ ℕ) → MvPolynomial σ P,
        (∀ β μ, (q β).coeff μ ∈ K' ∧ w ((q β).coeff μ) ≤ 1) ∧
        ∀ μ, w (coeff μ (x - ∑ β ∈ B, (q β : MvPowerSeries σ P) * g β)) ≤ ε := by
  classical
  obtain ⟨B, g, ε, hε1, hε2, hgI, hg1, hgle, hgε, hlead⟩ := hI.exists_leading_generators m
  have hεpos : 0 < ε := lt_of_lt_of_le (by norm_num) hε1
  refine ⟨B, g, ε, hε2, fun β hβ => ⟨hgI β hβ, hgle β hβ⟩, ?_⟩
  -- The finite set of positions where the coefficient exceeds `ε`.
  let S : ∀ x ∈ I, Finset (σ →₀ ℕ) := fun x hx =>
    ((hI.finite x hx ε hεpos).subset fun μ (h : ε < w (coeff μ x)) => h.le).toFinset
  have hS : ∀ x (hx : x ∈ I) μ, μ ∈ S x hx ↔ ε < w (coeff μ x) := fun x hx μ =>
    Set.Finite.mem_toFinset _
  -- The measure: the multiset of the positions of `S x` in the monomial order.
  let meas : {x // x ∈ I} → Multiset m.syn := fun x => (S x.1 x.2).val.map m.toSyn
  have hwf : WellFounded (InvImage Multiset.IsDershowitzMannaLT meas) :=
    InvImage.wf _ Multiset.wellFounded_isDershowitzMannaLT
  suffices H : ∀ x : {x // x ∈ I}, (∀ μ, w (coeff μ x.1) ≤ 1) →
      ∃ q : (σ →₀ ℕ) → MvPolynomial σ P,
        (∀ β μ, (q β).coeff μ ∈ K' ∧ w ((q β).coeff μ) ≤ 1) ∧
        ∀ μ, w (coeff μ (x.1 - ∑ β ∈ B, (q β : MvPowerSeries σ P) * g β)) ≤ ε from
    fun x hx h1 => H ⟨x, hx⟩ h1
  intro x
  induction x using hwf.induction with
  | _ x ih =>
  intro hx1
  by_cases hemp : ∀ μ, w (coeff μ x.1) ≤ ε
  · exact ⟨0, fun β μ => by simp [K'.zero_mem], by simpa using hemp⟩
  obtain ⟨μ₀, hμ₀⟩ := not_forall.mp hemp
  rw [not_le] at hμ₀
  have h₀ : coeff μ₀ x.1 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hμ₀; exact (not_lt.2 (by simp : (0 : ℝ≥0) ≤ ε)) hμ₀
  obtain ⟨π, hπ⟩ := exists_isLeadPos m (hI.finite _ x.2) h₀
  obtain ⟨β, hβB, hβπ⟩ := hlead x.1 x.2 π hπ
  set c := coeff π x.1 with hc
  set ν := π - β with hν
  have hπeq : π = β + ν := by rw [hν, add_tsub_cancel_of_le hβπ]
  have hcK : c ∈ K' := hI.coeff_mem _ x.2 π
  have hc1 : w c ≤ 1 := hx1 π
  set h := monomial ν c * g β with hh
  have hcoeffh : ∀ μ, coeff μ h = if ν ≤ μ then c * coeff (μ - ν) (g β) else 0 := fun μ => by
    rw [hh, coeff_monomial_mul]
  -- The coefficients of `h` are at most `1`, and at most `ε` above `π`.
  have hh1 : ∀ μ, w (coeff μ h) ≤ 1 := fun μ => by
    rw [hcoeffh]
    split_ifs
    · rw [Valuation.map_mul]
      exact mul_le_one' hc1 (hgle β hβB _)
    · simp
  have hhε : ∀ μ, m.toSyn π < m.toSyn μ → w (coeff μ h) ≤ ε := fun μ hμ => by
    rw [hcoeffh]
    split_ifs with hle
    · rw [Valuation.map_mul]
      have hlt : m.toSyn β < m.toSyn (μ - ν) := by
        have e : m.toSyn μ = m.toSyn (μ - ν) + m.toSyn ν := by
          rw [← map_add, tsub_add_cancel_of_le hle]
        rw [hπeq, map_add, e] at hμ
        exact lt_of_add_lt_add_right hμ
      calc w c * w (coeff (μ - ν) (g β)) ≤ 1 * ε := mul_le_mul' hc1 (hgε β hβB _ hlt)
        _ = ε := one_mul ε
    · simp
  have hhπ : coeff π h = c := by
    rw [hcoeffh]
    split_ifs with hle
    · rw [hπeq, add_tsub_cancel_right, hg1 β hβB, mul_one]
    · exact absurd (by rw [hπeq]; exact le_add_self) hle
  obtain ⟨x', hx'def⟩ : ∃ x' : {x // x ∈ I}, x'.1 = x.1 - h :=
    ⟨⟨x.1 - h, hI.sub_mem _ x.2 _ (hI.monomial_mul_mem _ _ hcK _ (hgI β hβB))⟩, rfl⟩
  have hx'1 : ∀ μ, w (coeff μ x'.1) ≤ 1 := fun μ => by
    rw [hx'def]
    exact (valuation_mvCoeff_sub_le hx1 hh1 μ).trans (by simp)
  -- The measure decreases.
  have hdec : Multiset.IsDershowitzMannaLT (meas x') (meas x) := by
    have hπS : π ∈ S x.1 x.2 := (hS x.1 x.2 π).2 (hμ₀.trans_le (hπ.2.1 μ₀))
    have hπS' : π ∉ S x'.1 x'.2 := by
      rw [hS x'.1 x'.2, hx'def]
      simp [hhπ, ← hc]
    have hnew : ∀ μ ∈ S x'.1 x'.2, μ ∉ S x.1 x.2 → m.toSyn μ < m.toSyn π := by
      intro μ hμ' hμ
      rw [hS x'.1 x'.2, hx'def] at hμ'
      rw [hS x.1 x.2] at hμ
      rw [not_lt] at hμ
      rcases lt_trichotomy (m.toSyn μ) (m.toSyn π) with hlt | heq | hgt
      · exact hlt
      · obtain rfl := m.toSyn.injective heq
        exact absurd ((hS x'.1 x'.2 _).2 (hx'def ▸ hμ')) hπS'
      · exfalso
        have : w (coeff μ (x.1 - h)) ≤ ε := by
          rw [map_sub]
          exact (Valuation.map_sub w _ _).trans (max_le hμ (hhε μ hgt))
        exact (not_lt.2 this) hμ'
    set S₀ := S x.1 x.2
    set S₁ := S x'.1 x'.2
    have hX : S₁.val.filter (· ∈ S₀) = S₀.val.filter (· ∈ S₁) := by
      rw [Multiset.Nodup.ext (Multiset.Nodup.filter _ S₁.nodup) (Multiset.Nodup.filter _ S₀.nodup)]
      intro a
      simp only [Multiset.mem_filter, Finset.mem_val]
      exact and_comm
    refine ⟨(S₁.val.filter (· ∈ S₀)).map m.toSyn, (S₁.val.filter (· ∉ S₀)).map m.toSyn,
      (S₀.val.filter (· ∉ S₁)).map m.toSyn, ?_, ?_, ?_, ?_⟩
    · intro hZ
      have hmem : m.toSyn π ∈ (S₀.val.filter (· ∉ S₁)).map m.toSyn :=
        Multiset.mem_map.2 ⟨π, Multiset.mem_filter.2 ⟨hπS, hπS'⟩, rfl⟩
      rw [hZ] at hmem
      simp at hmem
    · change S₁.val.map m.toSyn = _
      rw [← Multiset.map_add, Multiset.filter_add_not]
    · change S₀.val.map m.toSyn = _
      rw [hX, ← Multiset.map_add, Multiset.filter_add_not]
    · intro y hy
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hy
      rw [Multiset.mem_filter] at hμ
      exact ⟨m.toSyn π, Multiset.mem_map.2 ⟨π, Multiset.mem_filter.2 ⟨hπS, hπS'⟩, rfl⟩,
        hnew μ hμ.1 hμ.2⟩
  obtain ⟨q', hq'K, hq'ε⟩ := ih x' hdec hx'1
  refine ⟨(q' + Pi.single β (MvPolynomial.monomial ν c) : (σ →₀ ℕ) → MvPolynomial σ P),
    fun β' μ => ?_, fun μ => ?_⟩
  · by_cases hβ' : β' = β
    · subst hβ'
      have e : ((q' + Pi.single β' (MvPolynomial.monomial ν c) :
          (σ →₀ ℕ) → MvPolynomial σ P) β').coeff μ =
          (q' β').coeff μ + if ν = μ then c else 0 := by
        simp [MvPolynomial.coeff_monomial]
      rw [e]
      split_ifs
      · exact ⟨K'.add_mem (hq'K _ μ).1 hcK,
          (Valuation.map_add w _ _).trans (max_le (hq'K _ μ).2 hc1)⟩
      · simpa using hq'K _ μ
    · simpa [Pi.single_eq_of_ne hβ'] using hq'K β' μ
  · have e : x.1 - ∑ β' ∈ B, (((q' + Pi.single β (MvPolynomial.monomial ν c) :
          (σ →₀ ℕ) → MvPolynomial σ P) β' : MvPolynomial σ P) : MvPowerSeries σ P) * g β' =
        x'.1 - ∑ β' ∈ B, (q' β' : MvPowerSeries σ P) * g β' := by
      have hsingle : ∑ b ∈ B, (((Pi.single β (MvPolynomial.monomial ν c) :
          (σ →₀ ℕ) → MvPolynomial σ P) b : MvPolynomial σ P) : MvPowerSeries σ P) * g b = monomial ν c * g β := by
        rw [Finset.sum_eq_single β (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
          (fun h => absurd hβB h), Pi.single_eq_same, MvPolynomial.coe_monomial]
      simp only [hx'def, hh, Pi.add_apply, MvPolynomial.coe_add, add_mul, Finset.sum_add_distrib,
        hsingle]
      ring
    rw [e]
    exact hq'ε μ

end IsRestrictedIdeal

end Arc

end Singularity
