/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushGauss
import Singularity.Charts.Proof.PushRadius

/-!
# The parameters of a push

Over a tower record `R` on a finitely generated `K`, there are a push radius `r` and a tuple
`(u, s′, c)` that is Gauss of radii `(r, 1, …, 1)` over `K(a)`, which are the radius and Gauss
conditions of a push. The pair `(u, s′)` is then Gauss over `K`, as the push embedding asks.

## Main statements

* `Charts.Tower.TowerData.exists_pushParams`: the radius and the tuple of a push.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Tower

namespace TowerData

variable {K : IntermediateField k (HahnSeries ℝ κ)} {p N : ℕ} {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1}

/-- **The parameters of a push.** In a large model, a tower record `R` on a finitely generated `K`
has a push radius `r` and a tuple `(u, s′, c)` Gauss of radii `(r, 1, …, 1)` over `K(a)`. -/
theorem exists_pushParams (R : TowerData p K a FF ℓA) (h0 : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h1 : Cardinal.mk k < Algebra.trdeg k κ) (hKfg : K.FG) :
    ∃ (r : ℝ≥0) (u : Ω) (s' c : Fin R.e → Ω), 0 < r ∧ r < 1 ∧ 1 < R.ρ * r ∧
      (∀ m : ℕ, 0 < m → ∀ h ∈ K, r ^ m ≠ absVal h) ∧
      IsGaussTuple (adjoinTuple K a) (Fin.cons (α := fun _ => Ω) u (Fin.append s' c))
        (Fin.cons (α := fun _ => ℝ≥0) r 1) ∧
      IsGaussTuple K (Fin.cons (α := fun _ => Ω) u s') (Fin.cons (α := fun _ => ℝ≥0) r 1) := by
  obtain ⟨r, hr0, hr1, hρr, hlog⟩ := exists_pushRadius hKfg R.one_lt_ρ
  have hc : ∀ i, 0 < (Fin.cons (α := fun _ => ℝ≥0) r 1 : Fin (R.e + R.e + 1) → ℝ≥0) i := by
    intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · simpa using hr0
    · simp
  obtain ⟨ω, hω⟩ := exists_isGaussTuple h0 h1
    (trdeg_adjoinTuple_le_aleph0 (Monomialization.trdeg_lt_aleph0_of_fg hKfg).le a) _ hc
  obtain ⟨t, ht⟩ : ∃ t : Fin (R.e + R.e + 1) → Ω,
      IsGaussTuple (adjoinTuple K a) t (Fin.cons (α := fun _ => ℝ≥0) r 1) := ⟨_, hω⟩
  -- Split `t` as `(u, s′, c)`.
  have h5 : IsGaussTuple (adjoinTuple K a) (Fin.cons (α := fun _ => Ω) (t 0)
      (Fin.append (fun i => Fin.tail t (Fin.castAdd R.e i)) fun i => Fin.tail t (Fin.natAdd R.e i)))
      (Fin.cons (α := fun _ => ℝ≥0) r 1) := by
    rwa [Fin.append_castAdd_natAdd, Fin.cons_self_tail]
  -- `(u, s′)` is Gauss over `K`.
  have h6 := ((isGaussTuple_cons_append_split h5).comp Sum.inl_injective).mono (le_adjoinTuple K a)
  rw [Sum.elim_comp_inl, Sum.elim_comp_inl] at h6
  exact ⟨r, t 0, _, _, hr0, hr1, hρr, hlog, h5, h6⟩

end TowerData

end Tower

end Singularity.Charts
