/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.RootSeparation
import Singularity.Flows.Proof.Level.Isometric.FullHullChart
import Singularity.Flows.Proof.Level.Isometric.FullHullEquiv
import Singularity.Flows.Proof.Model.Primitive

/-!
# Countable covering of the full hull of a chart

This file is step F26-3e of item F26 of the plan for Statement F (issue #1434), in the route of
the full hull (Step 4 of that route). Take the chart `D` of step F26-3b, with hull series
`ex(h) = taylor(η'(h))(lift)` (`Singularity.Model.LevelTower.TaylorData.HullChart.expand`). Every
embedding `φ` of `K` into a big extension `E'` that is close enough to `η'` and agrees with `η'` on
the base field is the value of the hull series at a point `z` of the open unit polydisc:
`φ(h) = ex(h)(z)` for every `h`. So the full hull of the chart has countable covering, with the
single embedding `η'`, the identity of `E'`, and the point `z`.

## Main results

* `Singularity.Model.LevelTower.TaylorData.HullChart.exists_hasValueAt_expand`: an embedding close
  to `η'` and equal to `η'` on the base field is `h ↦ ex(h)(z)` for a point `z` of the open unit
  polydisc.
* `Singularity.Model.LevelTower.TaylorData.HullChart.isCountablyCovering_fullHull`: the full hull
  of a chart has countable covering.
* `Singularity.Model.LevelTower.TaylorData.exists_isCountablyCovering`: the full hull of every
  chart has countable covering, so the bound on the radius of the chart can be taken to be `1`.
* `Singularity.Model.existsCountableFullHull`: the full hull step `ExistsCountableFullHull` of
  the descent on levels, with `E₂ = E₁`.

## Proof

The hull series of `t_(j+m)` is `η'(t_(j+m)) + λ X_m` with `λ = η'(a^N) ≠ 0`, so the point
`z_m = (φ(t_(j+m)) - η'(t_(j+m))) / λ` makes the values agree with `φ` on `t_(j+m)`. On the base
field the hull series are constant, and `φ` equals `η'` there. If `φ` is within `c |η'(h)|` of `η'`
then `|z_m| ≤ c q` with `q = ∑_m |η'(t_(j+m))| / |λ|`, so `z` lies in the open unit polydisc for
small `c`. The values `ψ : h ↦ ex(h)(z)` form a `k`-algebra map
(`Singularity.Model.LevelTower.TaylorData.HullChart.pointHom`), and `ψ` agrees with `φ` on the
family `t`, hence on the subfield `k(t)`. The field `K` has a primitive element `y` over `k(t)`
that is a simple root of its minimal polynomial `F` (`Singularity.Model.StateFrame.exists_primitive`).
Both `φ(y)` and `ψ(y)` are close to `η'(y)`: the first by assumption, the second because the
coefficients of `ex(y)` are at most `|η'(y)|` and its constant term is `η'(y)`. For small `c` the
distance `|φ(y) - ψ(y)|` is below the Krasner bound `|φ(F'(y))| / R^(d - 2)`, where `R` bounds the
coefficients of `F`, so `φ = ψ` (`Singularity.LargeField.ringHom_eq_of_valuation_sub_lt`). For the
countable covering take the single embedding `η'`, the identity of `E'`, and the point `z`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

/-- The choice of the distance `c` of the countable covering: `c ≤ 1 / 2`, `c q ≤ 1 / 2` and
`c K < D` for given `q`, `K` and `D > 0`. -/
theorem exists_countableCover_const (q K D : ℝ≥0) (hD : 0 < D) :
    ∃ c : ℝ≥0, 0 < c ∧ c ≤ 1 / 2 ∧ c * q ≤ 1 / 2 ∧ c * K < D := by
  refine ⟨min (1 / 2) (min (1 / (2 * (q + 1))) (D / (2 * (K + 1)))), ?_, min_le_left _ _, ?_, ?_⟩
  · refine lt_min (by norm_num) (lt_min ?_ ?_)
    · exact div_pos one_pos (mul_pos two_pos (add_pos_of_nonneg_of_pos zero_le one_pos))
    · exact div_pos hD (mul_pos two_pos (add_pos_of_nonneg_of_pos zero_le one_pos))
  · have hc : min (1 / 2) (min (1 / (2 * (q + 1))) (D / (2 * (K + 1)))) ≤ 1 / (2 * (q + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hq : (0 : ℝ≥0) < q + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
    calc min (1 / 2) (min (1 / (2 * (q + 1))) (D / (2 * (K + 1)))) * q
        ≤ 1 / (2 * (q + 1)) * (q + 1) :=
          mul_le_mul hc (le_add_of_nonneg_right zero_le) zero_le zero_le
      _ = 1 / 2 := by field_simp
  · have hc : min (1 / 2) (min (1 / (2 * (q + 1))) (D / (2 * (K + 1)))) ≤ D / (2 * (K + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hK : (0 : ℝ≥0) < K + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
    calc min (1 / 2) (min (1 / (2 * (q + 1))) (D / (2 * (K + 1)))) * K
        ≤ D / (2 * (K + 1)) * (K + 1) :=
          mul_le_mul hc (le_add_of_nonneg_right zero_le) zero_le zero_le
      _ = D / 2 := by field_simp
      _ < D := half_lt_self hD

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K}
  {s j : ℕ} {hj : j ≤ n} {κ : QuotientKind} {S : PowerSeriesModel p w η t j}
  {W β : Fin j → MvPowerSeries (Fin j) P}

namespace LevelTower

variable {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

namespace HullChart

variable {Y : L.TaylorData} (D : Y.HullChart) (E' : BigIsometricExtension k E.val)

/-- If `|z_l| ≤ r ≤ 1` then the value `ex(h)(z)` is within `|η'(h)| r` of `η'(h)`. -/
theorem valuation_pointHom_sub_le_mul {c : E'.Q} (hc1 : 1 < E'.val c) (hc2 : E'.val c ≤ 2)
    {z : Fin (n - j) → E'.Q} (hz : ∀ l, E'.val (z l) ≤ 1) {r : ℝ≥0} (hzr : ∀ l, E'.val (z l) ≤ r)
    (hr : r ≤ 1) (h : K) :
    E'.val (D.pointHom E' hc1 hc2 z hz h - E'.i (L.η' h)) ≤ E.val (L.η' h) * r := by
  have := (D.hasValueAt_pointHom E' hc1 hc2 z hz h).valuation_sub_constantCoeff_le
    (B := E.val (L.η' h)) (fun u => by
      rw [coeff_map]
      show E'.val (E'.i _) ≤ _
      rw [E'.val_i]
      exact D.valuation_coeff_expand_le h u) hr hzr
  rwa [constantCoeff_map, D.constantCoeff_expand] at this

/-- **Countable covering of the hull series.** For a state frame `t` there is `c > 0` such that
every embedding `φ` of `K` into a big extension `E'` with `|φ(h) - η'(h)| ≤ c |η'(h)|` for all `h`
and `φ = η'` on the base field is `h ↦ ex(h)(z)` for a point `z` of the open unit polydisc. -/
theorem exists_hasValueAt_expand (hF : StateFrame k p v t s) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (E' : BigIsometricExtension k E.val) (φ : K →ₐ[k] E'.Q),
      (∀ h, E'.val (φ h - E'.i (L.η' h)) ≤ c * E'.val (E'.i (L.η' h))) →
      (∀ h ∈ baseField k t j, φ h = E'.i (L.η' h)) →
      ∃ z : Fin (n - j) → E'.Q, (∀ l, E'.val (z l) < 1) ∧
        ∀ h : K, HasValueAt E'.val z (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.expand h))
          (φ h) := by
  classical
  set M := IntermediateField.adjoin k (Set.range t)
  obtain ⟨y, hint, hy, hder⟩ := hF.exists_primitive
  set F := minpoly M y
  set d := F.natDegree
  set lam := E.val (L.η' (D.a ^ D.N))
  have hlam : 0 < lam := (Valuation.pos_iff _).2 D.η'_ne_zero
  set q := (∑ m : Fin (n - j), E.val (L.η' (t ⟨j + m, by have := m.2; omega⟩))) / lam
  set R := max 1 ((Finset.range (d + 1)).sup fun i => E.val (L.η' (algebraMap M K (F.coeff i))))
  set B := E.val (L.η' y)
  have hder' : L.η' (Polynomial.aeval y (Polynomial.derivative F)) ≠ 0 := (map_ne_zero _).2 hder
  set Dv := E.val (L.η' (Polynomial.aeval y (Polynomial.derivative F)))
  have hDv : 0 < Dv := (Valuation.pos_iff _).2 hder'
  obtain ⟨c, hc0, hc1, hcq, hcK⟩ := exists_countableCover_const q (B * (1 + q) * R ^ (d - 2)) Dv hDv
  refine ⟨c, hc0, fun E' φ hφ hbase => ?_⟩
  have hval : ∀ x, E'.val (E'.i x) = E.val x := E'.val_i
  have hc1' : c < 1 := hc1.trans_lt (by norm_num)
  have hlam' : E'.i (L.η' (D.a ^ D.N)) ≠ 0 := (map_ne_zero _).2 D.η'_ne_zero
  set z : Fin (n - j) → E'.Q := fun m =>
    (φ (t ⟨j + m, by have := m.2; omega⟩) - E'.i (L.η' (t ⟨j + m, by have := m.2; omega⟩))) /
      E'.i (L.η' (D.a ^ D.N)) with hz_def
  have hzr : ∀ m, E'.val (z m) ≤ c * q := by
    intro m
    rw [hz_def, map_div₀, hval, div_le_iff₀ hlam]
    calc E'.val (φ (t ⟨j + m, _⟩) - E'.i (L.η' (t ⟨j + m, _⟩)))
        ≤ c * E'.val (E'.i (L.η' (t ⟨j + m, by have := m.2; omega⟩))) := hφ _
      _ = c * E.val (L.η' (t ⟨j + m, by have := m.2; omega⟩)) := by rw [hval]
      _ ≤ c * ∑ m : Fin (n - j), E.val (L.η' (t ⟨j + m, by have := m.2; omega⟩)) :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun m : Fin (n - j) =>
              E.val (L.η' (t ⟨j + m, by have := m.2; omega⟩))) (fun _ _ => zero_le)
              (Finset.mem_univ m)) zero_le
      _ = c * q * lam := by rw [mul_assoc, div_mul_cancel₀ _ hlam.ne']
  have hr1 : c * q < 1 := hcq.trans_lt (by norm_num)
  have hz1 : ∀ l, E'.val (z l) ≤ 1 := fun l => (hzr l).trans hr1.le
  obtain ⟨c₂, hc₂⟩ := E'.isLarge.surjective 2
  have hc1₂ : 1 < E'.val c₂ := by rw [hc₂]; norm_num
  have hc2₂ : E'.val c₂ ≤ 2 := hc₂.le
  set ψ := D.pointHom E' hc1₂ hc2₂ z hz1 with hψ
  -- `φ` and `ψ` agree on the family `t`.
  have hfib : ∀ m : Fin (n - j), φ (t ⟨j + m, by have := m.2; omega⟩) =
      ψ (t ⟨j + m, by have := m.2; omega⟩) := by
    intro m
    rw [hψ, D.pointHom_fib E' hc1₂ hc2₂ z hz1 m]
    have : E'.i (L.η' (D.a ^ D.N)) * z m = φ (t ⟨j + m, by have := m.2; omega⟩) -
        E'.i (L.η' (t ⟨j + m, by have := m.2; omega⟩)) := mul_div_cancel₀ _ hlam'
    rw [this]
    ring
  have hψt : ∀ i, φ (t i) = ψ (t i) := by
    intro i
    by_cases hi : (i : ℕ) < j
    · have hmem : t i ∈ baseField k t j := IntermediateField.subset_adjoin k _ ⟨i, hi, rfl⟩
      refine HasValueAt.unique ?_ (D.hasValueAt_pointHom E' hc1₂ hc2₂ z hz1 (t i))
      rw [hbase _ hmem, D.expand_of_mem _ hmem, map_C]
      exact hasValueAt_C z _
    · have e : (⟨j + (i - j : ℕ), by have := i.2; omega⟩ : Fin n) = i := Fin.ext (by
        simp only
        omega)
      have := hfib ⟨i - j, by have := i.2; omega⟩
      rwa [e] at this
  have hM : (φ : K →+* E'.Q).comp (algebraMap M K) = (ψ : K →+* E'.Q).comp (algebraMap M K) := by
    ext x
    exact algHom_eq_of_mem_adjoin t φ ψ hψt x.2
  -- `φ` is within `c |η'(h)|` of `η'`, so `|φ(h)| ≤ |η'(h)|`, with equality if `η'(h) ≠ 0`.
  have hφle : ∀ h, E'.val (φ h) ≤ E.val (L.η' h) := by
    intro h
    have h1 := hφ h
    rw [hval] at h1
    have : φ h = (φ h - E'.i (L.η' h)) + E'.i (L.η' h) := by ring
    rw [this]
    refine (E'.val.map_add _ _).trans (max_le (h1.trans ?_) (hval _).le)
    exact mul_le_of_le_one_left zero_le hc1'.le
  have hφeq : ∀ h, L.η' h ≠ 0 → E'.val (φ h) = E.val (L.η' h) := by
    intro h hh
    rw [← hval]
    refine E'.val.map_eq_of_sub_lt ?_
    calc E'.val (φ h - E'.i (L.η' h)) ≤ c * E'.val (E'.i (L.η' h)) := hφ h
      _ < E'.val (E'.i (L.η' h)) := by
        refine mul_lt_of_lt_one_left ?_ hc1'
        rw [hval]
        exact (Valuation.pos_iff _).2 hh
  have : IsAlgClosed E'.Q := E'.isLarge.isAlgClosed
  have hR : 1 ≤ R := le_max_left _ _
  have hcR : ∀ i, E'.val ((φ : K →+* E'.Q) (algebraMap M K (F.coeff i))) ≤ R := by
    intro i
    show E'.val (φ (algebraMap M K (F.coeff i))) ≤ R
    refine (hφle _).trans ?_
    by_cases hi : i ≤ d
    · exact le_max_of_le_right (Finset.le_sup
        (f := fun i => E.val (L.η' (algebraMap M K (F.coeff i))))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi), map_zero, map_zero, map_zero]
      exact zero_le
  have hlt : E'.val ((φ : K →+* E'.Q) y - (ψ : K →+* E'.Q) y) * R ^ (d - 2) <
      E'.val ((φ : K →+* E'.Q) (Polynomial.aeval y (Polynomial.derivative F))) := by
    show E'.val (φ y - ψ y) * R ^ (d - 2) < E'.val (φ (Polynomial.aeval y (Polynomial.derivative F)))
    rw [hφeq _ hder']
    have h1 : E'.val (φ y - E'.i (L.η' y)) ≤ c * B := by
      have := hφ y
      rwa [hval] at this
    have h2 : E'.val (ψ y - E'.i (L.η' y)) ≤ B * (c * q) :=
      D.valuation_pointHom_sub_le_mul E' hc1₂ hc2₂ hz1 hzr hr1.le y
    have h3 : E'.val (φ y - ψ y) ≤ c * (B * (1 + q)) := by
      have : φ y - ψ y = (φ y - E'.i (L.η' y)) - (ψ y - E'.i (L.η' y)) := by ring
      rw [this]
      refine E'.val.map_sub_le (h1.trans ?_) (h2.trans ?_)
      · exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right zero_le (le_add_of_nonneg_right zero_le)) zero_le
      · calc B * (c * q) = c * (B * q) := by ring
          _ ≤ c * (B * (1 + q)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le) zero_le) zero_le
    calc E'.val (φ y - ψ y) * R ^ (d - 2) ≤ c * (B * (1 + q)) * R ^ (d - 2) :=
          mul_le_mul_of_nonneg_right h3 zero_le
      _ = c * (B * (1 + q) * R ^ (d - 2)) := by ring
      _ < Dv := hcK
  have hφψ := LargeField.ringHom_eq_of_valuation_sub_lt E'.val hM hint hy hR hcR hlt
  refine ⟨z, fun m => (hzr m).trans_lt hr1, fun h => ?_⟩
  have : φ h = ψ h := DFunLike.congr_fun hφψ h
  rw [this]
  exact D.hasValueAt_pointHom E' hc1₂ hc2₂ z hz1 h

/-- **Countable covering of the full hull** (step F26-3e). The full hull of a chart has countable
covering, with the single embedding `η'` and the identity automorphism. -/
theorem isCountablyCovering_fullHull [CharP K p] (hS : IsLevelModel k p v w η t s j hj κ S W β) :
    (D.fullHull hS).IsCountablyCovering := by
  obtain ⟨c, hc0, H⟩ := D.exists_hasValueAt_expand hS.stateFrame
  refine ⟨c, hc0, fun E' => ⟨{E'.i.comp L.η'}, Set.countable_singleton _, fun φ hφ hbase => ?_⟩⟩
  obtain ⟨z, hz, hval⟩ := H E' φ hφ hbase
  refine ⟨E'.i.comp L.η', rfl, AlgEquiv.refl, isTrivialOnGraded_refl, fun h => rfl, z, hz,
    fun h => ⟨φ h, ?_, rfl⟩⟩
  rw [D.ex_fullHull hS h, ← D.expand_apply h]
  exact hval h

end HullChart

/-- **Countable covering for small charts** (step F26-3e). There is a bound `ρ₀ > 0` such that the
full hull of every chart of radius at most `ρ₀` has countable covering; any bound works. -/
theorem exists_isCountablyCovering [CharP K p] (Y : L.TaylorData)
    (hS : IsLevelModel k p v w η t s j hj κ S W β) :
    ∃ ρ₀ : ℝ≥0, 0 < ρ₀ ∧ ∀ C : Y.HullChart, C.ρ ≤ ρ₀ → (C.fullHull hS).IsCountablyCovering :=
  ⟨1, one_pos, fun C _ => C.isCountablyCovering_fullHull hS⟩

end TaylorData

end LevelTower

variable (k : Type u) [Field k] (p : ℕ)

/-- **The full hull** (step of item F26). Every big extension `E₁` works as `E₂`: Taylor data in a
larger big extension have the full hull of a chart, which has countable covering and is not
contracted. The chart takes `a` in `K` with `0 < |a| < 1`, which exists since `v` is nontrivial. -/
theorem existsCountableFullHull : ExistsCountableFullHull k p := by
  intro K _ _ _ v n t s j hj P _ _ w η κ S W β hS E₁
  refine ⟨E₁, AlgHom.id k E₁.Q, fun _ => rfl, fun _ => rfl, ?_⟩
  intro E _ e _ _ L Y
  haveI := hS.stateFrame.isNontrivial
  obtain ⟨a, ha0, ha1⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  obtain ⟨N, lift, h1, h2, h3, h4, h5, h6⟩ :=
    Y.exists_lift hS a (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr ha0)) ha1
  let D : Y.HullChart := ⟨a, N, lift, v a, ha1, ha0, h1, h2, h3, h4, h5, h6⟩
  exact ⟨D.fullHull hS, D.isCountablyCovering_fullHull hS, D.isNonContracted_fullHull hS⟩

end Model

end Singularity
