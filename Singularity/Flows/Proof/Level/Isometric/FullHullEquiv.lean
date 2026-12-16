/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Graded
import Singularity.Flows.Proof.Level.AffineChange
import Singularity.Flows.Proof.Level.FibreHull
import Singularity.Flows.Proof.Level.Hull
import Singularity.Flows.Proof.Level.Isometric.FullHullOfLift

/-!
# The full hull of a chart

This file is the third part of step F26-3d of item F26 of the plan for Statement F (issue #1434),
in the route of the full hull (Step 3 of that route). The hull series `ex(h) = taylor(η'(h))(lift)`
of a chart `D` (`Singularity.Model.LevelTower.TaylorData.HullChart`) are homogeneous, so they form
a polydisc hull of `K` over the base field, and with the lift of `D` a full hull, which is not
contracted.

## Main results

* `Singularity.Model.LevelTower.TaylorData.HullChart.isHomogeneousExpansion`: the hull series are
  homogeneous.
* `Singularity.Model.LevelTower.TaylorData.HullChart.fullHull`: the full hull of a chart, with
  `Singularity.Model.LevelTower.TaylorData.HullChart.ex_fullHull` and
  `Singularity.Model.LevelTower.TaylorData.HullChart.lift_fullHull`.
* `Singularity.Model.LevelTower.TaylorData.HullChart.isNonContracted_fullHull`: this full hull is
  not contracted.

## Proof

Let `E''` be a big extension, `z` a point of its closed unit polydisc and `λ = η'(a^N)`. The hull
series are bounded on the polydisc of radius `2`, so they have values `ψ(h) = ex(h)(z)`, and `ψ` is
a `k`-algebra map with `|ψ(h) - η'(h)| ≤ |η'(h)| / 2`. So `ψ = g ∘ η'` for an automorphism `g` of
`E''` trivial on the graded ring (`Singularity.LargeField.exists_algEquiv_comp_eq`). Put
`u = g(λ) / λ`, of absolute value `1`. The maps `h ↦ g(ex(h))`, applying `g` to the coefficients,
and `h ↦ ex(h)(z + u X)` (`Singularity.Hull.affineChange`) have the same constant terms `ψ(h)`, are
constant on the base members of `t`, and send `t_(j+m)` to `η'(t_(j+m)) + λ z_m + g(λ) X_m`, so they
are equal by `Singularity.Polydisc.algHom_ext_of_isSeparable`. Hence
`(∑ g(c_s) ex(h_s))(z + u X) = g(∑ c_s ex(h_s))`, and the sup norms agree since the affine change
(`Singularity.Hull.unitNorm_affineChange`) and `g` keep them. The hull is not contracted since
`X_m = λ⁻¹ (ex(t_(j+m)) - η'(t_(j+m)))`.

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

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K}
  {s j : ℕ} {hj : j ≤ n} {κ : QuotientKind} {S : PowerSeriesModel p w η t j}
  {W β : Fin j → MvPowerSeries (Fin j) P}

namespace LevelTower

variable {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

namespace HullChart

variable {Y : L.TaylorData} (D : Y.HullChart)

section Wide

variable (E' : BigIsometricExtension k E.val)

/-- The nonconstant coefficients of a hull series are at most `|η'(h)| / 2`. -/
theorem valuation_coeff_expand_sub_le (h : K) (u : Fin (n - j) →₀ ℕ) :
    E.val (coeff u (D.expand h - C (L.η' h))) ≤ E.val (L.η' h) / 2 := by
  by_cases hu : u = 0
  · subst hu
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_C, constantCoeff_expand,
      sub_self, map_zero]
    exact zero_le
  rw [map_sub, coeff_C, ite_eq_right hu, sub_zero]
  have hb := D.valuation_coeff_expand_mul_le h u
  have hdeg : u.degree ≠ 0 := fun h0 => hu ((Finsupp.degree_eq_zero_iff u).1 h0)
  have h2 : (2 : ℝ) ≤ 2 ^ u.degree := le_self_pow₀ one_le_two hdeg
  have h0 : (0 : ℝ) ≤ E.val (coeff u (D.expand h)) := NNReal.coe_nonneg _
  rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_two, le_div_iff₀ two_pos]
  nlinarith

/-- The hull series over a big extension are bounded on every polydisc of radius `|c| ≤ 2`. -/
theorem isWideBounded_map_expand {c : E'.Q} (hc2 : E'.val c ≤ 2) (h : K) :
    IsWideBounded E'.val c (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.expand h)) := by
  refine isWideBounded_iff.2 ⟨E.val (L.η' h), fun u => ?_⟩
  rw [valuation_coeff_map (E'.i : E.Q →+* E'.Q) (fun x => E'.val_i x)]
  have hb := D.valuation_coeff_expand_mul_le h u
  have hc : (E'.val c : ℝ) ^ u.degree ≤ 2 ^ u.degree :=
    pow_le_pow_left₀ (NNReal.coe_nonneg _) (by exact_mod_cast hc2) _
  have h0 : (0 : ℝ) ≤ E.val (coeff u (D.expand h)) := NNReal.coe_nonneg _
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith

/-- The hull series over a big extension, as a ring map into the series bounded on the polydisc of
radius `|c| ≤ 2`. -/
def wideExpand {c : E'.Q} (hc2 : E'.val c ≤ 2) : K →+* wideBoundedSubring (Fin (n - j)) E'.val c :=
  ((MvPowerSeries.map (E'.i : E.Q →+* E'.Q)).comp D.expand.toRingHom).codRestrict _
    fun h => mem_wideBoundedSubring.2 (D.isWideBounded_map_expand E' hc2 h)

theorem coe_wideExpand {c : E'.Q} (hc2 : E'.val c ≤ 2) (h : K) :
    (D.wideExpand E' hc2 h : MvPowerSeries (Fin (n - j)) E'.Q) =
      MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.expand h) :=
  rfl

variable {c : E'.Q} (hc1 : 1 < E'.val c) (hc2 : E'.val c ≤ 2) (z : Fin (n - j) → E'.Q)
  (hz : ∀ l, E'.val (z l) ≤ 1)

/-- The values `ex(h)(z)` of the hull series at a point `z` of the closed unit polydisc, a
`k`-algebra map of `K`. -/
def pointHom : K →ₐ[k] E'.Q :=
  { (wideEval E'.isLarge.isSphericallyComplete hc1 z hz).comp (D.wideExpand E' hc2) with
    commutes' := fun a => by
      change valueAt E'.val z (MvPowerSeries.map (E'.i : E.Q →+* E'.Q)
        (D.expand (algebraMap k K a))) = _
      rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, map_C, valueAt_C]
      exact E'.i.commutes a }

theorem pointHom_apply (h : K) :
    D.pointHom E' hc1 hc2 z hz h =
      valueAt E'.val z (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.expand h)) :=
  rfl

theorem pointHom_eq_wideEval (h : K) :
    D.pointHom E' hc1 hc2 z hz h =
      wideEval E'.isLarge.isSphericallyComplete hc1 z hz (D.wideExpand E' hc2 h) :=
  rfl

theorem hasValueAt_pointHom (h : K) :
    HasValueAt E'.val z (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.expand h))
      (D.pointHom E' hc1 hc2 z hz h) :=
  (D.isWideBounded_map_expand E' hc2 h).hasValueAt_valueAt E'.isLarge.isSphericallyComplete hc1 hz

/-- The value of a hull series at a point of the closed unit polydisc is within `|η'(h)| / 2` of
`η'(h)`. -/
theorem valuation_pointHom_sub_le (h : K) :
    E'.val (D.pointHom E' hc1 hc2 z hz h - E'.i (L.η' h)) ≤ E.val (L.η' h) / 2 := by
  set f : wideBoundedSubring (Fin (n - j)) E'.val c :=
    D.wideExpand E' hc2 h - ⟨C (E'.i (L.η' h)), isWideBounded_C c _⟩
  have hf : (f : MvPowerSeries (Fin (n - j)) E'.Q) =
      MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.expand h - C (L.η' h)) := by
    change MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.expand h) - C (E'.i (L.η' h)) = _
    rw [map_sub, map_C]
    rfl
  have hv : D.pointHom E' hc1 hc2 z hz h - E'.i (L.η' h) =
      wideEval E'.isLarge.isSphericallyComplete hc1 z hz f := by
    rw [map_sub, ← pointHom_eq_wideEval, wideEval_apply]
    congr 1
    exact (valueAt_C z _).symm
  rw [hv, wideEval_apply]
  refine valuation_le_of_hasValueAt hz
    ((mem_wideBoundedSubring.1 f.2).hasValueAt_valueAt E'.isLarge.isSphericallyComplete hc1 hz)
    fun u => ?_
  rw [hf, valuation_coeff_map (E'.i : E.Q →+* E'.Q) (fun x => E'.val_i x)]
  exact D.valuation_coeff_expand_sub_le h u

/-- **The automorphism.** The values `ex(h)(z)` are `g(η'(h))` for an automorphism `g` trivial on
the graded ring. -/
theorem exists_algEquiv [CharP K p] :
    ∃ g : E'.Q ≃ₐ[k] E'.Q, IsTrivialOnGraded E'.val g ∧
      ∀ h : K, g (E'.i (L.η' h)) = D.pointHom E' hc1 hc2 z hz h := by
  have hp : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one E.Q p).resolve_right (CharP.char_ne_one (R := K) p)⟩
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have : CharP E'.Q p :=
    charP_of_injective_ringHom (f := (E'.i : E.Q →+* E'.Q)) (E'.i : E.Q →+* E'.Q).injective p
  obtain ⟨g, hg, hge⟩ := LargeField.exists_algEquiv_comp_eq E'.isLarge (E'.i.comp L.η')
    (D.pointHom E' hc1 hc2 z hz) fun x hx => by
      have hne : L.η' x ≠ 0 := (map_ne_zero L.η').2 hx
      have hpos : 0 < E.val (L.η' x) := (Valuation.pos_iff E.val).2 hne
      rw [AlgHom.comp_apply, E'.val_i]
      exact (D.valuation_pointHom_sub_le E' hc1 hc2 z hz x).trans_lt (half_lt_self hpos)
  exact ⟨g, hg, hge⟩

/-- The value `ex(t_(j+m))(z)` is `η'(t_(j+m)) + λ z_m`. -/
theorem pointHom_fib (m : Fin (n - j)) :
    D.pointHom E' hc1 hc2 z hz (t ⟨j + m, by have := m.2; omega⟩) =
      E'.i (L.η' (t ⟨j + m, by have := m.2; omega⟩)) + E'.i (L.η' (D.a ^ D.N)) * z m := by
  have he : D.wideExpand E' hc2 (t ⟨j + m, by have := m.2; omega⟩) =
      ⟨C (E'.i (L.η' (t ⟨j + m, by have := m.2; omega⟩))), isWideBounded_C c _⟩ +
        ⟨C (E'.i (L.η' (D.a ^ D.N))), isWideBounded_C c _⟩ * ⟨X m, isWideBounded_X c m⟩ :=
    Subtype.ext (by simp [coe_wideExpand, D.expand_fib])
  rw [pointHom_eq_wideEval, he, map_add, map_mul, wideEval_apply, wideEval_apply, wideEval_apply,
    valueAt_C, valueAt_C, (hasValueAt_X z m).valueAt_eq]

variable {E' z} {g : E'.Q ≃ₐ[k] E'.Q}

theorem valuation_div_self (hg : IsTrivialOnGraded E'.val g) :
    E'.val (g (E'.i (L.η' (D.a ^ D.N))) / E'.i (L.η' (D.a ^ D.N))) = 1 := by
  have hne : E'.i (L.η' (D.a ^ D.N)) ≠ 0 := (map_ne_zero _).2 D.η'_ne_zero
  rw [map_div₀, hg.valuation_eq, div_self ((Valuation.ne_zero_iff _).2 hne)]

variable (hu : ∀ l : Fin (n - j),
  E'.val ((fun _ => g (E'.i (L.η' (D.a ^ D.N))) / E'.i (L.η' (D.a ^ D.N))) l) ≤ 1)

/-- The hull series composed with the affine change `X ↦ z + u X`, `u = g(λ) / λ`, as a
`k`-algebra map of `K`. -/
def affineExpand : K →ₐ[k] MvPowerSeries (Fin (n - j)) E'.Q :=
  { (Subring.subtype _).comp ((affineChange E'.isLarge.isSphericallyComplete hc1 z
      (fun _ => g (E'.i (L.η' (D.a ^ D.N))) / E'.i (L.η' (D.a ^ D.N))) hz hu).comp
        (D.wideExpand E' hc2)) with
    commutes' := fun a => by
      have he : D.wideExpand E' hc2 (algebraMap k K a) =
          ⟨C (algebraMap k E'.Q a), isWideBounded_C c _⟩ :=
        Subtype.ext (by
          rw [coe_wideExpand, AlgHom.commutes, MvPowerSeries.algebraMap_apply, map_C,
            AlgHom.coe_toRingHom, AlgHom.commutes])
      change (affineChange E'.isLarge.isSphericallyComplete hc1 z
        (fun _ => g (E'.i (L.η' (D.a ^ D.N))) / E'.i (L.η' (D.a ^ D.N))) hz hu
          (D.wideExpand E' hc2 (algebraMap k K a))).1 = _
      rw [he, affineChange_C, MvPowerSeries.algebraMap_apply] }

theorem affineExpand_apply (h : K) :
    D.affineExpand hc1 hc2 hz hu h = (affineChange E'.isLarge.isSphericallyComplete hc1 z
      (fun _ => g (E'.i (L.η' (D.a ^ D.N))) / E'.i (L.η' (D.a ^ D.N))) hz hu
        (D.wideExpand E' hc2 h)).1 :=
  rfl

/-- **Transport by `g`.** Applying `g` to the coefficients of a hull series is the affine change
`X ↦ z + u X` with `u = g(λ) / λ`. -/
theorem map_map_expand_eq (hS : IsLevelModel k p v w η t s j hj κ S W β)
    (hge : ∀ h : K, g (E'.i (L.η' h)) = D.pointHom E' hc1 hc2 z hz h)
    (h : K) :
    MvPowerSeries.map (g : E'.Q →+* E'.Q) (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.expand h)) =
      D.affineExpand hc1 hc2 hz hu h := by
  have := hS.stateFrame.isSeparable
  have hcomp : ∀ f : MvPowerSeries (Fin (n - j)) E.Q,
      MvPowerSeries.map (g : E'.Q →+* E'.Q) (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) f) =
        mapAlgHom ((g : E'.Q →ₐ[k] E'.Q).comp E'.i) f := fun f => by
    ext u
    simp [mapAlgHom_apply, coeff_map]
  have hlam : E'.i (L.η' (D.a ^ D.N)) ≠ 0 := (map_ne_zero _).2 D.η'_ne_zero
  suffices hext : (mapAlgHom ((g : E'.Q →ₐ[k] E'.Q).comp E'.i)).comp D.expand =
      D.affineExpand hc1 hc2 hz hu by
    rw [hcomp]
    exact DFunLike.congr_fun hext h
  refine algHom_ext_of_isSeparable t _ _ (fun x => ?_) (fun i => ?_)
  · rw [AlgHom.comp_apply, ← hcomp, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_map,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_expand, RingHom.coe_coe]
    change g (E'.i (L.η' x)) = _
    rw [hge, pointHom_apply, affineExpand_apply]
    have hv := (hasValueAt_constantCoeff_affineChange E'.isLarge.isSphericallyComplete hc1 z
      (fun _ => g (E'.i (L.η' (D.a ^ D.N))) / E'.i (L.η' (D.a ^ D.N))) hz hu
        (D.wideExpand E' hc2 x)).valueAt_eq
    rw [coe_wideExpand] at hv
    exact hv
  · rw [AlgHom.comp_apply, ← hcomp, affineExpand_apply]
    by_cases hi : (i : ℕ) < j
    · have hmem : t i ∈ baseField k t j := IntermediateField.subset_adjoin k _ ⟨i, hi, rfl⟩
      have hgt : g (E'.i (L.η' (t i))) = E'.i (L.η' (t i)) := by
        rw [hge, pointHom_apply, D.expand_of_mem _ hmem, map_C, valueAt_C]
        rfl
      have he : D.wideExpand E' hc2 (t i) = ⟨C (E'.i (L.η' (t i))), isWideBounded_C c _⟩ :=
        Subtype.ext (by rw [coe_wideExpand, D.expand_of_mem _ hmem, map_C]; rfl)
      rw [he, affineChange_C, D.expand_of_mem _ hmem, map_C, map_C]
      exact congrArg C hgt
    · obtain ⟨m, hm⟩ : ∃ m : Fin (n - j), i = ⟨j + m, by clear hi; have := m.2; omega⟩ :=
        ⟨⟨i - j, by omega⟩, Fin.ext (by simp; omega)⟩
      subst hm
      have he : D.wideExpand E' hc2 (t ⟨j + m, by have := m.2; omega⟩) =
          ⟨C (E'.i (L.η' (t ⟨j + m, by have := m.2; omega⟩))), isWideBounded_C c _⟩ +
            ⟨C (E'.i (L.η' (D.a ^ D.N))), isWideBounded_C c _⟩ * ⟨X m, isWideBounded_X c m⟩ :=
        Subtype.ext (by simp [coe_wideExpand, D.expand_fib])
      have hgt := hge (t ⟨j + m, by have := m.2; omega⟩)
      rw [D.pointHom_fib] at hgt
      have hCu : (C (E'.i (L.η' (D.a ^ D.N))) : MvPowerSeries (Fin (n - j)) E'.Q) *
          C (g (E'.i (L.η' (D.a ^ D.N))) / E'.i (L.η' (D.a ^ D.N))) =
            C (g (E'.i (L.η' (D.a ^ D.N)))) := by
        rw [← map_mul, mul_div_cancel₀ _ hlam]
      rw [he, map_add, map_mul, Subring.coe_add, Subring.coe_mul, affineChange_C, affineChange_C,
        affineChange_X, D.expand_fib, map_add, map_mul, map_add, map_mul, map_C, map_C, map_X,
        map_C, map_C, map_X]
      change C (g (E'.i _)) + C (g (E'.i _)) * X m = _
      rw [hgt, map_add, map_mul, ← hCu]
      ring

/-- **Sup norms.** Applying `g` to the coefficients of a combination of hull series keeps its sup
norm. -/
theorem unitNorm_sum_eq (hS : IsLevelModel k p v w η t s j hj κ S W β)
    (hg : IsTrivialOnGraded E'.val g)
    (hge : ∀ h : K, g (E'.i (L.η' h)) = D.pointHom E' hc1 hc2 z hz h)
    (r : ℕ) (cs : Fin r → E'.Q) (hs : Fin r → (⊤ : IntermediateField k K)) :
    unitNorm E'.val (∑ l, g (cs l) • MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.ex (hs l))) =
      unitNorm E'.val (∑ l, cs l • MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.ex (hs l))) := by
  have hu : ∀ l : Fin (n - j),
      E'.val ((fun _ => g (E'.i (L.η' (D.a ^ D.N))) / E'.i (L.η' (D.a ^ D.N))) l) ≤ 1 :=
    fun _ => (D.valuation_div_self hg).le
  set G : wideBoundedSubring (Fin (n - j)) E'.val c :=
    ∑ l, ⟨C (g (cs l)), isWideBounded_C c _⟩ * D.wideExpand E' hc2 (hs l) with hGdef
  have hG : (G : MvPowerSeries (Fin (n - j)) E'.Q) =
      ∑ l, g (cs l) • MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.ex (hs l)) := by
    rw [hGdef, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Subring.coe_mul, smul_eq_C_mul]
    rfl
  have hA : (affineChange E'.isLarge.isSphericallyComplete hc1 z
      (fun _ => g (E'.i (L.η' (D.a ^ D.N))) / E'.i (L.η' (D.a ^ D.N))) hz hu G).1 =
      MvPowerSeries.map (g : E'.Q →+* E'.Q)
        (∑ l, cs l • MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (D.ex (hs l))) := by
    rw [hGdef, map_sum, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Subring.coe_mul, affineChange_C, smul_eq_C_mul, map_mul, map_C, ex,
      AlgHom.comp_apply, ← affineExpand_apply, ← D.map_map_expand_eq hc1 hc2 hz hu hS hge]
    rfl
  rw [← hG, ← unitNorm_affineChange E'.isLarge.isSphericallyComplete hc1 z _ hz hu E'.isLarge
    (fun _ => D.valuation_div_self hg) G, hA, unitNorm_map (g : E'.Q →+* E'.Q)
    (fun x => hg.valuation_eq x)]

end Wide

/-- **Homogeneity.** The hull series of a chart are homogeneous. -/
theorem isHomogeneousExpansion [CharP K p] (hS : IsLevelModel k p v w η t s j hj κ S W β) :
    IsHomogeneousExpansion E.val L.η' D.ex := by
  intro E' z hz
  obtain ⟨c, hc⟩ := E'.isLarge.surjective 2
  have hc1 : 1 < E'.val c := by rw [hc]; norm_num
  have hc2 : E'.val c ≤ 2 := hc.le
  obtain ⟨g, hg, hge⟩ := D.exists_algEquiv E' hc1 hc2 z hz
  refine ⟨g, hg, fun h => ?_, fun r cs hs => D.unitNorm_sum_eq hc1 hc2 hz hS hg hge r cs hs⟩
  rw [hge]
  exact D.hasValueAt_pointHom E' hc1 hc2 z hz h

/-- **The full hull of a chart.** The hull series of a chart form a polydisc hull of `K` over the
base field, and with the lift of the chart a full hull. -/
def fullHull [CharP K p] (hS : IsLevelModel k p v w η t s j hj κ S W β) : Y.FullHull where
  H :=
    { ex := D.ex
      isUnitRestricted := D.isUnitRestricted_ex
      constantCoeff_ex := D.constantCoeff_ex
      valuation_coeff_lt := D.valuation_coeff_ex_lt
      ex_of_mem := D.ex_of_mem
      X_mem_span := D.X_mem_span
      exists_equiv := D.isHomogeneousExpansion hS
      unitNorm_invariant := fun E' g hg r c h => D.unitNorm_invariant hS E' g hg r c h }
  lift := D.lift
  valuation_coeff_lift_le a u := (D.valuation_coeff_lift_le a u).trans D.ρ_lt_one.le
  constantCoeff_lift := D.constantCoeff_lift
  subst_lift_taylor h := (D.ex_apply ⟨h, trivial⟩).symm
  subst_lift_base := D.subst_lift_base

theorem ex_fullHull [CharP K p] (hS : IsLevelModel k p v w η t s j hj κ S W β) (h : K) :
    (D.fullHull hS).H.ex ⟨h, trivial⟩ = subst D.lift (Y.taylor ⟨L.η' h, L.map_mem_KK h⟩) :=
  D.ex_apply ⟨h, trivial⟩

theorem lift_fullHull [CharP K p] (hS : IsLevelModel k p v w η t s j hj κ S W β) :
    (D.fullHull hS).lift = D.lift :=
  rfl

/-- **Non-contraction.** The full hull of a chart is not contracted: the hull variables
`X_m = λ⁻¹ (ex(t_(j+m)) - η'(t_(j+m)))` are themselves combinations of the nonconstant parts of
the hull series. -/
theorem isNonContracted_fullHull [CharP K p] (hS : IsLevelModel k p v w η t s j hj κ S W β) :
    (D.fullHull hS).IsNonContracted := by
  classical
  refine ⟨n - j, fun m => X m, fun m => ⟨D.X_mem_span_sub m, fun u => ?_⟩,
    fun l => ⟨MvPolynomial.X l, fun u => ?_, fun u => ?_⟩⟩
  · rw [coeff_X]
    split_ifs <;> simp
  · rw [MvPolynomial.coeff_X]
    split_ifs <;> simp
  · rw [MvPolynomial.aeval_X, sub_self, map_zero, map_zero]
    exact zero_lt_one

end HullChart

end TaylorData

end LevelTower

end Model

end Singularity
