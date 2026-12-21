/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.DichotomySplit

/-!
# Lines through an arc, and two consequences of injectivity on flat level data

Part of item R-W of the plan for Statement F (issue #1434), toward the hypothesis `hIM` of
`existsFibreSystem_of_leafDisc`. Let `Y` be flat level data at level `j + 1` with a line flow `L`
of speed `λ`, `E` a big isometric extension of `P`, and `a` a family of integral series over `E`
without constant terms such that `β_m(a)` is the constant `η(t_m)` for every `m` but the last.

## Main results

* `Singularity.Model.coeff_lineSeries`: the coefficient of `Z^d` in the restriction `f(γ Z)` of
  `f` to a line is the value at `γ` of the part of `f` of total degree `d`.
* `Singularity.Model.valueAt_lineSeries`: the values of `f(γ Z)` are those of `f` at `γ ζ`.
* `Singularity.Model.LevelData.exists_line_of_coeff_gt`: if a coefficient of `g` exceeds `|λ|`,
  so does a coefficient of `g(γ Z)` for some `γ` with entries of absolute value at most `1`.
* `Singularity.Model.LevelData.fibreConst_of_injOn_flat`: where the last `β(a)` agrees at two
  points of the open unit polydisc, so does `a`.
* `Singularity.Model.LevelData.eq_orbit_of_injOn_flat`: if the last `β(a)` at `z` is
  `η(t_j) + λ s` with `|s| < 1`, then `a(z)` is the point `s` of the orbit of the origin under `L`.
* `Singularity.Model.LineFlow.coeff_orbit_X`: the coefficient of `X^e`, `e > 0`, of that orbit
  is `ψ_e(u_l)`.

## Proof

Substituting `γ_i Z` for `X_i` sends `X^u` to `γ^u Z^|u|`. The large field `E` has an uncountable
set of elements of absolute value `1` at mutual distance `1`, and the maximum modulus principle
(`Singularity.Polydisc.exists_le_valuation_eval`) picks `γ` there so that the degree `d` part at
`γ` dominates each of its coefficients. In the fibre and leaf statements both points lie in the
open unit polydisc with the same values of every `β_m`, so they agree by
`Singularity.Model.LevelData.injOn_flat`; on the orbit, `β_m` is `β_m(0) + λ s` for the last index
and `β_m(0)` otherwise (`Singularity.LineFlows.IsLineFlow.subst_orbit`). On the time axis only the
powers of the time survive, which reads the orbit coefficients off the flow.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull

section Line

variable {R : Type*} [CommRing R] {σ : Type*}

/-- The restriction `f(γ Z)` of a series `f` to the line through the origin in the direction `γ`:
the series in one variable obtained by substituting `γ_i Z` for `X_i`. -/
def lineSeries (γ : σ → R) (f : MvPowerSeries σ R) : MvPowerSeries (Fin 1) R :=
  subst (fun i => C (γ i) * X 0) f

/-- The part of total degree `d` of a series, as a polynomial. -/
def degreePart [Finite σ] (d : ℕ) (f : MvPowerSeries σ R) : MvPolynomial σ R :=
  MvPolynomial.homogeneousComponent d (truncTotal (d + 1) f)

/-- The coefficients of the part of degree `d`: those of `f` in total degree `d`, and `0`
elsewhere. -/
theorem coeff_degreePart [Finite σ] (d : ℕ) (f : MvPowerSeries σ R) (u : σ →₀ ℕ) :
    (degreePart d f).coeff u = if u.degree = d then coeff u f else 0 := by
  rw [degreePart, MvPolynomial.coeff_homogeneousComponent, coeff_truncTotal_eq_ite]
  split_ifs <;> first | rfl | omega

/-- On the line, the monomial `X^u` becomes `γ^u Z^|u|`. -/
theorem prod_line_pow (γ : σ → R) (u : σ →₀ ℕ) :
    (u.prod fun i e => (C (γ i) * X 0 : MvPowerSeries (Fin 1) R) ^ e) =
      C (u.prod fun i e => γ i ^ e) * X 0 ^ u.degree := by
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

/-- **Coefficients on a line.** The coefficient of `Z^d` in `f(γ Z)` is the value at `γ` of the
part of `f` of total degree `d`. -/
theorem coeff_lineSeries [Fintype σ] (γ : σ → R) (f : MvPowerSeries σ R) (d : ℕ) :
    coeff (Finsupp.single 0 d) (lineSeries γ f) = MvPolynomial.eval γ (degreePart d f) := by
  classical
  have hs : HasSubst (fun i => (C (γ i) * X 0 : MvPowerSeries (Fin 1) R)) :=
    hasSubst_of_constantCoeff_zero fun i => by simp
  rw [lineSeries, coeff_subst hs, MvPolynomial.eval_eq,
    finsum_eq_sum_of_support_subset _ (s := (degreePart d f).support) ?_]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [prod_line_pow, coeff_C_mul, coeff_X_pow, coeff_degreePart, smul_eq_mul]
    by_cases h : u.degree = d
    · simp [h, Finsupp.prod]
    · simp [h, Ne.symm h]
  · intro u hu
    rw [Function.mem_support, prod_line_pow, coeff_C_mul, coeff_X_pow, smul_eq_mul] at hu
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff, coeff_degreePart]
    by_cases h : u.degree = d
    · simpa [h] using left_ne_zero_of_mul hu
    · simp [Ne.symm h] at hu

/-- **Values on a line.** For a bounded series `f` and a direction `γ` with entries of absolute
value at most `1`, the value of `f(γ Z)` at a point `ζ` of the open unit disc is the value of `f`
at `γ ζ`. -/
theorem valueAt_lineSeries {Q : Type*} [Field Q] {v : Valuation Q ℝ≥0} [Fintype σ]
    (hsc : IsSphericallyComplete v) {γ : σ → Q} (hγ : ∀ i, v (γ i) ≤ 1) {f : MvPowerSeries σ Q}
    (hf : IsUnitBounded v f) {ζ : Fin 1 → Q} (hζ : InOpenUnitPolydisc v ζ) :
    valueAt v ζ (lineSeries γ f) = valueAt v (fun i => γ i * ζ 0) f := by
  rw [lineSeries, Model.valueAt_subst (r := fun i => C (γ i) * X 0) hsc (fun i u => ?_)
    (fun i => by simp) hf hζ]
  · congr 1
    funext i
    exact ((hasValueAt_X ζ 0).C_mul (γ i)).valueAt_eq
  · show v (coeff u (C (γ i) * X 0 : MvPowerSeries (Fin 1) Q)) ≤ 1
    rw [coeff_C_mul, map_mul]
    refine mul_le_one' (hγ i) ?_
    rw [coeff_X]
    split_ifs <;> simp

/-- On the time axis `X_none ↦ Z`, `X_(some m) ↦ 0`, the coefficient of `Z^e` of a series is its
coefficient of `X_none^e`. -/
theorem coeff_subst_line_timeAxis {F : Type*} [Field F] [Finite σ] (f : MvPowerSeries (Option σ) F)
    (e : ℕ) :
    coeff (Finsupp.single 0 e) (subst (LineFlows.line (LineFlows.timeAxis : Option σ → F)
      (X 0 : MvPowerSeries (Fin 1) F)) f) = coeff (Finsupp.single none e) f := by
  classical
  rw [coeff_subst (LineFlows.hasSubst_line _ (constantCoeff_X 0)),
    finsum_eq_single _ (Finsupp.single none e)]
  · rw [Finsupp.prod_single_index (by simp)]
    simp [LineFlows.line, LineFlows.timeAxis, coeff_X_pow]
  · intro d hd
    by_cases hs : ∃ m, d (some m) ≠ 0
    · obtain ⟨m, hm⟩ := hs
      rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm)
        (by simp [LineFlows.line, LineFlows.timeAxis, hm]), map_zero, smul_zero]
    · simp only [not_exists, not_not] at hs
      have hd' : d = Finsupp.single none (d none) := by
        ext o
        cases o <;> simp [hs]
      have hne : d none ≠ e := fun h => hd (hd'.trans (by rw [h]))
      rw [hd', Finsupp.prod_single_index (by simp)]
      simp [LineFlows.line, LineFlows.timeAxis, coeff_X_pow, hne.symm]

end Line

section Level

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n}

/-- The orbit of the origin under a line flow, in one variable, has integral coefficients. -/
theorem LineFlow.hasIntegralCoeffs_orbit_X {Y : LevelData p w η t (j + 1) hj .flat}
    (L : LineFlow Y) (l : Fin (j + 1)) :
    HasIntegralCoeffs w (LineFlows.orbit L.φ (X 0 : MvPowerSeries (Fin 1) P) l) :=
  L.isLineFlow.valuation_coeff_orbit_le (constantCoeff_X 0) (fun u => by
    show w (coeff u (X 0 : MvPowerSeries (Fin 1) P)) ≤ 1
    rw [coeff_X]
    split_ifs <;> simp) l

/-- The orbit of the origin under a line flow, in one variable, has no constant terms. -/
theorem LineFlow.constantCoeff_orbit_X {Y : LevelData p w η t (j + 1) hj .flat}
    (L : LineFlow Y) (l : Fin (j + 1)) :
    constantCoeff (LineFlows.orbit L.φ (X 0 : MvPowerSeries (Fin 1) P) l) = 0 :=
  L.isLineFlow.constantCoeff_orbit (constantCoeff_X 0) l

/-- **Coefficients of the orbit.** For `e > 0`, the coefficient of `X^e` in the `l`-th entry of
the orbit of the origin under `L` is `ψ_e(u_l)`. -/
theorem LineFlow.coeff_orbit_X {Y : LevelData p w η t (j + 1) hj .flat} (L : LineFlow Y)
    (l : Fin (j + 1)) {e : ℕ} (he : 0 < e) :
    coeff (Finsupp.single 0 e) (LineFlows.orbit L.φ (X 0 : MvPowerSeries (Fin 1) P) l) =
      ((PowerSeries.coeff e (L.ψ (Y.T.u l)) : Y.T.K') : P) := by
  have h := L.coeff_φ l e 0 he
  rw [Finsupp.mapDomain_zero, add_zero, coeff_zero_eq_constantCoeff_apply,
    Y.constantCoeff_tay'] at h
  rw [LineFlows.orbit, coeff_subst_line_timeAxis, h]

/-- **A line keeping a large coefficient.** If some coefficient of `g` over `E` has absolute value
larger than `|λ|`, there is a direction `γ` with entries of absolute value at most `1` such that
some coefficient of `g(γ Z)` still has absolute value larger than `|λ|`. -/
theorem LevelData.exists_line_of_coeff_gt (Y : LevelData p w η t (j + 1) hj .flat)
    (L : LineFlow Y) (E : BigIsometricExtension k w) {m' : ℕ} {g : MvPowerSeries (Fin m') E.Q}
    (hg : ∃ u, E.val (E.i L.lam) < E.val (coeff u g)) :
    ∃ γ : Fin m' → E.Q, (∀ i, E.val (γ i) ≤ 1) ∧
      ∃ d, E.val (E.i L.lam) < E.val (coeff d (lineSeries γ g)) := by
  classical
  obtain ⟨u, hu⟩ := hg
  obtain ⟨S, hSc, hS⟩ := E.isLarge.exists_uncountable
  have hS1 : ∀ s ∈ S, E.val s = 1 := fun s hs => by
    simpa using hS (MvPolynomial.X ⟨s, hs⟩) (MvPolynomial.X_ne_zero _)
  have hS2 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → E.val (s - s') = 1 := fun s hs s' hs' hne => by
    simpa using hS (MvPolynomial.X ⟨s, hs⟩ - MvPolynomial.X ⟨s', hs'⟩)
      (sub_ne_zero.2 (MvPolynomial.X_injective.ne fun h => hne (congrArg Subtype.val h)))
  obtain ⟨γ, hγ, hmax⟩ := Polydisc.exists_le_valuation_eval (fun h => hSc h.countable)
    (fun s hs => (hS1 s hs).le) hS2 (degreePart u.degree g) one_ne_zero
  refine ⟨γ, fun i => (hS1 _ (hγ i)).le, Finsupp.single 0 u.degree, hu.trans_le ?_⟩
  simpa [coeff_lineSeries, coeff_degreePart] using hmax u

/-- The value of `β_m(a)` at `z` is the value of `β_m` at the point `a(z)`. -/
theorem LevelData.valueAt_subst_β (Y : LevelData p w η t (j + 1) hj .flat)
    (E : BigIsometricExtension k w) {σ : Type*} [Fintype σ]
    {a : Fin (j + 1) → MvPowerSeries σ E.Q}
    (ha : ∀ l, constantCoeff (a l) = 0 ∧ ∀ u, E.val (coeff u (a l)) ≤ 1) {z : σ → E.Q}
    (hz : InOpenUnitPolydisc E.val z) (m : Fin (j + 1)) :
    valueAt E.val z (subst a (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m))) =
      valueAt E.val (fun l => valueAt E.val z (a l))
        (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m)) :=
  Model.valueAt_subst E.isLarge.isSphericallyComplete (fun l => (ha l).2) (fun l => (ha l).1)
    ((Y.isQuotientCoordinates.baseMap_eq m).1.map (E.i : P →+* E.Q) E.val_i) hz

/-- **Fibre constancy.** If the last coordinate `β(a)` takes the same value at two points of the
open unit polydisc, then so does every entry of `a`. -/
theorem LevelData.fibreConst_of_injOn_flat [Fact p.Prime] (Y : LevelData p w η t (j + 1) hj .flat)
    (E : BigIsometricExtension k w) {σ : Type*} [Fintype σ]
    {a : Fin (j + 1) → MvPowerSeries σ E.Q}
    (ha : ∀ l, constantCoeff (a l) = 0 ∧ ∀ u, E.val (coeff u (a l)) ≤ 1)
    (hfix : ∀ m, m ≠ Fin.last j → subst a (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m)) =
      C (E.i (η (t (Fin.castLE hj m)))))
    {z z' : σ → E.Q} (hz : InOpenUnitPolydisc E.val z) (hz' : InOpenUnitPolydisc E.val z')
    (h : valueAt E.val z (subst a (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β (Fin.last j)))) =
      valueAt E.val z' (subst a (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β (Fin.last j))))) :
    ∀ l, valueAt E.val z (a l) = valueAt E.val z' (a l) := by
  have hsc := E.isLarge.isSphericallyComplete
  have key : ∀ m, valueAt E.val (fun l => valueAt E.val z (a l))
      (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m)) = valueAt E.val
        (fun l => valueAt E.val z' (a l)) (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m)) := by
    intro m
    rw [← Y.valueAt_subst_β E ha hz, ← Y.valueAt_subst_β E ha hz']
    by_cases hm : m = Fin.last j
    · subst hm
      exact h
    · rw [hfix m hm, (hasValueAt_C z _).valueAt_eq, (hasValueAt_C z' _).valueAt_eq]
  have hb := Y.injOn_flat E
    (inOpenUnitPolydisc_valueAt_of_constantCoeff hsc (fun l => (ha l).2) (fun l => (ha l).1) hz)
    (inOpenUnitPolydisc_valueAt_of_constantCoeff hsc (fun l => (ha l).2) (fun l => (ha l).1) hz')
    key
  exact fun l => congrFun hb l

/-- **The leaf identity.** If the last coordinate `β(a)` at `z` is `η(t_j) + λ s` with `|s| < 1`,
then `a(z)` is the point of parameter `s` on the orbit of the origin under `L`, carried to `E`. -/
theorem LevelData.eq_orbit_of_injOn_flat [Fact p.Prime] (Y : LevelData p w η t (j + 1) hj .flat)
    (L : LineFlow Y) (E : BigIsometricExtension k w) {σ : Type*} [Fintype σ]
    {a : Fin (j + 1) → MvPowerSeries σ E.Q}
    (ha : ∀ l, constantCoeff (a l) = 0 ∧ ∀ u, E.val (coeff u (a l)) ≤ 1)
    (hfix : ∀ m, m ≠ Fin.last j → subst a (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m)) =
      C (E.i (η (t (Fin.castLE hj m)))))
    {z : σ → E.Q} (hz : InOpenUnitPolydisc E.val z) {s : E.Q} (hs : E.val s < 1)
    (h : valueAt E.val z (subst a (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β (Fin.last j)))) =
      E.i (η (lastBase t hj)) + E.i L.lam * s) :
    ∀ l, valueAt E.val z (a l) = valueAt E.val (fun _ : Fin 1 => s)
      (MvPowerSeries.map (E.i : P →+* E.Q)
        (LineFlows.orbit L.φ (X 0 : MvPowerSeries (Fin 1) P) l)) := by
  have hsc := E.isLarge.isSphericallyComplete
  set O : Fin (j + 1) → MvPowerSeries (Fin 1) P := LineFlows.orbit L.φ (X 0)
  have hOs : HasSubst O := hasSubst_of_constantCoeff_zero L.constantCoeff_orbit_X
  have hOi : ∀ l, HasIntegralCoeffs E.val (MvPowerSeries.map (E.i : P →+* E.Q) (O l)) := fun l =>
    (L.hasIntegralCoeffs_orbit_X l).map (E.i : P →+* E.Q) E.val_i
  have hO0 : ∀ l, constantCoeff (MvPowerSeries.map (E.i : P →+* E.Q) (O l)) = 0 := fun l => by
    rw [constantCoeff_map, L.constantCoeff_orbit_X, map_zero]
  have hs' : InOpenUnitPolydisc E.val fun _ : Fin 1 => s := fun _ => hs
  have hR : ∀ m, subst O (Y.β m) =
      C (constantCoeff (Y.β m)) + if m = Fin.last j then C L.lam * X 0 else 0 := fun m => by
    rw [← baseSeries_eq_β Y m]
    exact L.isLineFlow.subst_orbit (constantCoeff_X 0) m
  have hc : ∀ m, constantCoeff (Y.β m) = η (t (Fin.castLE hj m)) := fun m => by
    rw [← baseSeries_eq_β Y m, baseSeries, Y.constantCoeff_tay']
  have key : ∀ m, valueAt E.val (fun l => valueAt E.val z (a l))
      (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m)) = valueAt E.val
        (fun l => valueAt E.val (fun _ : Fin 1 => s) (MvPowerSeries.map (E.i : P →+* E.Q) (O l)))
        (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m)) := fun m => by
    rw [← Y.valueAt_subst_β E ha hz, ← Model.valueAt_subst hsc hOi hO0
      ((Y.isQuotientCoordinates.baseMap_eq m).1.map (E.i : P →+* E.Q) E.val_i) hs',
      ← map_subst hOs, hR m, hc m]
    by_cases hm : m = Fin.last j
    · subst hm
      simp only [↓reduceIte, map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X]
      rw [h]
      exact ((hasValueAt_C (w := E.val) (fun _ : Fin 1 => s) _).add
        ((hasValueAt_X (w := E.val) (fun _ : Fin 1 => s) 0).C_mul _)).valueAt_eq.symm
    · simp only [hm, ↓reduceIte, add_zero, MvPowerSeries.map_C]
      rw [hfix m hm, (hasValueAt_C z _).valueAt_eq]
      exact (hasValueAt_C _ _).valueAt_eq.symm
  have hb := Y.injOn_flat E
    (inOpenUnitPolydisc_valueAt_of_constantCoeff hsc (fun l => (ha l).2) (fun l => (ha l).1) hz)
    (inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hOi hO0 hs') key
  exact fun l => congrFun hb l

end Level

end Model

end Singularity
