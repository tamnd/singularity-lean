/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.Projection
import Singularity.Flows.Proof.Level.Isometric.TaylorBasis

/-!
# The coordinate change of Taylor data is open surjective

This file is part f of step F26-9 of item F26 of the plan for Statement F (issue #1434). It proves
the hypothesis `Singularity.Model.TaylorDataCoordinateChangeSurjective` of part e
(#1434 comment 7616284408): over every big extension, the coordinate change `c` of Taylor data maps
the open unit polydisc onto the open unit polydisc. With part e this proves the step
`Singularity.Model.TaylorDataProjectionSurjective`.

The evaluation ring map `Singularity.Polydisc.valueRingHom` and the bound
`Singularity.Polydisc.HasValueAt.valuation_sub_constantCoeff_le` used here are in
`Singularity/Flows/Proof/Level/Evaluation.lean`.

## Main results

* `Singularity.IsOrthonormalPBasis.ringHom_eq_of_valuation_sub_le`: two ring maps which agree on an
  orthonormal `p`-basis and satisfy `|α(b) - β(b)| ≤ δ |b|^q` for one `δ < 1` are equal.
* `Singularity.Model.LevelTower.TaylorData.isOpenSurjective_c`: over every big extension the
  coordinate change `c` maps the open unit polydisc onto the open unit polydisc.
* `Singularity.Model.taylorDataCoordinateChangeSurjective`: the hypothesis
  `TaylorDataCoordinateChangeSurjective` of part e holds.
* `Singularity.Model.taylorDataProjectionSurjective_holds`: the step
  `TaylorDataProjectionSurjective` holds.

## Proof

Let `φ : E → E'` be the embedding into a big extension, `q = p^a` with `KK^q ⊆ KKj`, and `z` a point
of the open unit polydisc of `E'`. Evaluating `φ(tayj(y))` at `z` gives a ring map `σ : KKj → E'`
with `|σ(y) - φ(y)| ≤ r |y|`, where `r = max_m |z_m| < 1`. Choose `s_m ∈ E'` with
`s_m^q = σ(ε_m^q)`, by algebraic closure, and put `x_m = s_m - φ(ε_m)`. Then
`|x_m|^q = |σ(ε_m^q) - φ(ε_m^q)| ≤ r`, so `x` lies in the open unit polydisc. Evaluating
`φ(taylor(b))` at `x` gives a ring map `τ : KK → E'` with `τ(ε_m) = φ(ε_m) + x_m = s_m`.

The ring maps `b ↦ σ(b^q)` and `b ↦ τ(b)^q` on `KK` agree on the orthonormal `p`-basis `ε` and
satisfy `|σ(b^q) - τ(b)^q| ≤ δ |b|^q` for `δ = max(r, ρ^q) < 1`, where `ρ = max_m |x_m|`. Writing
`b = ∑_e g_e^p ε^e` with `|b| = max_e |g_e|^p`, a bound `δ'` for the `g_e` gives the bound `δ'^p`
for `b`, so the difference is `0`. Hence `σ(y)^q = τ(y)^q` and `σ(y) = τ(y)` on `KKj`. Finally
`taylor(εj_m) = εj_m + c_m` by `taylor = c ∘ tayj` on `KKj`, so the value of `φ(c_m)` at `x` is
`τ(εj_m) - φ(εj_m) = σ(εj_m) - φ(εj_m) = z_m`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

section Unique

variable {K Q : Type*} [Field K] [Field Q] {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CharP Q p]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Valuation K ℝ≥0} {w : Valuation Q ℝ≥0}
  {ε : ι → K}

/-- Two ring maps `α, β : K → Q` which agree on an orthonormal `p`-basis `ε` of `K`, with
`|α(ε_i)| ≤ 1`, and satisfy `|α(b) - β(b)| ≤ δ |b|^q` for one `δ < 1`, are equal. Writing
`b = ∑_e g_e^p ε^e` with `|b| = max_e |g_e|^p`, the bound `δ'` for the `g_e` gives the bound
`δ'^p` for `b`. -/
theorem IsOrthonormalPBasis.ringHom_eq_of_valuation_sub_le (hε : IsOrthonormalPBasis p v ε)
    {α β : K →+* Q} (h1 : ∀ i, α (ε i) = β (ε i)) (hb : ∀ i, w (α (ε i)) ≤ 1) {q : ℕ}
    {δ : ℝ≥0} (hδ : δ < 1) (h : ∀ b, w (α b - β b) ≤ δ * v b ^ q) : α = β := by
  have hmon : ∀ e, α (taylorMonomial ε e) = β (taylorMonomial ε e) := fun e => by
    simp only [taylorMonomial, map_prod, map_pow, h1]
  have hmon1 : ∀ e, w (β (taylorMonomial ε e)) ≤ 1 := fun e => by
    rw [← hmon]
    simp only [taylorMonomial, map_prod, map_pow]
    exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => pow_le_one₀ zero_le (hb i)
  have key : ∀ N b, w (α b - β b) ≤ δ ^ (N + 1) * v b ^ q := by
    intro N
    induction N with
    | zero => intro b; simpa using h b
    | succ N ih =>
      intro b
      obtain ⟨g, hg⟩ := mem_frobeniusAdjoin.mp (hε.1.1.isRingPBasis.mem b)
      have hvb : ∀ c, v (g c) ^ p ≤ v b := fun c => by
        rw [hg]
        simp only [taylorMonomial]
        rw [hε.valuation_sum g]
        exact Finset.le_sup (f := fun c => v (g c) ^ p) (Finset.mem_univ c)
      conv_lhs => rw [hg, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine w.map_sum_le fun c _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, hmon, ← sub_mul, ← sub_pow_char, map_mul, map_pow]
      calc w (α (g c) - β (g c)) ^ p * w (β (taylorMonomial ε fun l => (c l : ℕ)))
          ≤ (δ ^ (N + 1) * v (g c) ^ q) ^ p * 1 :=
            mul_le_mul (pow_le_pow_left₀ zero_le (ih (g c)) p) (hmon1 _) zero_le zero_le
        _ = δ ^ ((N + 1) * p) * (v (g c) ^ p) ^ q := by ring
        _ ≤ δ ^ (N + 1 + 1) * v b ^ q :=
            mul_le_mul (pow_le_pow_of_le_one zero_le hδ.le (by nlinarith [hp.out.two_le]))
              (pow_le_pow_left₀ zero_le (hvb c) q) zero_le zero_le
  refine RingHom.ext fun b => sub_eq_zero.mp ?_
  by_contra hne
  have hD : 0 < w (α b - β b) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hne)
  by_cases hC : v b ^ q = 0
  · have := key 0 b
    rw [hC, mul_zero] at this
    exact absurd this (not_le.2 hD)
  have hC' : 0 < v b ^ q := pos_iff_ne_zero.2 hC
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hD hC') hδ
  have h2 : δ ^ (N + 1) * v b ^ q < w (α b - β b) :=
    calc δ ^ (N + 1) * v b ^ q ≤ δ ^ N * v b ^ q :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one zero_le hδ.le (Nat.le_succ N)) zero_le
      _ < w (α b - β b) := (lt_div_iff₀ hC').1 hN
  exact absurd (key N b) (not_le.2 h2)

end Unique

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

variable (Y : L.TaylorData) [hp : Fact p.Prime]

/-- **The coordinate change is open surjective** (#1434 comment 7616284408). Over every big
extension `E'`, the coordinate change `c` of Taylor data maps the open unit polydisc onto the open
unit polydisc. -/
theorem isOpenSurjective_c (E' : BigIsometricExtension k E.val) :
    IsOpenSurjective E'.val fun m : Fin n => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c m) := by
  classical
  intro z hz
  set φ : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q) with hφdef
  have hφ : ∀ x, E'.val (φ x) = E.val x := fun x => E'.val_i x
  have hsc := E'.isLarge.isSphericallyComplete
  have : IsAlgClosed E'.Q := E'.isLarge.isAlgClosed
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have : CharP E'.Q p := charP_of_injective_ringHom φ.injective p
  have : CharP L.KK p := L.charP_KK
  have hε1 : ∀ i, E.val (Y.ε i : E.Q) = 1 := fun i => Y.isOrthonormalPBasis_ε.2 i
  obtain ⟨r, hr, hzr⟩ := hz.exists_le
  -- the evaluation `σ` of `tayj` at `z`
  have hTj : ∀ y, IsUnitBounded E'.val (((MvPowerSeries.map φ).comp Y.tayj) y) := fun y =>
    (isUnitBounded_of_le (Y.valuation_coeff_tayj_le y)).map_of_isometry φ hφ
  obtain ⟨σ, hσv⟩ : ∃ σ : L.KKj →+* E'.Q,
      ∀ y, HasValueAt E'.val z (MvPowerSeries.map φ (Y.tayj y)) (σ y) :=
    ⟨valueRingHom hsc _ hTj hz, hasValueAt_valueRingHom hsc _ hTj hz⟩
  have hσ : ∀ y : L.KKj, E'.val (σ y - φ y) ≤ E.val (y : E.Q) * r := fun y => by
    have h := (hσv y).valuation_sub_constantCoeff_le
      (fun u => by rw [valuation_coeff_map φ hφ]; exact Y.valuation_coeff_tayj_le y u) hr.le hzr
    rwa [constantCoeff_map, Y.constantCoeff_tayj] at h
  -- the point `x`
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (σ (L.powKK (Y.ε i)))
    (pow_pos hp.out.pos S.a)
  obtain ⟨x, hxs⟩ : ∃ x : Fin n ⊕ Fin 0 → E'.Q, ∀ i, s i = φ (Y.ε i) + x i :=
    ⟨fun i => s i - φ (Y.ε i), fun i => by ring⟩
  have hx : ∀ i, E'.val (x i) ^ p ^ S.a ≤ r := fun i => by
    have h1 : x i ^ p ^ S.a = σ (L.powKK (Y.ε i)) - φ (L.powKK (Y.ε i)) := by
      rw [← hs i, hxs i, L.coe_powKK, map_pow, add_pow_char_pow]
      ring
    rw [← map_pow, h1]
    refine (hσ _).trans (le_of_eq ?_)
    rw [L.coe_powKK, map_pow, hε1, one_pow, one_mul]
  have hx1 : ∀ i, E'.val (x i) < 1 := fun i =>
    (pow_lt_one_iff_of_nonneg zero_le (pow_ne_zero _ hp.out.ne_zero)).1 ((hx i).trans_lt hr)
  have hxo : InOpenUnitPolydisc E'.val x := hx1
  obtain ⟨ρ, hρ, hxρ⟩ := hxo.exists_le
  -- the evaluation `τ` of `taylor` at `x`
  have hT : ∀ b, IsUnitBounded E'.val (((MvPowerSeries.map φ).comp Y.taylor) b) := fun b =>
    (isUnitBounded_of_le (Y.valuation_coeff_taylor_le b)).map_of_isometry φ hφ
  obtain ⟨τ, hτv⟩ : ∃ τ : L.KK →+* E'.Q,
      ∀ b, HasValueAt E'.val x (MvPowerSeries.map φ (Y.taylor b)) (τ b) :=
    ⟨valueRingHom hsc _ hT hxo, hasValueAt_valueRingHom hsc _ hT hxo⟩
  have hτ : ∀ b : L.KK, E'.val (τ b - φ b) ≤ E.val (b : E.Q) * ρ := fun b => by
    have h := (hτv b).valuation_sub_constantCoeff_le
      (fun u => by rw [valuation_coeff_map φ hφ]; exact Y.valuation_coeff_taylor_le b u) hρ.le hxρ
    rwa [constantCoeff_map, Y.constantCoeff_taylor] at h
  have hτε : ∀ i, τ (Y.ε i) = s i := fun i => by
    have h2 : HasValueAt E'.val x (MvPowerSeries.map φ (Y.taylor (Y.ε i))) (φ (Y.ε i) + x i) := by
      rw [Y.taylor_ε, map_add, map_C, map_X]
      exact (hasValueAt_C (w := E'.val) x _).add (hasValueAt_X x i)
    rw [hxs]
    exact (hτv (Y.ε i)).unique h2
  -- `b ↦ σ(b^q)` and `b ↦ τ(b)^q` agree
  have hαβ : σ.comp L.powKK = (iterateFrobenius E'.Q p S.a).comp τ := by
    refine Y.isOrthonormalPBasis_ε.ringHom_eq_of_valuation_sub_le (w := E'.val) (q := p ^ S.a)
      (fun i => ?_) (fun i => ?_)
      (δ := max r (ρ ^ p ^ S.a))
      (max_lt hr (pow_lt_one₀ zero_le hρ (pow_ne_zero S.a hp.out.ne_zero))) fun b => ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def, hτε, hs]
    · rw [RingHom.comp_apply, ← hs i, map_pow, hxs i]
      exact pow_le_one₀ zero_le (E'.val.map_add_le ((hφ _).trans_le (hε1 i).le) (hx1 i).le)
    · have e : (σ.comp L.powKK) b - ((iterateFrobenius E'.Q p S.a).comp τ) b =
          (σ (L.powKK b) - φ (L.powKK b)) - (τ b - φ b) ^ p ^ S.a := by
        rw [RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def, sub_pow_char_pow,
          L.coe_powKK, map_pow]
        ring
      rw [e]
      change E'.val _ ≤ max r (ρ ^ p ^ S.a) * E.val (b : E.Q) ^ p ^ S.a
      refine E'.val.map_sub_le ((hσ _).trans ?_) ?_
      · rw [L.coe_powKK, map_pow]
        exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)
      · rw [map_pow]
        calc E'.val (τ b - φ b) ^ p ^ S.a ≤ (E.val (b : E.Q) * ρ) ^ p ^ S.a :=
              pow_le_pow_left₀ zero_le (hτ b) _
          _ = ρ ^ p ^ S.a * E.val (b : E.Q) ^ p ^ S.a := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
  -- so `σ = τ` on `KKj`
  have hστ : ∀ y : L.KKj, σ y = τ ⟨y, L.KKj_le_KK y.2⟩ := fun y => by
    have e1 : L.powKK ⟨y, L.KKj_le_KK y.2⟩ = y ^ p ^ S.a :=
      Subtype.ext (by rw [L.coe_powKK]; exact (SubmonoidClass.coe_pow y _).symm)
    have h := RingHom.congr_fun hαβ ⟨y, L.KKj_le_KK y.2⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, e1, map_pow] at h
    exact (iterateFrobenius E'.Q p S.a).injective (by simpa only [iterateFrobenius_def] using h)
  -- the values of `c`
  refine ⟨x, hxo, fun m => ?_⟩
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc
    ((HasIntegralCoeffs.map_of_isometry φ hφ (Y.valuation_coeff_c_le m)).isUnitBounded) hxo
  have hc : HasSubst Y.c := hasSubst_of_constantCoeff_zero Y.constantCoeff_c
  have h2 : HasValueAt E'.val x
      (MvPowerSeries.map φ (Y.taylor ⟨(L.εj m : E.Q), L.KKj_le_KK (L.εj m).2⟩))
      (φ (L.εj m) + y) := by
    rw [Y.taylor_eq (L.εj m) (L.KKj_le_KK (L.εj m).2), Y.tayj_εj, subst_add hc, subst_C,
      subst_X hc, map_add, map_C]
    exact (hasValueAt_C (w := E'.val) x _).add hy
  have h3 : σ (L.εj m) = φ (L.εj m) + z m := by
    have h4 := hσv (L.εj m)
    rw [Y.tayj_εj, map_add, map_C, map_X] at h4
    exact h4.unique ((hasValueAt_C (w := E'.val) z _).add (hasValueAt_X z m))
  have h5 := (hτv _).unique h2
  rw [← hστ, h3, add_right_inj] at h5
  rwa [h5]

/-- **The coordinate change is open surjective on the base**: the hypothesis of
`Singularity.Model.LevelTower.TaylorData.projectionSurjective` holds. -/
theorem coordinateChangeSurjective : Y.CoordinateChangeSurjective := by
  intro E' z hz
  let z' : Fin n → E'.Q := fun m => if h : (m : ℕ) < j then z ⟨m, h⟩ else 0
  have hz' : InOpenUnitPolydisc E'.val z' := fun m => by
    by_cases h : (m : ℕ) < j
    · simpa [z', h] using hz ⟨m, h⟩
    · simp [z', h]
  obtain ⟨a, ha, hav⟩ := Y.isOpenSurjective_c E' z' hz'
  refine ⟨a, ha, fun m => ?_⟩
  simpa [z', m.2] using hav (Fin.castLE hj m)

end TaylorData

end LevelTower

/-- **The coordinate change of Taylor data is open surjective** (#1434 comment 7616284408): the
hypothesis `TaylorDataCoordinateChangeSurjective` of `taylorDataProjectionSurjective` holds. -/
theorem taylorDataCoordinateChangeSurjective (k : Type u) [Field k] (p : ℕ) :
    TaylorDataCoordinateChangeSurjective k p := by
  intro K _ _ _ v n t s j hj P _ _ w η κ S W β hL E _ L Y
  have hp : p.Prime :=
    (expChar_is_prime_or_one E.Q p).resolve_right fun h => CharP.char_ne_one K p h
  have : Fact p.Prime := ⟨hp⟩
  exact Y.coordinateChangeSurjective

/-- **Projections** (step of item F26): the base series of Taylor data keep sup norms and reach
every point of the open unit polydisc. -/
theorem taylorDataProjectionSurjective_holds (k : Type u) [Field k] (p : ℕ) :
    TaylorDataProjectionSurjective k p :=
  taylorDataProjectionSurjective k p (taylorDataCoordinateChangeSurjective k p)

end Model

end Singularity
