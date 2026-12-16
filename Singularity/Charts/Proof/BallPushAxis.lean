/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallPushWeight

/-!
# The push of a base along a ball does not grow along a kept axis

Let `q` be a coordinate ball, `h` clear its denominators on `R`, `π : R → Ω` a base with `|π| ≤ 1`, and `Q` the push of `π` along `q` at a Gauss tuple of radius `m` (item PC.9 of #1432). Let `θ` be an axis that keeps `R`, with `θ(ξ_i) = ξ_i + λ_i w_i`. If the base does not grow along `θ`, `|π(coeff_l θ(f))| ≤ |π f|`, and the linear part of `q` on the coefficients of every `w_i` lies in `R` (hypothesis (J)), then the push does not grow either: `|Q(coeff_l θ(f))| ≤ |Q f|`.

The proof bounds every coefficient by the weights of `Singularity.Charts.Proof.BallPushWeight`. Write `ρ = m / |π h|`. In the new variables `Y_i` of `Singularity.Charts.Proof.BallAxisCommute`, the coefficient of `X^x T^l` has weight at most `m^|y|` in the monomial `T^t Y^y`: the difference `q(w_i) - w_i(T)` has no constant term in `X`, its linear part lies in `R` by (J), and its terms of degree `n ≥ 2` have weight `ρ^n ≤ ρ^2 ≤ m` since `m < |π h|^2`. The constants `coeff_t θ(c_y)` are bounded by the base through `θ(h) = h v`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPowerSeries Finsupp

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {d : ℕ}
  {L : IntermediateField k (HahnSeries ℝ κ)} {ξ : Fin d → L} {ε : Fin d → Bool}
  {q : L →ₐ[k] MvPowerSeries (Fin d) L} {θ : L →ₐ[k] MvPowerSeries Unit L}
  {w : Fin d → MvPowerSeries Unit L} {R : Subalgebra k (HahnSeries ℝ κ)}
  {hRL : R ≤ L.toSubalgebra} {π : R →ₐ[k] HahnSeries ℝ κ} {h : R} {m : ℝ≥0}

/-- The new variables `Y_i` have weight at most `m`. -/
private theorem pushBound_axisBallVars (hq : IsCoordinateBall ξ ε q)
    (hθ : IsKeptAxis ξ ε R hRL h θ w) (hh : IsBallDenominator R hRL q h)
    (hJ : ∀ i (l : Unit →₀ ℕ) (j : Fin d),
      ((coeff (single j 1) (q (coeff l (w i))) : L) : HahnSeries ℝ κ) ∈ R)
    (hπ : ∀ f, absVal (π f) ≤ 1) (hm2 : m < absVal (π h) ^ 2) (i : Fin d) :
    PushBound π h m 0 m (axisBallVars ε q w i) := by
  obtain ⟨ha0, -, hm1⟩ := absVal_facts_of_lt_sq hπ hm2
  have hX := pushBound_X (L := L) (π := π) (m := m) ha0.ne' i
  have hE : PushBound π h m 0 m (if ε i then X (Sum.inl i) else 0 : MvPowerSeries _ L) := by
    split_ifs; exacts [hX, fun E => pushBoundAt_zero (map_zero _)]
  have hW := pushBound_rename_inr (d := d) (π := π) (h := h) (m := m) (hθ.coeff_coord_mem i)
    fun _ => hπ _
  have hU := pushBound_rename_inr (d := d) (π := π) (h := h) (m := m)
    (inv_axisUnit_coeff_mem (ε := ε) hθ.constantCoeff_coord hθ.coeff_coord_mem i) fun _ => hπ _
  have key : ∀ (A : Type _) [CommRing A] (x e j v : A),
      x + (1 + e) * j - v = x + (1 + e) * (j - v) + e * v := fun _ _ _ _ _ _ => by ring
  rw [axisBallVars, key]
  have h1e := pushBound_one.add (hE.mono le_rfl hm1)
  have hD := pushBound_axisDiff hq hθ hh hJ hπ hm2 i
  exact ((hX.add ((h1e.mul hD).mono le_rfl (one_mul m).le)).add
    ((hE.mul hW).mono le_rfl (mul_one m).le)).mul hU |>.mono le_rfl (mul_one m).le

/-- The monomial `T^t Y^y` has weight at most `m^|y|`. -/
private theorem pushBound_prod_axisVars (hq : IsCoordinateBall ξ ε q)
    (hθ : IsKeptAxis ξ ε R hRL h θ w) (hh : IsBallDenominator R hRL q h)
    (hJ : ∀ i (l : Unit →₀ ℕ) (j : Fin d),
      ((coeff (single j 1) (q (coeff l (w i))) : L) : HahnSeries ℝ κ) ∈ R)
    (hπ : ∀ f, absVal (π f) ≤ 1) (hm2 : m < absVal (π h) ^ 2) (D : Unit ⊕ Fin d →₀ ℕ) :
    PushBound π h m 0 (m ^ (sumFinsuppEquivProdFinsupp D).2.degree)
      (D.prod fun s n => axisVars ε q w s ^ n) := by
  induction D using Finsupp.induction with
  | zero =>
    have h0 : (sumFinsuppEquivProdFinsupp (0 : Unit ⊕ Fin d →₀ ℕ)).2 = 0 := by ext; simp
    rw [prod_zero_index, h0, map_zero, pow_zero]; exact pushBound_one
  | single_add s b D _ _ ih =>
    rw [prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      prod_single_index (h := fun s n => axisVars ε q w s ^ n) (pow_zero _),
      Algebra.sumFinsuppEquivProdFinsupp_add, Prod.snd_add,
      map_add, pow_add]
    refine (PushBound.mul (n := 0) (n' := 0) ?_ ih).mono le_rfl le_rfl
    rcases s with t | i
    · have h0 : (sumFinsuppEquivProdFinsupp (single (Sum.inl t) b : Unit ⊕ Fin d →₀ ℕ)).2 = 0 := by
        ext j; simp
      rw [h0, map_zero, pow_zero, ← one_pow b]
      refine PushBound.pow ?_ b
      rw [show axisVars ε q w (Sum.inl t) = rename Sum.inr (X t) by rw [rename_X]; rfl]
      exact pushBound_rename_inr (fun l => by classical rw [coeff_X]; split_ifs <;> simp)
        fun _ => hπ _
    · have h0 : (sumFinsuppEquivProdFinsupp (single (Sum.inr i) b : Unit ⊕ Fin d →₀ ℕ)).2 =
          single i b := by ext j; simp [single_apply]
      rw [h0, degree_single]
      exact (pushBound_axisBallVars hq hθ hh hJ hπ hm2 i).pow b

/-- The constants `coeff_t θ(c)` with `h^N c = a ∈ R` are bounded by the base. -/
private theorem pushBoundAt_coeff_axis (hθ : IsKeptAxis ξ ε R hRL h θ w)
    (hπ : ∀ f, absVal (π f) ≤ 1)
    (hbase : ∀ f : R, ∀ l, absVal (π ⟨_, hθ.coeff_mem f l⟩) ≤ absVal (π f))
    (hπh : absVal (π h) ≠ 0) {a : R} {c : L} {N : ℕ}
    (ha : (a : HahnSeries ℝ κ) = (h : HahnSeries ℝ κ) ^ N * (c : HahnSeries ℝ κ))
    (t : Unit →₀ ℕ) :
    PushBoundAt π h m N (absVal (π a) / absVal (π h) ^ N) 0 (coeff t (θ c)) := by
  obtain ⟨v, hv0, hvR, hv⟩ := hθ.den
  have hser : ∀ F : MvPowerSeries Unit L, (F : PowerSeries L) ∈ seriesSubring L R →
      ∀ l, ((coeff l F : L) : HahnSeries ℝ κ) ∈ R := fun F hF l => by
    rw [show l = single () (l ()) by ext; rw [single_eq_same]]
    exact hF (l ())
  have hv1 : constantCoeff v ≠ 0 := by rw [hv0]; exact one_ne_zero
  have hvv : v * v⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ hv1
  have hvi := mem_seriesSubring_of_mul_eq (R := R) (F := v) (H := 1) hvv
    (by intro n; exact hvR _) (one_mem _) (by change constantCoeff v ≠ 0; exact hv1)
    (by change ((constantCoeff v : L) : HahnSeries ℝ κ)⁻¹ ∈ R; simp [hv0])
  have hvN : ∀ l, ((coeff l (v⁻¹ ^ N) : L) : HahnSeries ℝ κ) ∈ R :=
    hser _ (Subring.pow_mem _ hvi N)
  have hL : (⟨(a : HahnSeries ℝ κ), hRL a.2⟩ : L) = ⟨h, hRL h.2⟩ ^ N * c :=
    Subtype.ext (by rw [IntermediateField.coe_mul, IntermediateField.coe_pow]; exact ha)
  have key : ∀ (A : Type _) [CommRing A] (x y z s : A), y * s = 1 →
      (x * y) ^ N * z * s ^ N = x ^ N * z := fun A _ x y z s hys => by
    calc _ = x ^ N * z * (y * s) ^ N := by ring
      _ = _ := by rw [hys, one_pow, mul_one]
  have hmul : θ ⟨(a : HahnSeries ℝ κ), hRL a.2⟩ * v⁻¹ ^ N = C (⟨h, hRL h.2⟩ ^ N) * θ c := by
    rw [hL, map_mul, map_pow, hv, map_pow]
    exact key _ _ _ _ _ hvv
  have hcoef := congrArg (fun F => ((coeff t F : L) : HahnSeries ℝ κ)) hmul
  simp only [coeff_C_mul] at hcoef
  simp only [coeff_mul] at hcoef
  push_cast at hcoef
  refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, ⟨_, hθ.coeff_mem a p.1⟩ * ⟨_, hvN p.2⟩,
    ?_, ?_⟩
  · rw [zero_add]; push_cast; exact hcoef
  · rw [pow_zero, mul_one, div_mul_cancel₀ _ (pow_ne_zero N hπh), map_sum]
    refine Valuation.map_sum_le _ fun p _ => ?_
    rw [map_mul, map_mul]
    exact (mul_le_mul' (hbase a p.1) (hπ _)).trans_eq (mul_one _)

/-- **The push does not grow along a kept axis.** Let `Q` be the push of `π` along `q` at a Gauss tuple of radius `m`, with `m < |π h|^2`; this strict bound replaces the table's `m ≤ abs(π h)^2` and gives `m < |π h|`, which the push needs. If the base does not grow along the kept axis `θ` and hypothesis (J) holds, then `|Q(coeff_l θ(f))| ≤ |Q f|`. -/
theorem IsBallPushOf.absVal_axis_le [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ξ)) L]
    (hq : IsCoordinateBall ξ ε q) {hh : IsBallDenominator R hRL q h}
    (hπ : ∀ f, absVal (π f) ≤ 1) {X : Fin d → HahnSeries ℝ κ}
    (hG : IsGaussTuple (IntermediateField.adjoin k (Set.range π)) X fun _ => m)
    (hm2 : m < absVal (π h) ^ 2) {Q : R →ₐ[k] HahnSeries ℝ κ} (hQ : IsBallPushOf hh π X Q)
    (hθ : IsKeptAxis ξ ε R hRL h θ w)
    (hJ : ∀ i (l : Unit →₀ ℕ) (j : Fin d),
      ((coeff (single j 1) (q (coeff l (w i))) : L) : HahnSeries ℝ κ) ∈ R)
    (hbase : ∀ f : R, ∀ l, absVal (π ⟨_, hθ.coeff_mem f l⟩) ≤ absVal (π f)) :
    ∀ f : R, ∀ l, absVal (Q ⟨_, hθ.coeff_mem f l⟩) ≤ absVal (Q f) := by
  intro f l
  obtain ⟨ha0, hm, -⟩ := absVal_facts_of_lt_sq hπ hm2
  have hX : ∀ i, absVal (X i) ≤ m := fun i => (hG.absVal_eq i).le
  have hQf : ∀ y, absVal (π ⟨_, hh f y⟩) * (m / absVal (π h)) ^ y.degree ≤ absVal (Q f) :=
    fun y => by
      rw [hQ.unique (isBallPushOf_ballPush hπ hm hX), absVal_ballPush_eq_iSup hπ hm hG f,
        ← absVal_ballPushTerm hG.absVal_eq f y]
      exact le_ciSup (isSmall_ballPushTerm hπ hm hX f).bddAbove y
  have hS := hasSubst_axisVars ε q hθ.constantCoeff_coord
  have key : ∀ x : Fin d →₀ ℕ, ∃ N, PushBoundAt π h m N (absVal (Q f)) x.degree
      (coeff x (q (coeff l (θ ⟨f, hRL f.2⟩)))) := fun x => by
    rw [hq.coeff_axis_eq hθ.constantCoeff_eq hθ.coord_eq hθ.constantCoeff_coord, coeff_subst hS,
      finsum_eq_sum _ (coeff_subst_finite hS _ _)]
    refine ⟨_, pushBoundAt_sum fun D hD => PushBoundAt.mono
      (Finset.le_sup (f := fun D => (sumFinsuppEquivProdFinsupp D).2.degree) hD) le_rfl ?_⟩
    obtain ⟨⟨t, y⟩, rfl⟩ := sumFinsuppEquivProdFinsupp.symm.surjective D
    have hmon := pushBound_prod_axisVars hq hθ hh hJ hπ hm2 (sumFinsuppEquivProdFinsupp.symm (t, y))
    have hC : PushBound (d := d) π h m y.degree (absVal (π ⟨_, hh f y⟩) / absVal (π h) ^ y.degree)
        (C (coeff (sumFinsuppEquivProdFinsupp.symm (t, y))
          (Algebra.joinAlgHom Unit (Fin d) L (mapAlgHom θ (q ⟨f, hRL f.2⟩))))) := by
      rw [Algebra.coeff_joinAlgHom, mapAlgHom_apply, coeff_map, AlgHom.coe_toRingHom]
      exact pushBound_C (pushBoundAt_coeff_axis hθ hπ hbase ha0.ne' rfl t)
    rw [Equiv.apply_symm_apply] at hmon ⊢
    have hT := (hC.mul hmon).mono (B' := absVal (Q f)) (add_zero _).le (by
      rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
      exact hQf y) (sumFinsuppEquivProdFinsupp.symm (x, l))
    rw [Equiv.apply_symm_apply, coeff_C_mul] at hT
    rw [smul_eq_mul]
    exact hT
  obtain ⟨s, hs, hsum⟩ := hQ ⟨_, hθ.coeff_mem f l⟩
  rw [← hsum]
  refine absVal_hsum_le s fun e => ?_
  rw [hs e, absVal_ballPushTerm hG.absVal_eq _ e]
  obtain ⟨N, r, hr, hb⟩ := key e
  have hr' : r = h ^ N * ⟨_, hh ⟨_, hθ.coeff_mem f l⟩ e⟩ := by
    apply Subtype.ext
    rw [hr, Subalgebra.coe_mul, Subalgebra.coe_pow, pow_add, mul_comm (_ ^ e.degree), mul_assoc]
  refine le_of_mul_le_mul_left ?_ (pow_pos ha0 N)
  calc _ = absVal (π r) * (m / absVal (π h)) ^ e.degree := by
        rw [hr', map_mul, map_mul, map_pow, map_pow]
        ring
    _ ≤ _ := hb
    _ = _ := mul_comm _ _

end Singularity.Charts
