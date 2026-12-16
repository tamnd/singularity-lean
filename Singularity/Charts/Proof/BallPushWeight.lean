/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallAxisKept
import Singularity.Charts.Proof.BallPush

/-!
# Weights for the push of a base along a ball

Let `q` be a coordinate ball, `h` clear its denominators on `R`, `π : R → Ω` a base with `|π| ≤ 1`, and `m` a radius. Write `ρ = m / |π h|`. A series `F` in the variables `X` of the ball and `T` of an axis has weight at most `B` at level `n` (`PushBound`) when for every coefficient `c` of `X^x T^t`, `h^(|x| + n) c` lies in `R` with `|π(h^(|x| + n) c)| ρ^|x| ≤ B |π h|^n` (`PushBoundAt`). These bounds are closed under sums and products, `X_i` has weight `m`, and so does `q(w_i) - w_i(T)` for an axis `θ(ξ_i) = ξ_i + λ_i w_i` under hypothesis (J) and `m < |π h|^2`. They feed the proof that the push does not grow along a kept axis (item PC.9 of #1432).

## Main results

* `Charts.PushBound.mul`: weight bounds multiply.
* `Charts.pushBound_X`: the variable `X_i` has weight at most `m`.
* `Charts.pushBound_axisDiff`: the difference `q(w_i) - w_i(T)` has weight at most `m`.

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

variable (π h m) in
/-- `h^(x+n) c` lies in `R`, with `|π(h^(x+n) c)| ρ^x ≤ B |π h|^n` where `ρ = m / |π h|`. -/
def PushBoundAt (n : ℕ) (B : ℝ≥0) (x : ℕ) (c : L) : Prop :=
  ∃ r : R, (r : HahnSeries ℝ κ) = (h : HahnSeries ℝ κ) ^ (x + n) * (c : HahnSeries ℝ κ) ∧
    absVal (π r) * (m / absVal (π h)) ^ x ≤ B * absVal (π h) ^ n

variable (π h m) in
/-- Every coefficient of `F` satisfies `PushBoundAt` at its degree in `X`. -/
def PushBound (n : ℕ) (B : ℝ≥0) (F : MvPowerSeries (Fin d ⊕ Unit) L) : Prop :=
  ∀ E, PushBoundAt π h m n B (sumFinsuppEquivProdFinsupp E).1.degree (coeff E F)

/-- The bound holds for a zero coefficient. -/
theorem pushBoundAt_zero {n : ℕ} {B : ℝ≥0} {x : ℕ} {c : L} (hc : c = 0) :
    PushBoundAt π h m n B x c :=
  ⟨0, by rw [hc]; simp, by simp⟩

/-- The bound at a fixed degree is closed under addition, since the absolute value is nonarchimedean. -/
theorem PushBoundAt.add {n : ℕ} {B : ℝ≥0} {x : ℕ} {c c' : L}
    (hc : PushBoundAt π h m n B x c) (hc' : PushBoundAt π h m n B x c') :
    PushBoundAt π h m n B x (c + c') := by
  obtain ⟨r, hr, hb⟩ := hc
  obtain ⟨r', hr', hb'⟩ := hc'
  refine ⟨r + r', by rw [Subalgebra.coe_add, hr, hr', IntermediateField.coe_add, mul_add], ?_⟩
  rw [map_add]
  calc _ ≤ max (absVal (π r)) (absVal (π r')) * (m / absVal (π h)) ^ x :=
        mul_le_mul_of_nonneg_right (Valuation.map_add _ _ _) zero_le
    _ = _ := max_mul_of_nonneg _ _ zero_le
    _ ≤ _ := max_le hb hb'

/-- The bound is monotone in the level `n` and the constant `B`. -/
theorem PushBoundAt.mono {n n' : ℕ} {B B' : ℝ≥0} {x : ℕ} {c : L} (hn : n ≤ n')
    (hB : B ≤ B') (hc : PushBoundAt π h m n B x c) : PushBoundAt π h m n' B' x c := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨r, hr, hb⟩ := hc
  refine ⟨h ^ j * r, by rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hr]; ring, ?_⟩
  simp only [map_mul, map_pow]
  calc _ = absVal (π h) ^ j * (absVal (π r) * (m / absVal (π h)) ^ x) := mul_assoc _ _ _
    _ ≤ absVal (π h) ^ j * (B' * absVal (π h) ^ n) := mul_le_mul_of_nonneg_left
        (hb.trans (mul_le_mul_of_nonneg_right hB zero_le)) zero_le
    _ = _ := by ring

/-- The bound at a fixed degree is closed under finite sums. -/
theorem pushBoundAt_sum {ι : Type*} {S : Finset ι} {n : ℕ} {B : ℝ≥0} {x : ℕ}
    {c : ι → L} (hc : ∀ i ∈ S, PushBoundAt π h m n B x (c i)) :
    PushBoundAt π h m n B x (∑ i ∈ S, c i) :=
  Finset.sum_induction _ (PushBoundAt π h m n B x) (fun _ _ ha hb => ha.add hb)
    (pushBoundAt_zero rfl) hc

/-- Weight bounds are closed under addition. -/
theorem PushBound.add {n : ℕ} {B : ℝ≥0} {F G : MvPowerSeries (Fin d ⊕ Unit) L}
    (hF : PushBound π h m n B F) (hG : PushBound π h m n B G) : PushBound π h m n B (F + G) :=
  fun E => by rw [map_add]; exact (hF E).add (hG E)

/-- Weight bounds are monotone in the level `n` and the constant `B`. -/
theorem PushBound.mono {n n' : ℕ} {B B' : ℝ≥0} {F : MvPowerSeries (Fin d ⊕ Unit) L}
    (hn : n ≤ n') (hB : B ≤ B') (hF : PushBound π h m n B F) : PushBound π h m n' B' F :=
  fun E => (hF E).mono hn hB

/-- Weight bounds multiply: levels and constants add and multiply, since the degree in `X` is additive. -/
theorem PushBound.mul {n n' : ℕ} {B B' : ℝ≥0} {F G : MvPowerSeries (Fin d ⊕ Unit) L}
    (hF : PushBound π h m n B F) (hG : PushBound π h m n' B' G) :
    PushBound π h m (n + n') (B * B') (F * G) := by
  intro E
  rw [coeff_mul]
  refine pushBoundAt_sum fun p hp => ?_
  have hdeg : (sumFinsuppEquivProdFinsupp E).1.degree =
      (sumFinsuppEquivProdFinsupp p.1).1.degree + (sumFinsuppEquivProdFinsupp p.2).1.degree := by
    rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hp), Algebra.sumFinsuppEquivProdFinsupp_add,
      Prod.fst_add, map_add]
  obtain ⟨r, hr, hb⟩ := hF p.1
  obtain ⟨r', hr', hb'⟩ := hG p.2
  refine ⟨r * r', ?_, ?_⟩
  · rw [hdeg, Subalgebra.coe_mul, hr, hr', IntermediateField.coe_mul]
    ring
  · rw [hdeg, map_mul, map_mul]
    calc _ = (absVal (π r) * (m / absVal (π h)) ^ (sumFinsuppEquivProdFinsupp p.1).1.degree) *
          (absVal (π r') * (m / absVal (π h)) ^ (sumFinsuppEquivProdFinsupp p.2).1.degree) := by
          ring
      _ ≤ (B * absVal (π h) ^ n) * (B' * absVal (π h) ^ n') := mul_le_mul' hb hb'
      _ = _ := by ring

/-- A constant series has the weight bound of its constant at degree `0`. -/
theorem pushBound_C {n : ℕ} {B : ℝ≥0} {c : L} (hc : PushBoundAt π h m n B 0 c) :
    PushBound π h m n B (C c : MvPowerSeries (Fin d ⊕ Unit) L) := by
  intro E
  classical
  rw [coeff_C]
  split_ifs with hE
  · subst hE
    simpa using hc
  · exact pushBoundAt_zero rfl

/-- The series `1` has weight at most `1`. -/
theorem pushBound_one : PushBound (d := d) (L := L) π h m 0 1 1 := by
  rw [← map_one (C : L →+* MvPowerSeries (Fin d ⊕ Unit) L)]
  exact pushBound_C ⟨1, by simp, by simp⟩

/-- Weight bounds at level `0` pass to powers. -/
theorem PushBound.pow {B : ℝ≥0} {F : MvPowerSeries (Fin d ⊕ Unit) L}
    (hF : PushBound π h m 0 B F) (j : ℕ) : PushBound π h m 0 (B ^ j) (F ^ j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero]; exact pushBound_one
  | succ j ih =>
    have hj := ih.mul hF
    rwa [add_zero, ← pow_succ, ← pow_succ] at hj

/-- The variable `X_i` has weight at most `m`: `h X_i` gives `|π h| ρ = m`. -/
theorem pushBound_X (hπh : absVal (π h) ≠ 0) (i : Fin d) :
    PushBound (L := L) π h m 0 m (X (Sum.inl i)) := by
  rw [← Algebra.joinAlgHom_C_X (τ := Unit) (R := L) i]
  intro E
  obtain ⟨⟨x, y⟩, rfl⟩ := sumFinsuppEquivProdFinsupp.symm.surjective E
  classical
  rw [Equiv.apply_symm_apply, Algebra.coeff_joinAlgHom, coeff_C]
  split_ifs
  · rw [coeff_X]
    split_ifs with hx
    · subst hx
      refine ⟨h, by rw [degree_single]; simp, ?_⟩
      rw [degree_single, pow_one, pow_zero, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hπh]
    · exact pushBoundAt_zero rfl
  · exact pushBoundAt_zero (map_zero _)

/-- The coefficient of `X^x T^y` in a series in `T` alone, read through `sumFinsuppEquivProdFinsupp`. -/
theorem coeff_rename_inr_sumFinsupp [DecidableEq (Fin d)] (p : MvPowerSeries Unit L) (x y) :
    coeff (sumFinsuppEquivProdFinsupp.symm (x, y)) (rename Sum.inr p : MvPowerSeries (Fin d ⊕ Unit) L) =
      if x = 0 then coeff y p else 0 :=
  coeff_rename_inr p x y

/-- A series in `T` alone with coefficients in `R` bounded by `B` under `π` has weight at most `B`. -/
theorem pushBound_rename_inr {B : ℝ≥0} {p : MvPowerSeries Unit L}
    (hp : ∀ l, ((coeff l p : L) : HahnSeries ℝ κ) ∈ R) (hpB : ∀ l, absVal (π ⟨_, hp l⟩) ≤ B) :
    PushBound (d := d) π h m 0 B (rename Sum.inr p) := by
  intro E
  obtain ⟨⟨x, y⟩, rfl⟩ := sumFinsuppEquivProdFinsupp.symm.surjective E
  rw [Equiv.apply_symm_apply]
  classical
  have hc := coeff_rename_inr_sumFinsupp (d := d) p x y
  by_cases hx : x = 0
  · subst hx
    rw [hc.trans (ite_eq_left rfl)]
    refine ⟨⟨_, hp y⟩, by simp, ?_⟩
    simpa only [map_zero, pow_zero, mul_one] using hpB y
  · exact pushBoundAt_zero (hc.trans (ite_eq_right hx))

/-- If `|π| ≤ 1` and `m < |π h|^2`, then `0 < |π h|`, `m < |π h|` and `m ≤ 1`. -/
theorem absVal_facts_of_lt_sq (hπ : ∀ f, absVal (π f) ≤ 1) (hm2 : m < absVal (π h) ^ 2) :
    0 < absVal (π h) ∧ m < absVal (π h) ∧ m ≤ 1 := by
  have ha0 : 0 < absVal (π h) := pos_iff_ne_zero.2 fun h0 => by simp [h0] at hm2
  have hm : m < absVal (π h) := hm2.trans_le (pow_le_of_le_one zero_le (hπ h) two_ne_zero)
  exact ⟨ha0, hm, hm.le.trans (hπ h)⟩

/-- The difference `q(w_i) - w_i(T)` has weight at most `m`: it has no constant term in `X`, its linear part lies in `R` by hypothesis (J), and its terms of degree `n ≥ 2` have weight `ρ^n ≤ ρ^2 ≤ m`. -/
theorem pushBound_axisDiff (hq : IsCoordinateBall ξ ε q)
    (hθ : IsKeptAxis ξ ε R hRL h θ w) (hh : IsBallDenominator R hRL q h)
    (hJ : ∀ i (l : Unit →₀ ℕ) (j : Fin d),
      ((coeff (single j 1) (q (coeff l (w i))) : L) : HahnSeries ℝ κ) ∈ R)
    (hπ : ∀ f, absVal (π f) ≤ 1) (hm2 : m < absVal (π h) ^ 2) (i : Fin d) :
    PushBound π h m 0 m
      (Algebra.joinAlgHom (Fin d) Unit L (mapAlgHom q (w i)) - rename Sum.inr (w i)) := by
  obtain ⟨ha0, hm, -⟩ := absVal_facts_of_lt_sq hπ hm2
  intro E
  obtain ⟨⟨x, y⟩, rfl⟩ := sumFinsuppEquivProdFinsupp.symm.surjective E
  classical
  have hc := coeff_rename_inr_sumFinsupp (d := d) (w i) x y
  rw [Equiv.apply_symm_apply, map_sub, Algebra.coeff_joinAlgHom, mapAlgHom_apply, coeff_map,
    AlgHom.coe_toRingHom]
  by_cases hx : x = 0
  · subst hx
    refine pushBoundAt_zero ?_
    rw [hc.trans (ite_eq_left rfl), coeff_zero_eq_constantCoeff_apply, hq.constantCoeff_eq,
      sub_self]
  rw [hc.trans (ite_eq_right hx), sub_zero]
  by_cases h1 : x.degree = 1
  · have hx1 : x ∈ {e : Fin d →₀ ℕ | e.degree = 1} := h1
    rw [← range_single_one] at hx1
    obtain ⟨j, rfl⟩ := hx1
    refine ⟨h * ⟨_, hJ i y j⟩, by rw [Subalgebra.coe_mul, degree_single, add_zero, pow_one], ?_⟩
    rw [degree_single, pow_one, pow_zero, mul_one, map_mul, map_mul]
    calc _ = absVal (π ⟨_, hJ i y j⟩) * (absVal (π h) * (m / absVal (π h))) := by ring
      _ ≤ 1 * m := by rw [mul_div_assoc', mul_div_cancel_left₀ _ ha0.ne']; gcongr; exact hπ _
      _ = m := one_mul m
  · have h2 : 2 ≤ x.degree := by
      have : x.degree ≠ 0 := by rwa [Ne, degree_eq_zero_iff]
      omega
    refine ⟨⟨_, hh ⟨_, hθ.coeff_coord_mem i y⟩ x⟩, by rw [add_zero], ?_⟩
    rw [pow_zero, mul_one]
    have hρ : (m / absVal (π h)) ^ x.degree ≤ m := calc
      _ ≤ (m / absVal (π h)) ^ 2 :=
          pow_le_pow_of_le_one zero_le ((div_le_one ha0).2 hm.le) h2
      _ ≤ m * 1 := by
          rw [div_pow, sq m, mul_div_assoc]; gcongr; exact (div_le_one (pow_pos ha0 2)).2 hm2.le
      _ = m := mul_one m
    exact (mul_le_mul' (hπ _) hρ).trans_eq (one_mul m)

end Singularity.Charts
