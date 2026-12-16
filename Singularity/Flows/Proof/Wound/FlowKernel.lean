/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.FlowMap

/-!
# The kernel layers of a line flow

This file is part of item A3 of the plan for the proof of Statement F (issue #1434), the kernel coordinates of a line flow. Let `θ = ∑_m θ_m T^m` be the flow map of a line flow, an iterative Hasse-Schmidt map in characteristic `p`. A series `f` is in the kernel of level `k` if `θ_m(f) = 0` for `0 < m < p^k`. The kernel of level `k` is a subalgebra, `θ_m(f) = 0` for every `m` not divisible by `p^k`, and the kernel of level `k + 1` is the part of the kernel of level `k` where `θ_{p^k}` vanishes. On the kernel of level `k` the map `D = θ_{p^k}` is a derivation with `D^p = 0`.

## Main definitions

* `Singularity.Model.LineFlow.IsKernel`: the kernel of level `k`, `θ_m(f) = 0` for `0 < m < p^k`.
* `Singularity.Model.LineFlow.kernelSubalgebra`: the kernel of level `k` as a subalgebra.
* `Singularity.Model.LineFlow.layerDerivation`: the derivation `θ_{p^k}` of the kernel of level `k`.

## Main results

* `Singularity.Model.LineFlow.flowMap_coeff_C_mul`: `θ_m` is linear over the constants.
* `Singularity.Model.LineFlow.flowMap_coeff_pow_mul_eq_zero`: if `θ_{p^e}(f) = 0` then `θ_{p^e s}(f) = 0` for `s` prime to `p`.
* `Singularity.Model.LineFlow.IsKernel.coeff_eq_zero`: on the kernel of level `k`, `θ_m` vanishes unless `p^k` divides `m`.
* `Singularity.Model.LineFlow.isKernel_succ_iff`: the kernel of level `k + 1` is the kernel of `θ_{p^k}` on the kernel of level `k`.
* `Singularity.Model.LineFlow.layerDerivation_pow_char`: `D^p = 0`.
* `Singularity.Model.LevelData.exists_tay'_eq_C_mul`: dominance, `tay'(x)` is `x` times an integral unit.

## Proof

By iterativity `θ_{p^e}(θ_{p^e (s - 1)}(f)) = C(p^e s, p^e) θ_{p^e s}(f)`, the left side is `θ_{p^e (s - 1)}(θ_{p^e}(f))` since the `θ_m` commute, and `C(p^e s, p^e) = s` modulo `p` by Lucas's theorem. Writing `m = p^e s` with `s` prime to `p` gives the vanishing off the multiples of `p^k`, and `m = p^k a` with `0 < a < p` gives the step from level `k` to level `k + 1`. In the Leibniz formula `θ_{p^k}(f g) = ∑ θ_a(f) θ_b(g)` over `a + b = p^k` only the terms with `a = 0` or `b = 0` survive on the kernel. Finally `D^a = a! θ_{p^k a}` on the kernel, and `p!` is `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

namespace LineFlow

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat} (L : LineFlow Y)

/-- Lucas's theorem in the form `C(p^e s, p^e) = s` in characteristic `p`. -/
private theorem cast_choose_pow_mul {R : Type*} [AddMonoidWithOne R] [Fact p.Prime] [CharP R p]
    (e s : ℕ) : (((p ^ e * s).choose (p ^ e) : ℕ) : R) = s := by
  refine CharP.natCast_eq_natCast' R p ?_
  induction e with
  | zero =>
    rw [pow_zero, one_mul, Nat.choose_one_right]
  | succ e ih =>
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    rw [pow_succ', mul_assoc, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp0,
      Nat.mul_div_cancel_left _ hp0, Nat.choose_self, one_mul]
    exact ih

omit [ExpChar P p] in
/-- A series killed by a nonzero integer is zero. -/
private theorem eq_zero_of_natCast_mul_eq_zero [CharP P p] {s : ℕ} (hs : ¬ p ∣ s)
    {g : MvPowerSeries (Fin (j + 1)) P} (h : (s : MvPowerSeries (Fin (j + 1)) P) * g = 0) :
    g = 0 := by
  rw [← map_natCast (C (σ := Fin (j + 1)) (R := P))] at h
  have hs' : (s : P) ≠ 0 := fun h0 => hs ((CharP.cast_eq_zero_iff P p s).1 h0)
  exact ((Ne.isUnit hs').map C).mul_right_eq_zero.1 h

/-- `θ_m` is linear over the constants. -/
theorem flowMap_coeff_C_mul (m : ℕ) (a : P) (f : MvPowerSeries (Fin (j + 1)) P) :
    L.flowMap.coeff m (C a * f) = C a * L.flowMap.coeff m f := by
  rw [HasseSchmidtMap.coeff_apply, HasseSchmidtMap.coeff_apply, map_mul, flowMap_apply, subst_C,
    optionEquivLeft_C, PowerSeries.coeff_C_mul]

/-- If `θ_{p^e}(f) = 0` then `θ_{p^e s}(f) = 0` for `s` prime to `p`, since
`θ_{p^e}(θ_{p^e (s - 1)}(f)) = s θ_{p^e s}(f)`. -/
theorem flowMap_coeff_pow_mul_eq_zero [Fact p.Prime] {f : MvPowerSeries (Fin (j + 1)) P}
    {e s : ℕ} (hs : ¬ p ∣ s) (h : L.flowMap.coeff (p ^ e) f = 0) :
    L.flowMap.coeff (p ^ e * s) f = 0 := by
  have : CharP P p := (expChar_prime_iff (R := P) Fact.out).1 inferInstance
  have : CharP (MvPowerSeries (Fin (j + 1)) P) p :=
    charP_of_injective_ringHom (C_injective (σ := Fin (j + 1)) (R := P)) p
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs (dvd_zero p)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hs0
  have hit := L.isIterative_flowMap (p ^ e) (p ^ e * s) f
  rw [L.isIterative_flowMap.coeff_comm, h, map_zero, ← Nat.choose_symm_add,
    show p ^ e + p ^ e * s = p ^ e * (s + 1) by ring, cast_choose_pow_mul] at hit
  exact eq_zero_of_natCast_mul_eq_zero hs hit.symm

/-- The kernel of level `k` of the flow map: `θ_m(f) = 0` for `0 < m < p^k`. -/
def IsKernel (k : ℕ) (f : MvPowerSeries (Fin (j + 1)) P) : Prop :=
  ∀ m, 0 < m → m < p ^ k → L.flowMap.coeff m f = 0

variable {L}

/-- On the kernel of level `k`, `θ_m` vanishes unless `p^k` divides `m`. -/
theorem IsKernel.coeff_eq_zero [Fact p.Prime] {k : ℕ} {f : MvPowerSeries (Fin (j + 1)) P}
    (h : L.IsKernel k f) {m : ℕ} (hm : ¬ p ^ k ∣ m) : L.flowMap.coeff m f = 0 := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero _)
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.one_lt.ne'
  have he : e < k := by
    by_contra! hke
    exact hm (Dvd.dvd.mul_right (pow_dvd_pow p hke) s)
  exact L.flowMap_coeff_pow_mul_eq_zero hs
    (h _ (pow_pos hp.pos e) (Nat.pow_lt_pow_right hp.one_lt he))

/-- The kernel of level `k + 1` is the kernel of `θ_{p^k}` on the kernel of level `k`. -/
theorem isKernel_succ_iff [Fact p.Prime] {k : ℕ} {f : MvPowerSeries (Fin (j + 1)) P} :
    L.IsKernel (k + 1) f ↔ L.IsKernel k f ∧ L.flowMap.coeff (p ^ k) f = 0 := by
  have hp : p.Prime := Fact.out
  have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
  refine ⟨fun h => ⟨fun m hm hmk => h m hm (hmk.trans hlt), h _ (pow_pos hp.pos k) hlt⟩,
    fun ⟨h, h'⟩ m hm hmk => ?_⟩
  by_cases hd : p ^ k ∣ m
  · obtain ⟨a, rfl⟩ := hd
    refine L.flowMap_coeff_pow_mul_eq_zero (Nat.not_dvd_of_pos_of_lt ?_ ?_) h'
    · exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
    · rw [pow_succ] at hmk
      exact Nat.lt_of_mul_lt_mul_left hmk
  · exact h.coeff_eq_zero hd

variable (L)

/-- The kernel of level `k` of the flow map as a subalgebra. -/
def kernelSubalgebra (k : ℕ) : Subalgebra P (MvPowerSeries (Fin (j + 1)) P) where
  carrier := {f | L.IsKernel k f}
  mul_mem' {f g} hf hg m hm hmk := by
    rw [HasseSchmidtMap.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.1 with h0 | h0
    · rw [hg x.2 (by omega) (by omega), mul_zero]
    · rw [hf x.1 h0 (by omega), zero_mul]
  add_mem' {f g} hf hg m hm hmk := by rw [map_add, hf m hm hmk, hg m hm hmk, add_zero]
  algebraMap_mem' a m hm _ := by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      flowMap_coeff_C, ite_eq_right hm.ne']

theorem mem_kernelSubalgebra {k : ℕ} {f : MvPowerSeries (Fin (j + 1)) P} :
    f ∈ L.kernelSubalgebra k ↔ L.IsKernel k f :=
  Iff.rfl

/-- `θ_{p^k}` maps the kernel of level `k` to itself, since the `θ_m` commute. -/
theorem flowMap_coeff_pow_mem [Fact p.Prime] {k : ℕ} {f : MvPowerSeries (Fin (j + 1)) P}
    (hf : f ∈ L.kernelSubalgebra k) : L.flowMap.coeff (p ^ k) f ∈ L.kernelSubalgebra k :=
  L.mem_kernelSubalgebra.2 fun m hm hmk => by
    rw [L.isIterative_flowMap.coeff_comm, L.mem_kernelSubalgebra.1 hf m hm hmk, map_zero]

/-- The derivation `D = θ_{p^k}` of the kernel of level `k`. -/
def layerDerivation [Fact p.Prime] (k : ℕ) :
    Derivation P (L.kernelSubalgebra k) (L.kernelSubalgebra k) :=
  Derivation.mk'
    { toFun := fun f => ⟨L.flowMap.coeff (p ^ k) f, L.flowMap_coeff_pow_mem f.2⟩
      map_add' := fun f g => Subtype.ext (map_add _ _ _)
      map_smul' := fun a f => Subtype.ext (by
        change L.flowMap.coeff (p ^ k) (a • (f : MvPowerSeries (Fin (j + 1)) P)) =
          a • L.flowMap.coeff (p ^ k) f
        rw [smul_eq_C_mul, smul_eq_C_mul, flowMap_coeff_C_mul]) }
    fun f g => Subtype.ext (by
      change L.flowMap.coeff (p ^ k) ((f : MvPowerSeries (Fin (j + 1)) P) * g) =
        f * L.flowMap.coeff (p ^ k) g + g * L.flowMap.coeff (p ^ k) f
      have hp : p.Prime := Fact.out
      have hpk : 0 < p ^ k := pow_pos hp.pos k
      rw [HasseSchmidtMap.coeff_mul, Finset.sum_eq_add_of_mem (0, p ^ k) (p ^ k, 0)
        (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add _))
        (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero _))
        (fun h => hpk.ne (congrArg Prod.fst h))]
      · dsimp only
        rw [HasseSchmidtMap.coeff_zero_apply, HasseSchmidtMap.coeff_zero_apply]
        ring
      · rintro ⟨a, b⟩ hab ⟨h0, h1⟩
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        have ha : 0 < a := Nat.pos_of_ne_zero fun ha => h0 (by simp_all)
        have hb : 0 < b := Nat.pos_of_ne_zero fun hb => h1 (by simp_all)
        rw [L.mem_kernelSubalgebra.1 f.2 a ha (by omega), zero_mul])

@[simp]
theorem coe_layerDerivation [Fact p.Prime] (k : ℕ) (f : L.kernelSubalgebra k) :
    (L.layerDerivation k f : MvPowerSeries (Fin (j + 1)) P) = L.flowMap.coeff (p ^ k) f :=
  rfl

/-- `D^p = 0` for the derivation `D = θ_{p^k}` of the kernel of level `k`, since
`D^a = a! θ_{p^k a}` on the kernel. -/
theorem layerDerivation_pow_char [Fact p.Prime] (k : ℕ) :
    (L.layerDerivation k).toLinearMap ^ p = 0 := by
  have hp : p.Prime := Fact.out
  have : CharP (MvPowerSeries (Fin (j + 1)) P) p :=
    have : CharP P p := (expChar_prime_iff (R := P) hp).1 inferInstance
    charP_of_injective_ringHom (C_injective (σ := Fin (j + 1)) (R := P)) p
  have key (f : L.kernelSubalgebra k) (a : ℕ) :
      (((L.layerDerivation k).toLinearMap ^ a) f : MvPowerSeries (Fin (j + 1)) P) =
        (a.factorial : MvPowerSeries (Fin (j + 1)) P) * L.flowMap.coeff (p ^ k * a) f := by
    induction a with
    | zero =>
      rw [pow_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, one_mul, mul_zero,
        HasseSchmidtMap.coeff_zero_apply]
    | succ a ih =>
      rw [pow_succ', Module.End.mul_apply]
      change L.flowMap.coeff (p ^ k)
        ((((L.layerDerivation k).toLinearMap ^ a) f : MvPowerSeries (Fin (j + 1)) P)) = _
      rw [ih, ← map_natCast (C (σ := Fin (j + 1)) (R := P)), flowMap_coeff_C_mul,
        L.isIterative_flowMap (p ^ k) (p ^ k * a) f, ← Nat.choose_symm_add,
        show p ^ k + p ^ k * a = p ^ k * (a + 1) by ring, cast_choose_pow_mul, map_natCast,
        ← mul_assoc, ← Nat.cast_mul, mul_comm a.factorial, ← Nat.factorial_succ]
  refine LinearMap.ext fun f => Subtype.ext ?_
  rw [key, (CharP.cast_eq_zero_iff _ p _).2 (Nat.dvd_factorial hp.pos le_rfl), zero_mul]
  rfl

/-- **Dominance.** `tay'(x)` is `x` times an integral unit `e` with an integral inverse `e'`. -/
theorem _root_.Singularity.Model.LevelData.exists_tay'_eq_C_mul
    (Y : LevelData p w η t (j + 1) hj .flat) (x : Y.T.K') :
    ∃ e e' : MvPowerSeries (Fin (j + 1)) P, constantCoeff e = 1 ∧ (∀ u, w (coeff u e) ≤ 1) ∧
      (∀ u, w (coeff u e') ≤ 1) ∧ e * e' = 1 ∧ Y.tay' x = C (x : P) * e := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 (u : Fin (j + 1) →₀ ℕ) : w (coeff u (1 : MvPowerSeries (Fin (j + 1)) P)) ≤ 1 := by
      rw [coeff_one]; split_ifs <;> simp
    exact ⟨1, 1, map_one _, h1, h1, mul_one 1, by simp⟩
  have hx' : (x : P) ≠ 0 := by simpa using hx
  set e := C (x : P)⁻¹ * Y.tay' x with he_def
  have he (u : Fin (j + 1) →₀ ℕ) : w (coeff u e) ≤ 1 := by
    rw [he_def, coeff_C_mul, map_mul, map_inv₀]
    calc (w x)⁻¹ * w (coeff u (Y.tay' x)) ≤ (w x)⁻¹ * w x := by
          gcongr
          exact Y.valuation_coeff_tay'_le x u
      _ = 1 := inv_mul_cancel₀ ((Valuation.ne_zero_iff w).2 hx')
  have hc : constantCoeff e = 1 := by
    rw [he_def, map_mul, constantCoeff_C, Y.constantCoeff_tay', inv_mul_cancel₀ hx']
  let e₀ : MvPowerSeries (Fin (j + 1)) w.integer := fun u => ⟨coeff u e, he u⟩
  have he₀ : MvPowerSeries.map w.integer.subtype e₀ = e :=
    MvPowerSeries.ext fun u => by rw [coeff_map]; rfl
  have hc₀ : constantCoeff e₀ = ((1 : w.integerˣ) : w.integer) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact Subtype.ext ((coeff_zero_eq_constantCoeff_apply e).trans hc)
  refine ⟨e, MvPowerSeries.map w.integer.subtype (invOfUnit e₀ 1), hc, he, fun u => ?_, ?_, ?_⟩
  · rw [coeff_map]
    exact (coeff u (invOfUnit e₀ 1)).2
  · rw [← he₀, ← map_mul, mul_invOfUnit e₀ 1 hc₀, map_one]
  · rw [he_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hx', map_one, one_mul]

end LineFlow

end Model

end Singularity
