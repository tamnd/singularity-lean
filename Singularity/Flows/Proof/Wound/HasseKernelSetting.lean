/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.HasseKernelSubst

/-!
# The layer setting and the kernels of an iterative Hasse-Schmidt map

This file is part of item F36 of the plan for the proof of Statement F (issue #1434), the generic form of the kernel layers of item A3 (rule R1a of the W10 paper, §7 of the A0 spike).
Let `θ = ∑_m θ_m T^m` be a Hasse-Schmidt map of `P⟦X_1, ..., X_d⟧` over a field `P` of characteristic `p`. The layer setting asks that `θ` fixes the constants, is iterative, and lowers the order of a series by at most `m` under `θ_m`.
The proofs are those of item A3 with the flow map replaced by `θ`; they use only the three properties of the layer setting. By iterativity `θ_{p^e}(θ_{p^e (s - 1)}(f)) = C(p^e s, p^e) θ_{p^e s}(f)`, and `C(p^e s, p^e) = s` modulo `p` by Lucas's theorem.
The facts on the closed unit polydisc are in `Singularity/Flows/Proof/Wound/HasseKernelSubst.lean`, the chain rule and the projection in `Singularity/Flows/Proof/Wound/HasseKernelChain.lean`, and one layer of the kernel coordinates in `Singularity/Flows/Proof/Wound/HasseKernel.lean`.

## Main definitions

* `Singularity.HasseSchmidtMap.FixesConstants`: `θ_m(a) = 0` for constants `a` and `m > 0`.
* `Singularity.HasseSchmidtMap.IsLayerSetting`: `θ` fixes the constants, is iterative and lowers orders by at most `m` under `θ_m`.
* `Singularity.HasseSchmidtMap.IsKernel`: the kernel of level `k`, `θ_m(f) = 0` for `0 < m < p^k`.
* `Singularity.HasseSchmidtMap.kernelSubalgebra`: the kernel of level `k` as a subalgebra.
* `Singularity.HasseSchmidtMap.IsLayerSetting.layerDerivation`: the derivation `θ_{p^k}` of the kernel of level `k`.
* `Singularity.HasseSchmidtMap.layerProj`: the projection `Σ_(i<p) (-y)^i E^i f / i!` for `E = g θ_(p^k)`.

## Main results

* `Singularity.HasseSchmidtMap.FixesConstants.coeff_C_mul`: `θ_m` is linear over the constants.
* `Singularity.HasseSchmidtMap.IsLayerSetting.coeff_pow_mul_eq_zero`: if `θ_{p^e}(f) = 0` then `θ_{p^e s}(f) = 0` for `s` prime to `p`.
* `Singularity.HasseSchmidtMap.IsLayerSetting.isKernel_succ_iff`: the kernel of level `k + 1` is the kernel of `θ_{p^k}` on the kernel of level `k`.
* `Singularity.HasseSchmidtMap.IsLayerSetting.layerDerivation_pow_char`: `D^p = 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace HasseSchmidtMap

variable {P : Type*} [Field P] {d : ℕ}

section Setting

variable (θ : HasseSchmidtMap (MvPowerSeries (Fin d) P))

/-- `θ` fixes the constants: `θ_0(a) = a` and `θ_m(a) = 0` for `m > 0`. -/
def FixesConstants : Prop :=
  ∀ (m : ℕ) (a : P), θ.coeff m (C a) = if m = 0 then C a else 0

/-- The layer setting: `θ` fixes the constants, is iterative, and `θ_m` lowers the order of a
series by at most `m`. -/
structure IsLayerSetting : Prop where
  fixesConstants : θ.FixesConstants
  isIterative : θ.IsIterative
  coeff_coeff_eq_zero (m : ℕ) {f : MvPowerSeries (Fin d) P} {N : ℕ}
    (hf : ∀ v : Fin d →₀ ℕ, v.degree < N → MvPowerSeries.coeff v f = 0)
    {u : Fin d →₀ ℕ}
    (hu : m + u.degree < N) : MvPowerSeries.coeff u (θ.coeff m f) = 0

variable {θ} in
/-- `θ_m` is linear over the constants. -/
theorem FixesConstants.coeff_C_mul (hC : θ.FixesConstants) (m : ℕ) (a : P)
    (f : MvPowerSeries (Fin d) P) : θ.coeff m (C a * f) = C a * θ.coeff m f := by
  rw [θ.coeff_mul, Finset.sum_eq_single (0, m)]
  · dsimp only
    rw [hC 0 a, ite_eq_left rfl]
  · rintro ⟨i, l⟩ hil hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hil
    have hi : i ≠ 0 := fun hi => hne (by simp_all)
    rw [hC i a, ite_eq_right hi, zero_mul]
  · exact fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add m)) h

end Setting

section Kernel

variable (θ : HasseSchmidtMap (MvPowerSeries (Fin d) P)) (p : ℕ)

/-- The kernel of level `k` of `θ`: `θ_m(f) = 0` for `0 < m < p^k`. -/
def IsKernel (k : ℕ) (f : MvPowerSeries (Fin d) P) : Prop :=
  ∀ m, 0 < m → m < p ^ k → θ.coeff m f = 0

/-- The kernel of level `k` of `θ` as a subalgebra. -/
def kernelSubalgebra (hC : θ.FixesConstants) (k : ℕ) : Subalgebra P (MvPowerSeries (Fin d) P) where
  carrier := {f | θ.IsKernel p k f}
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
      hC m a, ite_eq_right hm.ne']

variable {p} in
theorem mem_kernelSubalgebra (hC : θ.FixesConstants) {k : ℕ} {f : MvPowerSeries (Fin d) P} :
    f ∈ θ.kernelSubalgebra p hC k ↔ θ.IsKernel p k f :=
  Iff.rfl

/-- The operator `E = g θ_(p^k)`. -/
def layerOp (k : ℕ) (g f : MvPowerSeries (Fin d) P) : MvPowerSeries (Fin d) P :=
  g * θ.coeff (p ^ k) f

/-- The projection `Σ_(i<p) (-y)^i E^i f / i!` for `E = g θ_(p^k)`. -/
def layerProj (k : ℕ) (y g f : MvPowerSeries (Fin d) P) : MvPowerSeries (Fin d) P :=
  ∑ i ∈ Finset.range p, ((i.factorial : P)⁻¹) • ((-y) ^ i * (θ.layerOp p k g)^[i] f)

variable {θ p} in
/-- The inverse of a series in the kernel of level `k` is in the kernel of level `k`. -/
theorem IsKernel.of_mul_eq_one {k : ℕ} {e e' : MvPowerSeries (Fin d) P}
    (he : θ.IsKernel p k e) (hee : e * e' = 1) : θ.IsKernel p k e' := by
  intro m hm hmk
  have h := θ.coeff_mul m e e'
  rw [hee, HasseSchmidtMap.coeff_one, ite_eq_right hm.ne', Finset.sum_eq_single (0, m)] at h
  · rw [HasseSchmidtMap.coeff_zero_apply] at h
    calc θ.coeff m e' = e' * (e * θ.coeff m e') := by
          rw [← mul_assoc, mul_comm e', hee, one_mul]
      _ = 0 := by rw [← h, mul_zero]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have ha : 0 < a := Nat.pos_of_ne_zero fun ha => hne (by simp_all)
    rw [he a ha (by omega), zero_mul]
  · exact fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add m)) h

theorem constantCoeff_layerProj [Fact p.Prime] (k : ℕ) {y : MvPowerSeries (Fin d) P}
    (hy : constantCoeff y = 0) (g f : MvPowerSeries (Fin d) P) :
    constantCoeff (θ.layerProj p k y g f) = constantCoeff f := by
  have hp : p.Prime := Fact.out
  rw [layerProj, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [smul_eq_C_mul, map_mul, map_mul, map_pow, map_neg, hy, neg_zero, zero_pow hi, zero_mul,
      mul_zero]
  · exact fun h => absurd (Finset.mem_range.2 hp.pos) h

end Kernel

variable {p : ℕ}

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

/-- A series killed by a nonzero integer is zero. -/
private theorem eq_zero_of_natCast_mul_eq_zero [CharP P p] {s : ℕ} (hs : ¬ p ∣ s)
    {g : MvPowerSeries (Fin d) P} (h : (s : MvPowerSeries (Fin d) P) * g = 0) :
    g = 0 := by
  rw [← map_natCast (C (σ := Fin d) (R := P))] at h
  have hs' : (s : P) ≠ 0 := fun h0 => hs ((CharP.cast_eq_zero_iff P p s).1 h0)
  exact ((Ne.isUnit hs').map C).mul_right_eq_zero.1 h

namespace IsLayerSetting

variable {θ : HasseSchmidtMap (MvPowerSeries (Fin d) P)} (hθ : θ.IsLayerSetting)
include hθ

/-- In the layer setting, a series lies in the kernel subalgebra of level `k` exactly when it
lies in the kernel of level `k`. -/
theorem mem_kernelSubalgebra {k : ℕ} {f : MvPowerSeries (Fin d) P} :
    f ∈ θ.kernelSubalgebra p hθ.fixesConstants k ↔ θ.IsKernel p k f :=
  Iff.rfl

/-- If `θ_{p^e}(f) = 0` then `θ_{p^e s}(f) = 0` for `s` prime to `p`, since
`θ_{p^e}(θ_{p^e (s - 1)}(f)) = s θ_{p^e s}(f)`. -/
theorem coeff_pow_mul_eq_zero [ExpChar P p] [Fact p.Prime] {f : MvPowerSeries (Fin d) P}
    {e s : ℕ} (hs : ¬ p ∣ s) (h : θ.coeff (p ^ e) f = 0) :
    θ.coeff (p ^ e * s) f = 0 := by
  have : CharP P p := (expChar_prime_iff (R := P) Fact.out).1 inferInstance
  have : CharP (MvPowerSeries (Fin d) P) p :=
    charP_of_injective_ringHom (C_injective (σ := Fin d) (R := P)) p
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs (dvd_zero p)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hs0
  have hit := hθ.isIterative (p ^ e) (p ^ e * s) f
  rw [hθ.isIterative.coeff_comm, h, map_zero, ← Nat.choose_symm_add,
    show p ^ e + p ^ e * s = p ^ e * (s + 1) by ring, cast_choose_pow_mul] at hit
  exact eq_zero_of_natCast_mul_eq_zero hs hit.symm

/-- On the kernel of level `k`, `θ_m` vanishes unless `p^k` divides `m`. -/
theorem coeff_eq_zero_of_isKernel [ExpChar P p] [Fact p.Prime] {k : ℕ} {f : MvPowerSeries (Fin d) P}
    (h : θ.IsKernel p k f) {m : ℕ} (hm : ¬ p ^ k ∣ m) : θ.coeff m f = 0 := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero _)
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.one_lt.ne'
  have he : e < k := by
    by_contra! hke
    exact hm (Dvd.dvd.mul_right (pow_dvd_pow p hke) s)
  exact hθ.coeff_pow_mul_eq_zero hs
    (h _ (pow_pos hp.pos e) (Nat.pow_lt_pow_right hp.one_lt he))

/-- The kernel of level `k + 1` is the kernel of `θ_{p^k}` on the kernel of level `k`. -/
theorem isKernel_succ_iff [ExpChar P p] [Fact p.Prime] {k : ℕ} {f : MvPowerSeries (Fin d) P} :
    θ.IsKernel p (k + 1) f ↔ θ.IsKernel p k f ∧ θ.coeff (p ^ k) f = 0 := by
  have hp : p.Prime := Fact.out
  have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
  refine ⟨fun h => ⟨fun m hm hmk => h m hm (hmk.trans hlt), h _ (pow_pos hp.pos k) hlt⟩,
    fun ⟨h, h'⟩ m hm hmk => ?_⟩
  by_cases hd : p ^ k ∣ m
  · obtain ⟨a, rfl⟩ := hd
    refine hθ.coeff_pow_mul_eq_zero (Nat.not_dvd_of_pos_of_lt ?_ ?_) h'
    · exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
    · rw [pow_succ] at hmk
      exact Nat.lt_of_mul_lt_mul_left hmk
  · exact hθ.coeff_eq_zero_of_isKernel h hd

/-- `θ_{p^k}` maps the kernel of level `k` to itself, since the `θ_m` commute. -/
theorem coeff_pow_mem [Fact p.Prime] {k : ℕ} {f : MvPowerSeries (Fin d) P}
    (hf : f ∈ θ.kernelSubalgebra p hθ.fixesConstants k) :
    θ.coeff (p ^ k) f ∈ θ.kernelSubalgebra p hθ.fixesConstants k :=
  hθ.mem_kernelSubalgebra.2 fun m hm hmk => by
    rw [hθ.isIterative.coeff_comm, hθ.mem_kernelSubalgebra.1 hf m hm hmk, map_zero]

variable (p) in
/-- The derivation `D = θ_{p^k}` of the kernel of level `k`. -/
def layerDerivation [Fact p.Prime] (k : ℕ) :
    Derivation P (θ.kernelSubalgebra p hθ.fixesConstants k)
      (θ.kernelSubalgebra p hθ.fixesConstants k) :=
  Derivation.mk'
    { toFun := fun f => ⟨θ.coeff (p ^ k) f, hθ.coeff_pow_mem f.2⟩
      map_add' := fun f g => Subtype.ext (map_add _ _ _)
      map_smul' := fun a f => Subtype.ext (by
        change θ.coeff (p ^ k) (a • (f : MvPowerSeries (Fin d) P)) =
          a • θ.coeff (p ^ k) f
        rw [smul_eq_C_mul, smul_eq_C_mul, hθ.fixesConstants.coeff_C_mul]) }
    fun f g => Subtype.ext (by
      change θ.coeff (p ^ k) ((f : MvPowerSeries (Fin d) P) * g) =
        f * θ.coeff (p ^ k) g + g * θ.coeff (p ^ k) f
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
        rw [hθ.mem_kernelSubalgebra.1 f.2 a ha (by omega), zero_mul])

variable (p) in
@[simp]
theorem coe_layerDerivation [Fact p.Prime] (k : ℕ) (f : θ.kernelSubalgebra p hθ.fixesConstants k) :
    (hθ.layerDerivation p k f : MvPowerSeries (Fin d) P) = θ.coeff (p ^ k) f :=
  rfl

variable (p) in
/-- `D^p = 0` for the derivation `D = θ_{p^k}` of the kernel of level `k`, since
`D^a = a! θ_{p^k a}` on the kernel. -/
theorem layerDerivation_pow_char [ExpChar P p] [Fact p.Prime] (k : ℕ) :
    (hθ.layerDerivation p k).toLinearMap ^ p = 0 := by
  have hp : p.Prime := Fact.out
  have : CharP (MvPowerSeries (Fin d) P) p :=
    have : CharP P p := (expChar_prime_iff (R := P) hp).1 inferInstance
    charP_of_injective_ringHom (C_injective (σ := Fin d) (R := P)) p
  have key (f : θ.kernelSubalgebra p hθ.fixesConstants k) (a : ℕ) :
      (((hθ.layerDerivation p k).toLinearMap ^ a) f : MvPowerSeries (Fin d) P) =
        (a.factorial : MvPowerSeries (Fin d) P) * θ.coeff (p ^ k * a) f := by
    induction a with
    | zero =>
      rw [pow_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, one_mul, mul_zero,
        HasseSchmidtMap.coeff_zero_apply]
    | succ a ih =>
      rw [pow_succ', Module.End.mul_apply]
      change θ.coeff (p ^ k)
        ((((hθ.layerDerivation p k).toLinearMap ^ a) f : MvPowerSeries (Fin d) P)) = _
      rw [ih, ← map_natCast (C (σ := Fin d) (R := P)), hθ.fixesConstants.coeff_C_mul,
        hθ.isIterative (p ^ k) (p ^ k * a) f, ← Nat.choose_symm_add,
        show p ^ k + p ^ k * a = p ^ k * (a + 1) by ring, cast_choose_pow_mul, map_natCast,
        ← mul_assoc, ← Nat.cast_mul, mul_comm a.factorial, ← Nat.factorial_succ]
  refine LinearMap.ext fun f => Subtype.ext ?_
  rw [key, (CharP.cast_eq_zero_iff _ p _).2 (Nat.dvd_factorial hp.pos le_rfl), zero_mul]
  rfl

end IsLayerSetting

end HasseSchmidtMap

end Singularity
