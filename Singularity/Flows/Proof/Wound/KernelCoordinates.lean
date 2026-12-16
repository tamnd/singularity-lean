/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DerivationPowChar
import Singularity.Flows.Proof.Wound.FlowKernel

/-!
# The kernel coordinates of a line flow

This file is part of item A3 of the plan for the proof of Statement F (issue #1434), the kernel coordinates of a line flow. The kernel field of level `k` is the subfield `M_k` of the `x ∈ K'` with `ψ_m(x) = 0` for `0 < m < p^k`. A layer of level `k` is an orthonormal `p`-basis `γ` of `M_k` such that the series `c_l = tay'(γ_l) - γ_l` give coordinates of the kernel of level `k` of the flow map: substitution of `c` is isometric on bounded series, and a bounded series is in the kernel exactly when it is a bounded series in `c`.

## Main definitions

* `Singularity.Model.LineFlow.kernelField`: the kernel field `M_k` of level `k`.
* `Singularity.Model.LineFlow.layerCoord`: the coordinates `c_l = tay'(γ_l) - γ_l`.
* `Singularity.Model.LineFlow.IsLayer`: `γ` is a layer of level `k`.
* `Singularity.Model.LineFlow.layerSpeed`: the speed `ψ_{p^k}(γ_l)` of a family `γ` in `M_k`.

## Main results

* `Singularity.Model.LineFlow.mem_kernelField`: the membership condition of the kernel field.
* `Singularity.Model.LineFlow.kernelField_zero`: `M_0 = K'`.
* `Singularity.Model.LineFlow.kernelField_succ_le`: `M_{k+1} ≤ M_k`.
* `Singularity.Model.LineFlow.isLayer_zero`: the base coordinates `u` are a layer of level `0`.
* `Singularity.Model.LineFlow.mem_kernelField_iff_isKernel`: `x ∈ M_k` if and only if `tay'(x)` is in
  the kernel of level `k` of the flow map.
* `Singularity.Model.LineFlow.exists_sum_pow_eq`: `M_k = M_{k+1} + M_{k+1} γ + ... + M_{k+1} γ^(p-1)`
  when `ψ_{p^k}(γ) ≠ 0`.
* `Singularity.Model.LineFlow.valuation_sum_pow_eq`: this decomposition is orthonormal when `γ` is
  part of an orthonormal `p`-basis of `M_k` with largest speed.
* `Singularity.Model.LineFlow.IsLayer.of_isOrthonormalPBasis`: every orthonormal `p`-basis of the
  kernel field of a layer is a layer.

## Proof

The kernel field is the image in `P` of the equaliser of the ring maps `ψ` and `C` from `K'` to `K'[[T]]` modulo `T^(p^k)`, so it is a subfield. At level `0` there is no `m` with `0 < m < 1`, the base coordinates `u` are an orthonormal `p`-basis of `K'`, and `tay'(u_l) - u_l = X_l`, so substitution of `c` is the identity.

The map `D = ψ_{p^k}` is a derivation of `M_k`, because `ψ_m` vanishes on `M_k` for `0 < m < p^k`. Through `tay'` it is the derivation `θ_{p^k}` of the kernel of level `k` of the flow map, so `D^p = 0` and the kernel of `D` is `M_{k+1}`. If `D γ ≠ 0`, then `W = D / D(γ)` has `W γ = 1` and `W^p = 0`, and the Taylor formula for `W` gives the decomposition. If `γ` is part of an orthonormal `p`-basis with largest speed, then `|W y| ≤ |y|` by the orthonormal expansion, and `W^n` of `∑_{i ≤ n} a_i γ^i` is `n! a_n`, so `|a_n|` is at most the value of the sum.

If `γ` is a layer and `γ'` is another orthonormal `p`-basis of `M_k`, then `tay'(y) = G(y)(c)` for a unique bounded series `G(y)` for each `y ∈ M_k`, and `G` is a ring map. The linear coefficients of `G` are derivations `D_b` of `M_k` with `D_b(γ_i) = δ_{b i}`, and a derivation is determined by its values on the `p`-basis `γ'`, so `D_b = ∑_a D_b(γ'_a) ∂'_a` for the dual derivations `∂'_a` of `γ'`. So the linear part of `V_a = G(γ'_a) - γ'_a` times the matrix `∂'_a(γ_i)` is the identity, and both have integral entries, so `V` is an automorphism of the closed unit polydisc. The coordinates of `γ'` are `V(c)`, which gives both conditions for `γ'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

open Polydisc

namespace Model

namespace LineFlow

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat} (L : LineFlow Y)

/-- The equaliser of `ψ` and `C` modulo `T^N`: the `x ∈ K'` with `ψ_m(x) = 0` for `0 < m < N`. -/
private def eqLocusMod (N : ℕ) : Subfield Y.T.K' :=
  RingHom.eqLocusField ((Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ N})).comp L.ψ)
    ((Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ N})).comp PowerSeries.C)

/-- `φ ≡ C x` modulo `T^N` if and only if `φ_m = 0` for `0 < m < N`, when `φ_0 = x`. -/
private theorem mk_eq_mk_iff {F : Type*} [CommRing F] {φ : PowerSeries F} {x : F}
    (hx : PowerSeries.constantCoeff φ = x) {N : ℕ} :
    Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ N}) φ =
      Ideal.Quotient.mk (Ideal.span {PowerSeries.X ^ N}) (PowerSeries.C x) ↔
      ∀ m, 0 < m → m < N → PowerSeries.coeff m φ = 0 := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  refine forall_congr' fun m => ⟨fun h hm hmN => ?_, fun h hmN => ?_⟩
  · have h' := h hmN
    rwa [map_sub, PowerSeries.coeff_C, ite_eq_right hm.ne', sub_zero] at h'
  · rw [map_sub, PowerSeries.coeff_C]
    split_ifs with hm
    · rw [hm, PowerSeries.coeff_zero_eq_constantCoeff_apply, hx, sub_self]
    · rw [h (Nat.pos_of_ne_zero hm) hmN, sub_zero]

private theorem mem_eqLocusMod {N : ℕ} {x : Y.T.K'} :
    x ∈ L.eqLocusMod N ↔ ∀ m, 0 < m → m < N → PowerSeries.coeff m (L.ψ x) = 0 :=
  mk_eq_mk_iff (L.constantCoeff_ψ x)

/-- The kernel field `M_k` of level `k`: the `x ∈ K'` with `ψ_m(x) = 0` for `0 < m < p^k`, as a
subfield of `P`. -/
def kernelField (k : ℕ) : Subfield P :=
  (L.eqLocusMod (p ^ k)).map Y.T.K'.subtype

theorem mem_kernelField {k : ℕ} {x : P} : x ∈ L.kernelField k ↔
    ∃ h : x ∈ Y.T.K', ∀ m, 0 < m → m < p ^ k → PowerSeries.coeff m (L.ψ ⟨x, h⟩) = 0 := by
  refine ⟨fun hx => ?_, fun ⟨h, hm⟩ => Subfield.mem_map.2 ⟨⟨x, h⟩, L.mem_eqLocusMod.2 hm, rfl⟩⟩
  obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
  exact ⟨y.2, L.mem_eqLocusMod.1 hy⟩

theorem kernelField_le (k : ℕ) : L.kernelField k ≤ Y.T.K' :=
  fun _ hx => (L.mem_kernelField.1 hx).1

theorem kernelField_zero : L.kernelField 0 = Y.T.K' := by
  refine le_antisymm (L.kernelField_le 0) fun x hx => L.mem_kernelField.2 ⟨hx, fun m h0 h1 => ?_⟩
  rw [pow_zero] at h1
  omega

theorem kernelField_succ_le (k : ℕ) : L.kernelField (k + 1) ≤ L.kernelField k := by
  intro x hx
  obtain ⟨h, hm⟩ := L.mem_kernelField.1 hx
  exact L.mem_kernelField.2 ⟨h, fun m h0 h1 =>
    hm m h0 (h1.trans_le (Nat.pow_le_pow_right (expChar_pos P p) k.le_succ))⟩

/-- The coordinates `c_l = tay'(γ_l) - γ_l` of a family `γ` in the kernel field of level `k`. -/
def layerCoord {k : ℕ} (γ : Fin (j + 1) → L.kernelField k) (l : Fin (j + 1)) :
    MvPowerSeries (Fin (j + 1)) P :=
  Y.tay' ⟨γ l, L.kernelField_le k (γ l).2⟩ - C (γ l : P)

/-- A layer of level `k`: an orthonormal `p`-basis `γ` of the kernel field of level `k` whose
coordinates `c` give an isometric substitution on bounded series, whose image is the bounded part
of the kernel of level `k` of the flow map. -/
structure IsLayer (k : ℕ) (γ : Fin (j + 1) → L.kernelField k) : Prop where
  isOrthonormalPBasis : IsOrthonormalPBasis p (w.comap (L.kernelField k).subtype) γ
  unitNorm_subst : ∀ g : MvPowerSeries (Fin (j + 1)) P, IsUnitBounded w g →
    unitNorm w (subst (L.layerCoord γ) g) = unitNorm w g
  isKernel_iff : ∀ f : MvPowerSeries (Fin (j + 1)) P, IsUnitBounded w f →
    (L.IsKernel k f ↔ ∃ g, IsUnitBounded w g ∧ f = subst (L.layerCoord γ) g)

/-- The base coordinates `u` are a layer of level `0`. -/
theorem isLayer_zero : ∃ γ, L.IsLayer 0 γ := by
  have hu : ∀ (F : Subfield P) (hF : F = Y.T.K'),
      IsOrthonormalPBasis p (w.comap F.subtype) fun l => (⟨Y.T.u l, hF.ge (Y.T.u l).2⟩ : F) := by
    rintro F rfl
    exact Y.T.isOrthonormalPBasis_u
  have hc : L.layerCoord (fun l => ⟨Y.T.u l, L.kernelField_zero.ge (Y.T.u l).2⟩) = X := by
    funext l
    simp only [layerCoord, Subtype.coe_eta, Y.tay'_u, add_sub_cancel_left]
  refine ⟨_, hu _ L.kernelField_zero, fun g _ => by rw [hc, subst_self, id], fun f hf => ?_⟩
  rw [hc, subst_self]
  exact ⟨fun _ => ⟨f, hf, rfl⟩, fun _ m h0 h1 => absurd h1 (by rw [pow_zero]; omega)⟩

/-- A derivation `W` with `|W τ_i| ≤ 1` on an orthonormal `p`-basis `τ` is contractive. -/
private theorem valuation_derivation_le {F : Type*} [Field F] [ExpChar F p] [Fact p.Prime]
    {v : Valuation F ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → F}
    (hτ : IsOrthonormalPBasis p v τ) (W : Derivation ℤ F F) (hW : ∀ i, v (W (τ i)) ≤ 1) (y : F) :
    v (W y) ≤ v y := by
  have : CharP F p := (expChar_prime_iff (R := F) Fact.out).1 inferInstance
  have hWp (a : F) : W (a ^ p ^ 1) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_pow, CharP.cast_eq_zero,
      zero_pow one_ne_zero, zero_mul]
  have hmul (a b : F) (ha : v a ≤ 1 ∧ v (W a) ≤ 1) (hb : v b ≤ 1 ∧ v (W b) ≤ 1) :
      v (a * b) ≤ 1 ∧ v (W (a * b)) ≤ 1 := by
    refine ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Valuation.map_add_le v (by rw [map_mul]; exact mul_le_one' ha.1 hb.2)
      (by rw [map_mul]; exact mul_le_one' hb.1 ha.2)
  have hpow (i : ι) (n : ℕ) : v (τ i ^ n) ≤ 1 ∧ v (W (τ i ^ n)) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih ⟨(hτ.2 i).le, hW i⟩
  have hm (f : ι → Fin (p ^ 1)) : v (W (∏ i, τ i ^ (f i : ℕ))) ≤ 1 :=
    (Finset.prod_induction (s := Finset.univ) (fun i => τ i ^ (f i : ℕ))
      (fun z => v z ≤ 1 ∧ v (W z) ≤ 1) hmul (by simp) fun i _ => hpow i _).2
  obtain ⟨z, rfl⟩ := hτ.1.1.exists_eq_sum_pow_mul_prod 1 y
  rw [hτ.valuation_sum_pow 1 z, map_sum]
  refine Valuation.map_sum_le v fun f _ => le_trans ?_
    (Finset.le_sup (f := fun f => v (z f) ^ p ^ 1) (Finset.mem_univ f))
  rw [Derivation.leibniz, hWp, smul_zero, add_zero, smul_eq_mul, map_mul, map_pow]
  exact mul_le_of_le_one_right' (hm f)

section Decomposition

variable [Fact p.Prime]

omit [Fact p.Prime] in
private theorem tay'_eq_zero_iff {x : Y.T.K'} : Y.tay' x = 0 ↔ x = 0 :=
  ⟨fun h => Subtype.ext (by simpa [h] using (Y.constantCoeff_tay' x).symm), fun h => by
    rw [h, map_zero]⟩

/-- An element of `K'` is in the kernel field of level `k` if and only if its Taylor series is in
the kernel of level `k` of the flow map. -/
theorem mem_kernelField_iff_isKernel {k : ℕ} (x : Y.T.K') :
    (x : P) ∈ L.kernelField k ↔ L.IsKernel k (Y.tay' x) := by
  rw [mem_kernelField]
  refine ⟨fun ⟨_, h⟩ m hm hmk => ?_, fun h => ⟨x.2, fun m hm hmk => ?_⟩⟩
  · have h' := h m hm hmk
    rw [Subtype.coe_eta] at h'
    rw [L.flowMap_coeff_tay', h', map_zero]
  · exact tay'_eq_zero_iff.1 (by rw [← L.flowMap_coeff_tay']; exact h m hm hmk)

/-- The inclusion of the kernel field of level `k` in `K'`. -/
private abbrev incl (k : ℕ) : L.kernelField k →+* Y.T.K' :=
  Subfield.inclusion (L.kernelField_le k)

omit [Fact p.Prime] in
private theorem coeff_ψ_eq_zero {k : ℕ} (x : L.kernelField k) {m : ℕ} (hm : 0 < m)
    (hmk : m < p ^ k) : PowerSeries.coeff m (L.ψ (L.incl k x)) = 0 :=
  (L.mem_kernelField.1 x.2).2 m hm hmk

private theorem coeff_ψ_mem {k : ℕ} (x : L.kernelField k) :
    ((PowerSeries.coeff (p ^ k) (L.ψ (L.incl k x)) : Y.T.K') : P) ∈ L.kernelField k := by
  rw [mem_kernelField_iff_isKernel, ← L.flowMap_coeff_tay']
  exact L.flowMap_coeff_pow_mem ((L.mem_kernelField_iff_isKernel (L.incl k x)).1 x.2)

/-- The Leibniz rule for `ψ_{p^k}` on the kernel field of level `k`. -/
private theorem coeff_ψ_mul {k : ℕ} (x y : L.kernelField k) :
    PowerSeries.coeff (p ^ k) (L.ψ (L.incl k (x * y))) =
      L.incl k x * PowerSeries.coeff (p ^ k) (L.ψ (L.incl k y)) +
        L.incl k y * PowerSeries.coeff (p ^ k) (L.ψ (L.incl k x)) := by
  have hpk : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  rw [map_mul (L.incl k), map_mul L.ψ, PowerSeries.coeff_mul, Finset.sum_eq_add_of_mem (0, p ^ k)
    (p ^ k, 0) (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add _))
    (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero _))
    (fun h => hpk.ne (congrArg Prod.fst h))]
  · dsimp only
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, L.constantCoeff_ψ, L.constantCoeff_ψ]
    ring
  · rintro ⟨a, b⟩ hab ⟨h0, h1⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have ha : 0 < a := Nat.pos_of_ne_zero fun ha => h0 (by simp_all)
    have hb : 0 < b := Nat.pos_of_ne_zero fun hb => h1 (by simp_all)
    rw [L.coeff_ψ_eq_zero x ha (by omega), zero_mul]

/-- The derivation `D = ψ_{p^k}` of the kernel field of level `k`. -/
private def kernelDerivation (k : ℕ) : Derivation ℤ (L.kernelField k) (L.kernelField k) :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      { toFun := fun x => ⟨_, L.coeff_ψ_mem x⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) })
    fun x y => Subtype.ext (congrArg (fun z : Y.T.K' => (z : P)) (L.coeff_ψ_mul x y))

/-- `D^p = 0`, by comparison with the derivation `θ_{p^k}` of the kernel of level `k` through
`tay'`. -/
private theorem kernelDerivation_pow_char (k : ℕ) :
    (L.kernelDerivation k).toLinearMap ^ p = 0 := by
  have key (n : ℕ) (x : L.kernelField k) :
      Y.tay' (L.incl k (((L.kernelDerivation k).toLinearMap ^ n) x)) =
        (((L.layerDerivation k).toLinearMap ^ n)
          ⟨Y.tay' (L.incl k x), (L.mem_kernelField_iff_isKernel (L.incl k x)).1 x.2⟩ :
            MvPowerSeries (Fin (j + 1)) P) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      exact (L.flowMap_coeff_tay' (p ^ k)
        (L.incl k (((L.kernelDerivation k).toLinearMap ^ n) x))).symm.trans
          (congrArg (L.flowMap.coeff (p ^ k)) ih)
  refine LinearMap.ext fun x => Subtype.ext ?_
  have h := key p x
  rw [L.layerDerivation_pow_char, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    tay'_eq_zero_iff] at h
  exact congrArg (fun z : Y.T.K' => (z : P)) h

/-- On the kernel field of level `k`, the kernel of `D` is the kernel field of level `k + 1`. -/
private theorem mem_kernelField_succ_iff {k : ℕ} (x : L.kernelField k) :
    (x : P) ∈ L.kernelField (k + 1) ↔ L.kernelDerivation k x = 0 := by
  rw [show (x : P) = (L.incl k x : P) from rfl, mem_kernelField_iff_isKernel, isKernel_succ_iff,
    L.flowMap_coeff_tay', tay'_eq_zero_iff]
  exact ⟨fun h => Subtype.ext (congrArg (fun z : Y.T.K' => (z : P)) h.2),
    fun h => ⟨(L.mem_kernelField_iff_isKernel (L.incl k x)).1 x.2,
      Subtype.ext (congrArg (fun z : L.kernelField k => (z : P)) h)⟩⟩

/-- `ψ_{p^k}(γ_l)`, the speed of the layer at `γ_l`. -/
def layerSpeed {k : ℕ} (γ : Fin (j + 1) → L.kernelField k) (l : Fin (j + 1)) : P :=
  ((PowerSeries.coeff (p ^ k) (L.ψ ⟨γ l, L.kernelField_le k (γ l).2⟩) : Y.T.K') : P)

private theorem layerSpeed_eq {k : ℕ} (γ : Fin (j + 1) → L.kernelField k) (l : Fin (j + 1)) :
    L.layerSpeed γ l = (L.kernelDerivation k (γ l) : P) :=
  rfl

/-- If `ψ_{p^k}(γ_{l₀}) ≠ 0`, then `M_k = M_{k+1} + M_{k+1} γ_{l₀} + ... + M_{k+1} γ_{l₀}^(p-1)`. -/
theorem exists_sum_pow_eq {k : ℕ} {γ : Fin (j + 1) → L.kernelField k} {l₀ : Fin (j + 1)}
    (hρ : L.layerSpeed γ l₀ ≠ 0) (x : L.kernelField k) :
    ∃ a : Fin p → L.kernelField (k + 1), (x : P) = ∑ i, (a i : P) * (γ l₀ : P) ^ (i : ℕ) := by
  have : CharP P p := (expChar_prime_iff (R := P) Fact.out).1 inferInstance
  have : CharP (L.kernelField k) p :=
    RingHom.charP (L.kernelField k).subtype Subtype.val_injective p
  have hD : L.kernelDerivation k (γ l₀) ≠ 0 := fun h => hρ (by
    rw [layerSpeed_eq, h, ZeroMemClass.coe_zero])
  have hW1 : ((L.kernelDerivation k (γ l₀))⁻¹ • L.kernelDerivation k) (γ l₀) = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hD]
  obtain ⟨b, hb, hx⟩ := exists_taylor_of_mem_submodule _ p
    (derivation_inv_smul_pow_char_eq_zero p _ (L.kernelDerivation_pow_char k) hD) hW1 ⊤
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top) (Submodule.mem_top (x := x))
  have hb' (i : ℕ) : L.kernelDerivation k (b i) = 0 := by
    have h := (hb i).2
    rw [Derivation.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hD)
  refine ⟨fun i => ⟨b i, (L.mem_kernelField_succ_iff (b i)).2 (hb' i)⟩, ?_⟩
  rw [hx, AddSubmonoidClass.coe_finsetSum, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    exact mul_comm _ _

/-- The decomposition of `exists_sum_pow_eq` is orthonormal when `γ` is an orthonormal `p`-basis of
`M_k` and `|ψ_{p^k}(γ_{l₀})|` is largest. -/
theorem valuation_sum_pow_eq {k : ℕ} {γ : Fin (j + 1) → L.kernelField k}
    (hγ : IsOrthonormalPBasis p (w.comap (L.kernelField k).subtype) γ) {l₀ : Fin (j + 1)}
    (hl₀ : ∀ l, w (L.layerSpeed γ l) ≤ w (L.layerSpeed γ l₀)) (hρ : L.layerSpeed γ l₀ ≠ 0)
    (a : Fin p → L.kernelField (k + 1)) :
    w (∑ i, (a i : P) * (γ l₀ : P) ^ (i : ℕ)) = Finset.univ.sup fun i => w (a i) := by
  have hp : p.Prime := Fact.out
  have : CharP P p := (expChar_prime_iff (R := P) hp).1 inferInstance
  have : CharP (L.kernelField k) p :=
    RingHom.charP (L.kernelField k).subtype Subtype.val_injective p
  have hD : L.kernelDerivation k (γ l₀) ≠ 0 := fun h => hρ (by
    rw [layerSpeed_eq, h, ZeroMemClass.coe_zero])
  set v := w.comap (L.kernelField k).subtype
  set D := L.kernelDerivation k
  set γ₀ := γ l₀
  have hγ₀ : w γ₀ = 1 := hγ.2 l₀
  have hpos : 0 < v (D γ₀) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hD)
  set W := (D γ₀)⁻¹ • D
  have hW1 : W γ₀ = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hD]
  have hWc (n : ℕ) (y : L.kernelField k) : v ((W.toLinearMap ^ n) y) ≤ v y := by
    induction n generalizing y with
    | zero => rw [pow_zero, Module.End.one_apply]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply]
      refine (ih _).trans (valuation_derivation_le hγ W (fun l => ?_) y)
      rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_inv₀]
      have h := hl₀ l
      rw [layerSpeed_eq, layerSpeed_eq] at h
      exact (inv_mul_le_iff₀ hpos).2 (by rw [mul_one]; exact h)
  have hWpow (c : L.kernelField k) (hc : W c = 0) (i m : ℕ) :
      (W.toLinearMap ^ m) (γ₀ ^ i * c) =
        (i.descFactorial m : L.kernelField k) * γ₀ ^ (i - m) * c := by
    induction m with
    | zero => rw [pow_zero, Module.End.one_apply, Nat.descFactorial_zero, Nat.cast_one, one_mul,
        Nat.sub_zero]
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      change W (_ * _ * c) = _
      rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_natCast,
        hc, hW1, Nat.descFactorial_succ, Nat.sub_sub]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, mul_one, Nat.cast_mul]
      ring
  set b : ℕ → L.kernelField k := fun i =>
    if h : i < p then ⟨a ⟨i, h⟩, L.kernelField_succ_le k (a ⟨i, h⟩).2⟩ else 0 with hb_def
  have hb (i : ℕ) : W (b i) = 0 := by
    rw [Derivation.smul_apply, (L.mem_kernelField_succ_iff (b i)).1 ?_, smul_zero]
    simp only [hb_def]
    split_ifs
    exacts [(a _).2, zero_mem _]
  have key (n : ℕ) : n ≤ p → ∀ i < n, v (b i) ≤ v (∑ i ∈ Finset.range n, γ₀ ^ i * b i) := by
    induction n with
    | zero => exact fun _ i hi => absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro hn i hi
      have hfact : v (n.factorial : L.kernelField k) = 1 :=
        Monomialization.valuation_natCast_eq_one_of_ne_zero v p fun h =>
          (hp.dvd_factorial.not.2 (by omega)) ((CharP.cast_eq_zero_iff _ p _).1 h)
      have hn' : v (b n) ≤ v (∑ i ∈ Finset.range (n + 1), γ₀ ^ i * b i) := by
        refine Eq.trans_le ?_ (hWc n _)
        rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
          rw [hWpow _ (hb i), Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hi),
            Nat.cast_zero, zero_mul, zero_mul],
          zero_add, hWpow _ (hb n), Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
          map_mul, hfact, one_mul]
      rcases Nat.lt_or_ge i n with hi' | hi'
      · refine (ih (by omega) i hi').trans ?_
        rw [Finset.sum_range_succ] at hn' ⊢
        have ht : v (γ₀ ^ n * b n) = v (b n) := by
          rw [map_mul, map_pow, show v γ₀ = 1 from hγ₀, one_pow, one_mul]
        calc _ = v ((∑ i ∈ Finset.range n, γ₀ ^ i * b i) + γ₀ ^ n * b n - γ₀ ^ n * b n) := by
              rw [add_sub_cancel_right]
          _ ≤ _ := Valuation.map_sub_le v le_rfl (ht.trans_le hn')
      · obtain rfl : i = n := by omega
        exact hn'
  have hS : ((∑ i ∈ Finset.range p, γ₀ ^ i * b i : L.kernelField k) : P) =
      ∑ i, (a i : P) * (γ₀ : P) ^ (i : ℕ) := by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, mul_comm]
    simp [hb_def]
  refine le_antisymm (Valuation.map_sum_le w fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · rw [map_mul, map_pow, hγ₀, one_pow, mul_one]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  · rw [← hS]
    calc w (a i : P) = w (b i : P) := by simp [hb_def]
      _ ≤ _ := key p le_rfl i i.2

end Decomposition

section ChangeOfLayer

variable [Fact p.Prime]

/-- Two derivations that agree on a finite `p`-basis are equal. -/
private theorem derivation_ext_of_isAbsolutePBasis {F M : Type*} [Field F] [CharP F p]
    [AddCommGroup M] [Module F M] {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → F}
    (hτ : IsAbsolutePBasis p τ) {D D' : Derivation ℤ F M} (h : ∀ i, D (τ i) = D' (τ i)) :
    D = D' := by
  rw [← sub_eq_zero]
  set E := D - D'
  have hE (i : ι) : E (τ i) = 0 := by rw [Derivation.coe_sub, Pi.sub_apply, h, sub_self]
  have hmul (a b : F) (ha : E a = 0) (hb : E b = 0) : E (a * b) = 0 := by
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  ext y
  obtain ⟨z, rfl⟩ := hτ.exists_eq_sum_pow_mul_prod 1 y
  rw [map_sum, Derivation.zero_apply]
  refine Finset.sum_eq_zero fun f _ => hmul _ _ ?_ (Finset.prod_induction _ (fun z => E z = 0) hmul
    E.map_one_eq_zero fun i _ => by rw [Derivation.leibniz_pow, hE, smul_zero, smul_zero])
  rw [pow_one, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]

/-- A layer can be changed to any orthonormal `p`-basis of the same kernel field. -/
theorem IsLayer.of_isOrthonormalPBasis {k : ℕ} {γ γ' : Fin (j + 1) → L.kernelField k}
    (h : L.IsLayer k γ) (hγ' : IsOrthonormalPBasis p (w.comap (L.kernelField k).subtype) γ') :
    L.IsLayer k γ' := by
  have : CharP P p := (expChar_prime_iff (R := P) Fact.out).1 inferInstance
  have : CharP (L.kernelField k) p :=
    RingHom.charP (L.kernelField k).subtype Subtype.val_injective p
  set c := L.layerCoord γ with hc
  have hc0 (l : Fin (j + 1)) : constantCoeff (c l) = 0 := by
    rw [hc, layerCoord, map_sub, Y.constantCoeff_tay', constantCoeff_C, sub_self]
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hadd {f g : MvPowerSeries (Fin (j + 1)) P} (hf : IsUnitBounded w f)
      (hg : IsUnitBounded w g) : IsUnitBounded w (f + g) :=
    IsGaussBounded.add (isNonarchimedean_seminormOfValuation w) (fun _ => one_pos) hf hg
  have hinj {f g : MvPowerSeries (Fin (j + 1)) P} (hf : IsUnitBounded w f)
      (hg : IsUnitBounded w g) (he : subst c f = subst c g) : f = g := by
    have hfg : IsUnitBounded w (f - g) := by
      rw [sub_eq_add_neg]
      exact hadd hf (IsGaussBounded.neg hg)
    refine sub_eq_zero.1 (hfg.eq_zero_of_unitNorm_eq_zero ?_)
    rw [← h.unitNorm_subst _ hfg, subst_sub hs, he, sub_self]
    exact le_antisymm (unitNorm_le_of_forall le_rfl fun t => by simp) (unitNorm_nonneg _)
  have hG (y : L.kernelField k) : ∃ g, IsUnitBounded w g ∧ Y.tay' (L.incl k y) = subst c g := by
    obtain ⟨e, -, -, he, -, -, hxe⟩ := Y.exists_tay'_eq_C_mul (L.incl k y)
    have hb : IsUnitBounded w (Y.tay' (L.incl k y)) := by
      rw [hxe]
      exact (isUnitBounded_C _).mul (HasIntegralCoeffs.isUnitBounded he)
    exact (h.isKernel_iff _ hb).1 ((L.mem_kernelField_iff_isKernel _).1 y.2)
  choose G hGb hG using hG
  have hGadd (x y : L.kernelField k) : G (x + y) = G x + G y :=
    hinj (hGb _) (hadd (hGb x) (hGb y)) (by rw [subst_add hs, ← hG, ← hG, ← hG, map_add, map_add])
  have hGmul (x y : L.kernelField k) : G (x * y) = G x * G y :=
    hinj (hGb _) ((hGb x).mul (hGb y)) (by rw [subst_mul hs, ← hG, ← hG, ← hG, map_mul, map_mul])
  have hG0 (y : L.kernelField k) : constantCoeff (G y) = y := by
    rw [← constantCoeff_subst_of_constantCoeff_zero hs hc0, ← hG, Y.constantCoeff_tay']
    rfl
  have hGγ (i : Fin (j + 1)) : G (γ i) = X i + C (γ i : P) :=
    hinj (hGb _) (hadd (Polydisc.isUnitBounded_X i) (isUnitBounded_C _)) (by
      rw [← hG, subst_add hs, subst_X hs, subst_C]
      exact (sub_add_cancel _ _).symm)
  obtain ⟨D, hD⟩ : ∃ D : Fin (j + 1) → Derivation ℤ (L.kernelField k) P,
      ∀ b y, D b y = coeff (Finsupp.single b 1) (G y) :=
    ⟨fun b => Derivation.mk' (AddMonoidHom.mk' (fun y => coeff (Finsupp.single b 1) (G y))
      fun x y => by rw [hGadd, map_add]).toIntLinearMap fun x y => by
        change coeff _ (G (x * y)) = x • coeff _ (G y) + y • coeff _ (G x)
        rw [hGmul, Polydisc.coeff_single_one_mul, hG0, hG0, Subfield.smul_def, Subfield.smul_def,
          smul_eq_mul, smul_eq_mul]
        ring, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Fin (j + 1) → Derivation ℤ (L.kernelField k) (L.kernelField k),
      ∀ a l, E a (γ' l) = Finsupp.single a 1 l :=
    ⟨hγ'.1.1.isRingPBasis.derivationBasis, fun a l => by
      rw [← hγ'.1.1.isRingPBasis.derivationBasis_repr, Module.Basis.repr_self]⟩
  have hDE (b : Fin (j + 1)) (y : L.kernelField k) :
      D b y = ∑ a, D b (γ' a) * (E a y : P) := by
    have hS (z : L.kernelField k) : (∑ a, D b (γ' a) •
        (Algebra.linearMap (L.kernelField k) P).compDer (E a)) z = ∑ a, D b (γ' a) * (E a z : P) := by
      rw [show ∀ F : Fin (j + 1) → Derivation ℤ (L.kernelField k) P, ⇑(∑ a, F a) = ∑ a, ⇑(F a)
        from fun F => map_sum (FunLike.coeAddMonoidHom _ _ _) F _, Finset.sum_apply]
      rfl
    have hDD := derivation_ext_of_isAbsolutePBasis hγ'.1.1 (D := D b)
      (D' := ∑ a, D b (γ' a) • (Algebra.linearMap (L.kernelField k) P).compDer (E a)) fun l => by
        rw [hS, Finset.sum_eq_single l (fun a _ ha => by rw [hE, Finsupp.single_eq_of_ne' ha,
          ZeroMemClass.coe_zero, mul_zero]) (by simp), hE, Finsupp.single_eq_same,
          OneMemClass.coe_one, mul_one]
    exact (DFunLike.congr_fun hDD y).trans (hS y)
  obtain ⟨V, hVdef⟩ : ∃ V : Fin (j + 1) → MvPowerSeries (Fin (j + 1)) P,
      ∀ a, V a = G (γ' a) - C (γ' a : P) := ⟨_, fun _ => rfl⟩
  have hγ'1 (a : Fin (j + 1)) : w (γ' a : P) = 1 := hγ'.2 a
  have hV0 (a : Fin (j + 1)) : constantCoeff (V a) = 0 := by
    rw [hVdef, map_sub, hG0, constantCoeff_C, sub_self]
  have hVs : HasSubst V := hasSubst_of_constantCoeff_zero hV0
  have hVi (a : Fin (j + 1)) : HasIntegralCoeffs w (V a) := by
    rw [hVdef]
    refine HasIntegralCoeffs.sub ((hGb _).hasIntegralCoeffs ?_) (hasIntegralCoeffs_C (hγ'1 a).le)
    obtain ⟨e, -, -, he, -, -, hxe⟩ := Y.exists_tay'_eq_C_mul (L.incl k (γ' a))
    rw [← h.unitNorm_subst _ (hGb _), ← hG, hxe]
    exact ((hasIntegralCoeffs_C (hγ'1 a).le).mul he).unitNorm_le_one
  set A : Matrix (Fin (j + 1)) (Fin (j + 1)) P :=
    Matrix.of fun a b => coeff (Finsupp.single b 1) (V a) with hA
  set N : Matrix (Fin (j + 1)) (Fin (j + 1)) P := Matrix.of fun a i => (E a (γ i) : P) with hN
  have hAN : A.transpose * N = 1 := by
    ext b i
    have hb := hDE b (γ i)
    simp only [hD, hGγ, map_add, coeff_C, coeff_X, Finsupp.single_eq_zero, one_ne_zero, ↓reduceIte,
      add_zero, Finsupp.single_left_inj one_ne_zero] at hb
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hA, hN, hVdef,
      Matrix.of_apply, map_sub, coeff_C, Finsupp.single_eq_zero, one_ne_zero, ↓reduceIte, sub_zero]
    exact hb.symm
  have hdet : w A.det = 1 := by
    have h1 := congrArg (fun M => w M.det) hAN
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, map_mul, map_one] at h1
    refine le_antisymm (Polydisc.valuation_det_le_one w A fun a b => hVi a _) ?_
    rw [← h1]
    refine mul_le_of_le_one_right' (Polydisc.valuation_det_le_one w N fun a i => ?_)
    refine (valuation_derivation_le hγ' (E a) (fun l => ?_) (γ i)).trans
      (h.isOrthonormalPBasis.2 i).le
    rw [hE, Finsupp.single_apply]
    split_ifs <;> simp
  have hV : IsUnitPolydiscAutomorphism w V :=
    ⟨fun a u => hVi a u, fun a => by rw [hV0, map_zero]; exact zero_lt_one, hdet⟩
  obtain ⟨Vi, hVii, hVi0, -, hVVi⟩ := hV.exists_inverse hV0
  have hc' : L.layerCoord γ' = fun a => subst c (V a) := funext fun a => by
    rw [hVdef, subst_sub hs, subst_C, ← hG]
    rfl
  refine ⟨hγ', fun g hg => ?_, fun f hf => ?_⟩
  · have hVg := unitNorm_subst_le (fun m => ⟨hVi m, hV0 m⟩) hg
    rw [hc', ← subst_comp_subst_apply hVs hs, h.unitNorm_subst _ hVg.1,
      unitNorm_subst_of_isUnitPolydiscAutomorphism hV hV0 hg]
  rw [h.isKernel_iff f hf, hc']
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨subst Vi g, (unitNorm_subst_le (fun m => ⟨hVii m, hVi0 m⟩) hg).1, ?_⟩
    rw [← subst_comp_subst_apply hVs hs,
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hVi0) hVs]
    simp only [hVVi]
    rw [subst_X_self]
  · rintro ⟨g, hg, rfl⟩
    exact ⟨subst V g, (unitNorm_subst_le (fun m => ⟨hVi m, hV0 m⟩) hg).1,
      (subst_comp_subst_apply hVs hs g).symm⟩

end ChangeOfLayer

end LineFlow

end Model

end Singularity
