/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.HasseKernelChain

/-!
# The kernel layers of an iterative Hasse-Schmidt map

This file is part of item F36 of the plan for the proof of Statement F (issue #1434), the generic form of the kernel layers of item A3 (rule R1a of the W10 paper, §7 of the A0 spike).
Let `θ = ∑_m θ_m T^m` be a Hasse-Schmidt map of `P⟦X_1, ..., X_d⟧` over a field `P` of characteristic `p`.
The layer setting asks that `θ` fixes the constants, is iterative, and lowers the order of a series by at most `m` under `θ_m`.
On the kernel of level `k` the map `D = θ_{p^k}` is a derivation with `D^p = 0`, it satisfies the chain rule, and one layer passes from coordinates of the kernel of level `k` to coordinates of the kernel of level `k + 1`.
The proofs are those of item A3 with the flow map replaced by `θ`; they use only the three properties of the layer setting.
The layer setting and the kernels are in `Singularity/Flows/Proof/Wound/HasseKernelSetting.lean`, the chain rule and the projection in `Singularity/Flows/Proof/Wound/HasseKernelChain.lean`, and the facts on the closed unit polydisc in `Singularity/Flows/Proof/Wound/HasseKernelSubst.lean`. This file proves one layer of the kernel coordinates.

## Main results

* `Singularity.Polydisc.HasIntegralCoeffs.sum`: a finite sum of series with integral coefficients has integral coefficients.
* `Singularity.HasseSchmidtMap.IsLayerSetting.exists_layer_succ`: coordinates `c_0^p, F_1, ..., F_r` of the kernel of level `k + 1` from coordinates `c_0, ..., c_r` of the kernel of level `k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

section Integral

/-- A finite sum of series with integral coefficients has integral coefficients. -/
theorem HasIntegralCoeffs.sum {σ ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ P}
    (hf : ∀ i ∈ s, HasIntegralCoeffs w (f i)) : HasIntegralCoeffs w (∑ i ∈ s, f i) :=
  Finset.sum_induction f (HasIntegralCoeffs w) (fun _ _ => HasIntegralCoeffs.add)
    (fun u => by simp) hf

/-- An integer has valuation at most `1`. -/
private theorem valuation_natCast_le_one' (m : ℕ) : w (m : P) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih w.map_one.le)

/-- In characteristic `p`, the inverse of `i!` for `i < p` has valuation at most `1`: it is a
power of `i!`. -/
private theorem valuation_inv_factorial_le_one [Fact p.Prime] [CharP P p] {i : ℕ} (hi : i < p) :
    w ((i.factorial : P)⁻¹) ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hne : ((i.factorial : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  have hpow := congrArg (ZMod.castHom (dvd_refl p) P) (ZMod.pow_card_sub_one_eq_one hne)
  rw [map_pow, map_natCast, map_one] at hpow
  obtain ⟨q, hq⟩ : ∃ q, p - 1 = q + 1 := ⟨p - 2, by have := hp.two_le; omega⟩
  rw [hq, pow_succ'] at hpow
  rw [inv_eq_of_mul_eq_one_right hpow, map_pow]
  exact pow_le_one₀ zero_le (valuation_natCast_le_one' _)

/-- A partial derivative has coefficients of valuation at most those of the series. -/
private theorem valuation_coeff_pderiv_le_series {σ : Type*} (G : MvPowerSeries σ P) (l : σ)
    (u : σ →₀ ℕ) : w (coeff u (pderiv l G)) ≤ w (coeff (u + Finsupp.single l 1) G) := by
  rw [coeff_pderiv, map_mul]
  exact mul_le_of_le_one_right zero_le
    ((w.map_add _ _).trans (max_le (valuation_natCast_le_one' _) w.map_one.le))

end Integral

end Polydisc

namespace HasseSchmidtMap

variable {P : Type*} [Field P] {d : ℕ} {p : ℕ}

namespace IsLayerSetting

variable {θ : HasseSchmidtMap (MvPowerSeries (Fin d) P)} (hθ : θ.IsLayerSetting)
include hθ

section Layer

open Polydisc

variable {w : Valuation P ℝ≥0}

/-- **One layer of the kernel coordinates.** Let `c_0, ..., c_r` be coordinates of the kernel of
level `k`: integral series with constant terms `0` such that `G ↦ G(c)` keeps the sup norm of
bounded series and the bounded series of the kernel are the `G(c)` with `G` bounded. Let
`θ_(p^k)(c_0) = λ e` with `λ ≠ 0` and `e e' = 1` for an integral `e'`, and let the coefficients of
every `θ_(p^k)(c_l)` have valuation at most that of `λ`. Then `c_0^p, F_1, ..., F_r` are coordinates
of the kernel of level `k + 1`, where `F_l` is the projection of `c_l` for `y = c_0` and
`E = λ⁻¹ e' θ_(p^k)`. -/
theorem exists_layer_succ [ExpChar P p] [Fact p.Prime] {k r : ℕ}
    (c : Fin (r + 1) → MvPowerSeries (Fin d) P) (hc0 : ∀ l, constantCoeff (c l) = 0)
    (hc1 : ∀ l u, w (MvPowerSeries.coeff u (c l)) ≤ 1)
    (hiso : ∀ g, IsUnitBounded w g → unitNorm w (subst c g) = unitNorm w g)
    (hker : ∀ f, IsUnitBounded w f → (θ.IsKernel p k f ↔ ∃ g, IsUnitBounded w g ∧ f = subst c g))
    {lam : P} (hlam : lam ≠ 0) {e e' : MvPowerSeries (Fin d) P}
    (he' : ∀ u, w (MvPowerSeries.coeff u e') ≤ 1) (hee : e * e' = 1)
    (hD0 : θ.coeff (p ^ k) (c 0) = C lam * e)
    (hDl : ∀ l u, w (MvPowerSeries.coeff u (θ.coeff (p ^ k) (c l))) ≤ w lam) :
    ∃ F : Fin r → MvPowerSeries (Fin d) P,
      F = (fun l => θ.layerProj p k (c 0) (C lam⁻¹ * e') (c l.succ)) ∧
      (∀ l, constantCoeff (F l) = 0) ∧ (∀ l u, w (MvPowerSeries.coeff u (F l)) ≤ 1) ∧
      (∀ g, IsUnitBounded w g → unitNorm w (subst (Fin.cons (c 0 ^ p) F) g) = unitNorm w g) ∧
      ∀ f, IsUnitBounded w f →
        (θ.IsKernel p (k + 1) f ↔ ∃ g, IsUnitBounded w g ∧ f = subst (Fin.cons (c 0 ^ p) F) g) := by
  have hp : p.Prime := Fact.out
  have : CharP P p := (expChar_prime_iff (R := P) hp).1 inferInstance
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hck (l) : θ.IsKernel p k (c l) := (hker _ (HasIntegralCoeffs.isUnitBounded (hc1 l))).2
    ⟨X l, (hasIntegralCoeffs_X w l).isUnitBounded, (subst_X hs l).symm⟩
  -- The operator `E = g θ_(p^k)` with `g = λ⁻¹ e'`, so that `E c_0 = 1`.
  obtain ⟨g, hg⟩ : ∃ g, g = C lam⁻¹ * e' := ⟨_, rfl⟩
  rw [← hg]
  have hunit : C lam * e * g = 1 := by
    rw [hg, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hlam, map_one, one_mul, hee]
  have hgy : g * θ.coeff (p ^ k) (c 0) = 1 := by rw [hD0, mul_comm, hunit]
  have hgk : θ.IsKernel p k g := IsKernel.of_mul_eq_one (by
    rw [← hD0]
    exact hθ.mem_kernelSubalgebra.1 (hθ.coeff_pow_mem (hθ.mem_kernelSubalgebra.2 (hck 0))))
    hunit
  -- Integral series of `B_k` are the `G(c)` with `G` integral, and `E` keeps them integral.
  have hpre (f) (hf : HasIntegralCoeffs w f) (hfk : θ.IsKernel p k f) :
      ∃ G, HasIntegralCoeffs w G ∧ f = subst c G := by
    obtain ⟨G, hG, rfl⟩ := (hker f hf.isUnitBounded).1 hfk
    exact ⟨G, hG.hasIntegralCoeffs ((hiso G hG).symm.trans_le hf.unitNorm_le_one), rfl⟩
  have hsubI (G : MvPowerSeries (Fin (r + 1)) P) (hG : HasIntegralCoeffs w G) :
      HasIntegralCoeffs w (subst c G) := by
    obtain ⟨hb, hle⟩ := unitNorm_subst_le (fun m => ⟨hc1 m, hc0 m⟩) hG.isUnitBounded
    exact hb.hasIntegralCoeffs (hle.trans hG.unitNorm_le_one)
  have hE (f) (hf : HasIntegralCoeffs w f) (hfk : θ.IsKernel p k f) :
      HasIntegralCoeffs w (θ.layerOp p k g f) := by
    obtain ⟨G, hG, rfl⟩ := hpre f hf hfk
    rw [layerOp, hθ.coeff_pow_subst hc0 hck, Finset.mul_sum]
    refine HasIntegralCoeffs.sum _ fun l _ => ?_
    rw [mul_left_comm, hg, mul_right_comm (C lam⁻¹)]
    refine (hsubI _ fun u => (valuation_coeff_pderiv_le_series G l u).trans (hG _)).mul
      (HasIntegralCoeffs.mul (fun u => ?_) he')
    rw [coeff_C_mul, map_mul]
    calc w lam⁻¹ * w (MvPowerSeries.coeff u (θ.coeff (p ^ k) (c l))) ≤ w lam⁻¹ * w lam :=
          mul_le_mul_of_nonneg_left (hDl l u) zero_le
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hlam, map_one]
  have hit (f) (hf : HasIntegralCoeffs w f) (hfk : θ.IsKernel p k f) (i : ℕ) :
      HasIntegralCoeffs w ((θ.layerOp p k g)^[i] f) := by
    induction i with
    | zero => exact hf
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hE _ ih (hθ.isKernel_layerOp_iterate hgk hfk i)
  have hHex (l : Fin r) (i : ℕ) : ∃ G, HasIntegralCoeffs w G ∧
      (θ.layerOp p k g)^[i] (c l.succ) = subst c G ∧ (i = 0 → G = X l.succ) := by
    rcases i with _ | i
    · exact ⟨X l.succ, hasIntegralCoeffs_X w _, (subst_X hs _).symm, fun _ => rfl⟩
    · obtain ⟨G, hG, hGe⟩ := hpre _ (hit _ (hc1 l.succ) (hck l.succ) (i + 1))
        (hθ.isKernel_layerOp_iterate hgk (hck l.succ) (i + 1))
      exact ⟨G, hG, hGe, fun h => absurd h (Nat.succ_ne_zero i)⟩
  choose H hHI hHc hH0 using hHex
  -- The series `Φ_l = Σ_(i<p) (-X_0)^i H_(l,i) / i!` with `Φ_l(c) = F_l`.
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin r → MvPowerSeries (Fin (r + 1)) P,
      ∀ l, Φ l = ∑ i ∈ Finset.range p, ((i.factorial : P)⁻¹) • ((-X 0) ^ i * H l i) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin r → MvPowerSeries (Fin d) P,
      F = fun l => θ.layerProj p k (c 0) g (c l.succ) := ⟨_, rfl⟩
  have hFl (l) : F l = θ.layerProj p k (c 0) g (c l.succ) := by rw [hF]
  have hsubΦ (l) : subst c (Φ l) = F l := by
    rw [hΦ, hFl, layerProj, ← coe_substAlgHom hs, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_mul, map_pow, map_neg, coe_substAlgHom, subst_X hs, hHc l i]
  have hXn : HasIntegralCoeffs w (-X 0 : MvPowerSeries (Fin (r + 1)) P) := fun u => by
    rw [map_neg, Valuation.map_neg]
    exact hasIntegralCoeffs_X w 0 u
  have hΦI (l) : HasIntegralCoeffs w (Φ l) := by
    rw [hΦ]
    refine HasIntegralCoeffs.sum _ fun i hi => ?_
    rw [smul_eq_C_mul]
    exact (hasIntegralCoeffs_C (valuation_inv_factorial_le_one (Finset.mem_range.1 hi))).mul
      ((hXn.pow i).mul (hHI l i))
  have hΦ0 (l) : constantCoeff (Φ l) = 0 := by
    rw [hΦ, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases i with _ | i
    · simp [hH0 l 0 rfl]
    · simp [smul_eq_C_mul]
  have hlin (l) (b : Fin (r + 1)) (hb : b ≠ 0) :
      MvPowerSeries.coeff (Finsupp.single b 1) (Φ l) = if b = l.succ then 1 else 0 := by
    rw [hΦ, map_sum, Finset.sum_eq_single 0 (fun i _ hi => ?_)
      (fun h => absurd (Finset.mem_range.2 hp.pos) h)]
    · rw [hH0 l 0 rfl, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        coeff_X]
      simp only [Finsupp.single_left_inj one_ne_zero]
    · have hX : (X 0 : MvPowerSeries (Fin (r + 1)) P) ∣ (-X 0) ^ i * H l i :=
        (dvd_pow (dvd_neg.2 dvd_rfl) hi).mul_right _
      rw [map_smul, X_dvd_iff.1 hX _ (by simp [hb]), smul_zero]
  -- `Ψ = (X_0, Φ)` is an automorphism of the closed unit polydisc, and `G(Ψ)(c) = G(c')` for
  -- `c' = (c_0, F)`.
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : Fin (r + 1) → MvPowerSeries (Fin (r + 1)) P, Ψ = Fin.cons (X 0) Φ :=
    ⟨_, rfl⟩
  have hΨ : IsUnitPolydiscAutomorphism w Ψ := by
    rw [hΨdef]
    exact isUnitPolydiscAutomorphism_cons_X_zero hΦI hΦ0 hlin
  have hΨ0 (m) : constantCoeff (Ψ m) = 0 := by
    rw [hΨdef]
    refine Fin.cases ?_ (fun l => ?_) m
    · simp
    · simpa using hΦ0 l
  obtain ⟨c', hc'⟩ : ∃ c' : Fin (r + 1) → MvPowerSeries (Fin d) P, c' = Fin.cons (c 0) F :=
    ⟨_, rfl⟩
  have hc'0 : c' 0 = c 0 := by rw [hc', Fin.cons_zero]
  have hc's (l : Fin r) : c' l.succ = F l := by rw [hc', Fin.cons_succ]
  have hcomp (G : MvPowerSeries (Fin (r + 1)) P) : subst c (subst Ψ G) = subst c' G := by
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΨ0) hs]
    congr 1
    funext m
    refine Fin.cases ?_ (fun l => ?_) m
    · rw [hΨdef, Fin.cons_zero, subst_X hs, hc'0]
    · rw [hΨdef, Fin.cons_succ, hsubΦ, hc's]
  have hsubΨ (G : MvPowerSeries (Fin (r + 1)) P) (hG : IsUnitBounded w G) :
      IsUnitBounded w (subst Ψ G) := (unitNorm_subst_le (fun m => ⟨hΨ.1 m, hΨ0 m⟩) hG).1
  have hiso' (G) (hG : IsUnitBounded w G) : unitNorm w (subst c' G) = unitNorm w G := by
    rw [← hcomp, hiso _ (hsubΨ G hG), unitNorm_subst_of_isUnitPolydiscAutomorphism hΨ hΨ0 hG]
  obtain ⟨d, hdI, hd0, -, hΨd⟩ := hΨ.exists_inverse hΨ0
  have hker' (f) (hf : IsUnitBounded w f) :
      θ.IsKernel p k f ↔ ∃ G, IsUnitBounded w G ∧ f = subst c' G := by
    rw [hker f hf]
    constructor
    · rintro ⟨G, hG, rfl⟩
      refine ⟨subst d G, (unitNorm_subst_le (fun m => ⟨hdI m, hd0 m⟩) hG).1, ?_⟩
      rw [← hcomp, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hd0)
        (hasSubst_of_constantCoeff_zero hΨ0)]
      simp only [hΨd, subst_X_self]
    · rintro ⟨G, hG, rfl⟩
      exact ⟨subst Ψ G, hsubΨ G hG, (hcomp G).symm⟩
  -- The chain rule for `c'`: `θ_(p^k)(G(c')) = (∂_0 G)(c') λ e`, since `θ_(p^k)` kills `F`.
  have hc0' (m) : constantCoeff (c' m) = 0 := by
    refine Fin.cases ?_ (fun l => ?_) m
    · rw [hc'0, hc0]
    · rw [hc's, hFl, θ.constantCoeff_layerProj p k (hc0 0), hc0]
  have hck' (m) : θ.IsKernel p k (c' m) := by
    refine Fin.cases ?_ (fun l => ?_) m
    · rw [hc'0]
      exact hck 0
    · rw [hc's, hFl]
      exact hθ.isKernel_layerProj (hck 0) hgk (hck l.succ)
  have hD' (G : MvPowerSeries (Fin (r + 1)) P) :
      θ.coeff (p ^ k) (subst c' G) = subst c' (pderiv 0 G) * (C lam * e) := by
    rw [hθ.coeff_pow_subst hc0' hck', Fin.sum_univ_succ, hc'0, hD0,
      Finset.sum_eq_zero fun l _ => ?_, add_zero]
    rw [hc's, hFl, hθ.coeff_layerProj (hck 0) hgk (hck l.succ) hgy, mul_zero]
  have hpow (G : MvPowerSeries (Fin (r + 1)) P) :
      subst (Fin.cons (c 0 ^ p) F) G = subst c' (subst (powSubst P p 0) G) := by
    rw [subst_subst_powSubst_zero hc0' hp.ne_zero, hc'0]
    simp only [hc's]
  refine ⟨F, hF, fun l => ?_, fun l => ?_, fun G hG => ?_, fun f hf => ?_⟩
  · rw [← hc's, hc0']
  · rw [← hsubΦ l]
    exact hsubI _ (hΦI l)
  · obtain ⟨hb, hn⟩ := unitNorm_subst_powSubst hp.ne_zero 0 hG
    rw [hpow, hiso' _ hb, hn]
  · rw [hθ.isKernel_succ_iff, hker' f hf]
    constructor
    · rintro ⟨⟨G, hG, rfl⟩, h0⟩
      rw [hD', mul_eq_zero, or_iff_left (left_ne_zero_of_mul_eq_one hunit)] at h0
      have hpb : IsUnitBounded w (pderiv 0 G) := isUnitBounded_of_forall fun u =>
        (NNReal.coe_le_coe.2 (valuation_coeff_pderiv_le_series G 0 u)).trans (hG.coeff_le _)
      have hz : pderiv 0 G = 0 := by
        refine hpb.eq_zero_of_unitNorm_eq_zero (le_antisymm ?_ (unitNorm_nonneg _))
        rw [← hiso' _ hpb, h0]
        exact unitNorm_le_of_forall le_rfl fun t => by simp
      refine ⟨residuePart p 0 0 G, isUnitBounded_of_forall (M := unitNorm w G) fun u => ?_, ?_⟩
      · rw [coeff_residuePart]
        exact hG.coeff_le _
      · rw [hpow, ← eq_subst_powSubst_of_pderiv_eq_zero hp.ne_zero 0 hz]
    · rintro ⟨G, hG, rfl⟩
      rw [hpow]
      refine ⟨⟨_, (unitNorm_subst_powSubst hp.ne_zero 0 hG).1, rfl⟩, ?_⟩
      rw [hD', pderiv_subst_powSubst hp.ne_zero, ← coe_substAlgHom
        (hasSubst_of_constantCoeff_zero hc0'), map_zero, zero_mul]

end Layer

end IsLayerSetting

end HasseSchmidtMap

end Singularity
