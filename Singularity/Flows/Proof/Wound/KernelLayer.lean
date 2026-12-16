/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DerivationPowChar
import Singularity.Flows.Proof.Level.Isometric.ArtinSchreierDivision
import Singularity.Flows.Proof.Wound.FlowKernel

/-!
# One layer of the kernel coordinates of a line flow

This file is part of item A3 of the plan for the proof of Statement F (issue #1434), the kernel coordinates of a line flow.
One layer passes from coordinates `c_0, ..., c_r` of the kernel `B_k` of the flow to coordinates `c_0^p, F_1, ..., F_r` of `B_(k+1)`.
This file gives the facts about series on the closed unit polydisc that the step uses, the chain rule for `θ_(p^k)` and the projection to the kernel of level `k + 1`.

For `p ≠ 0` let `powSubst P p a` be the substitution `X_a ↦ X_a^p` that keeps the other variables.
In characteristic `p` the partial derivative `∂_a` kills every series `H(X_a^p)`, and conversely every series `G` with `∂_a G = 0` is `H(X_a^p)` for the residue part `H` of `G` of residue `0`.
The coefficients of `H(X_a^p)` are those of `H`, placed at the exponents with `p ∣ d_a`, so the substitution keeps the sup norm of a bounded series on the closed unit polydisc.
Substituting `c` after `X_0 ↦ X_0^p` is substituting `(c_0^p, c_1, ..., c_r)`.

A family `(X_0, Φ_1, ..., Φ_r)` with integral coefficients and constant terms `0`, whose linear part sends `X_l` to `X_l` plus a multiple of `X_0`, is an automorphism of the closed unit polydisc: the matrix of its linear part is lower triangular with `1` on the diagonal.

On the kernel `B_k` of level `k`, `θ_(p^k)` satisfies the chain rule `θ_(p^k)(G(c)) = Σ_l (∂_l G)(c) θ_(p^k)(c_l)` for series `c_l` in `B_k` with constant terms `0`.
For `g` and `y` in `B_k` with `g θ_(p^k)(y) = 1`, put `E = g θ_(p^k)`. The projection `Σ_(i<p) (-y)^i E^i f / i!` of a series `f` in `B_k` lies in `B_k` and is killed by `θ_(p^k)`, since `E` is a derivation with `E y = 1` and `E^p = 0`.

One layer: let `c_0, ..., c_r` be coordinates of `B_k` and `θ_(p^k)(c_0) = λ e` with `e` a unit, and take `y = c_0` and `g = (λ e)⁻¹`.
Each `E^i c_l` is `H_(l,i)(c)` for an integral `H_(l,i)`, so the projection `F_l` of `c_l` is `Φ_l(c)` for `Φ_l = Σ_(i<p) (-X_0)^i H_(l,i) / i!`.
The family `(X_0, Φ)` is an automorphism of the closed unit polydisc, so `c_0, F_1, ..., F_r` are again coordinates of `B_k`, and the chain rule reads `θ_(p^k)(G(c_0, F)) = (∂_0 G)(c_0, F) λ e`.
Hence `G(c_0, F)` lies in `B_(k+1)` exactly when `∂_0 G = 0`, that is when `G = H(X_0^p)`, and `c_0^p, F_1, ..., F_r` are coordinates of `B_(k+1)`.

## Main results

* `Singularity.Polydisc.pderiv_subst_powSubst`: `∂_a H(X_a^p) = 0` in characteristic `p`.
* `Singularity.Polydisc.eq_subst_powSubst_of_pderiv_eq_zero`: a series with `∂_a G = 0` is `H(X_a^p)` with `H` its residue part of residue `0`.
* `Singularity.Polydisc.unitNorm_subst_powSubst`: `H(X_a^p)` is bounded with the sup norm of `H`.
* `Singularity.Polydisc.subst_subst_powSubst_zero`: `(H(X_0^p))(c) = H(c_0^p, c_1, ..., c_r)`.
* `Singularity.Polydisc.isUnitPolydiscAutomorphism_cons_X_zero`: the family `(X_0, Φ)` is an automorphism of the closed unit polydisc.
* `Singularity.Model.LineFlow.flowMap_coeff_subst`: the chain rule for `θ_(p^k)` on the kernel of level `k`.
* `Singularity.Model.LineFlow.layerProj`: the projection `Σ_(i<p) (-y)^i E^i f / i!`.
* `Singularity.Model.LineFlow.flowMap_coeff_layerProj`: `θ_(p^k)` kills the projection.
* `Singularity.Model.LineFlow.exists_layer_succ`: coordinates `c_0^p, F_1, ..., F_r` of `B_(k+1)` from coordinates `c_0, ..., c_r` of `B_k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

section PowSubst

/-- In characteristic `p`, the partial derivative `∂_a` kills every series `H(X_a^p)`. -/
theorem pderiv_subst_powSubst [CharP P p] (hp : p ≠ 0) (a : Fin j) (H : MvPowerSeries (Fin j) P) :
    pderiv a (subst (powSubst P p a) H) = 0 := by
  ext d
  rw [coeff_pderiv, coeff_subst_powSubst hp, map_zero]
  split_ifs with h
  · have h' := (CharP.cast_eq_zero_iff P p _).2 h
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one] at h'
    rw [h', mul_zero]
  · rw [zero_mul]

/-- In characteristic `p`, a series `G` with `∂_a G = 0` is `H(X_a^p)` for its residue part `H`
of residue `0`. -/
theorem eq_subst_powSubst_of_pderiv_eq_zero [CharP P p] (hp : p ≠ 0) (a : Fin j)
    {G : MvPowerSeries (Fin j) P} (hG : pderiv a G = 0) :
    G = subst (powSubst P p a) (residuePart p a 0 G) := by
  ext d
  rw [coeff_subst_powSubst hp, coeff_residuePart]
  split_ifs with h
  · have hd : Finsupp.update (Finsupp.update d a (d a / p)) a
        (p * Finsupp.update d a (d a / p) a + 0) = d := by
      ext t
      by_cases ht : t = a
      · subst ht
        simp [Nat.mul_div_cancel' h]
      · simp [Finsupp.update_apply, ht]
    rw [hd]
  · have hd : d a ≠ 0 := fun h0 => h (h0 ▸ dvd_zero p)
    have hle : Finsupp.single a 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hd)
    have h1 := congrArg (coeff (d - Finsupp.single a 1)) hG
    rw [coeff_pderiv, map_zero, tsub_add_cancel_of_le hle] at h1
    have h2 : (((d - Finsupp.single a 1 : Fin j →₀ ℕ) a : ℕ) : P) + 1 ≠ 0 := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hd)]
      rwa [Ne, CharP.cast_eq_zero_iff P p]
    exact (mul_eq_zero.1 h1).resolve_right h2

/-- The series `H(X_a^p)` is bounded on the closed unit polydisc, with the sup norm of `H`. -/
theorem unitNorm_subst_powSubst (hp : p ≠ 0) (a : Fin j) {H : MvPowerSeries (Fin j) P}
    (hH : IsUnitBounded w H) :
    IsUnitBounded w (subst (powSubst P p a) H) ∧
      unitNorm w (subst (powSubst P p a) H) = unitNorm w H := by
  have hle : ∀ d, (w (coeff d (subst (powSubst P p a) H)) : ℝ) ≤ unitNorm w H := fun d => by
    rw [coeff_subst_powSubst hp]
    split_ifs
    · exact hH.coeff_le _
    · rw [map_zero, NNReal.coe_zero]
      exact unitNorm_nonneg _
  have hb : IsUnitBounded w (subst (powSubst P p a) H) := isUnitBounded_of_forall hle
  refine ⟨hb, le_antisymm (unitNorm_le_of_forall (unitNorm_nonneg _) hle)
    (unitNorm_le_of_forall (unitNorm_nonneg _) fun t => ?_)⟩
  have ht : Finsupp.update (Finsupp.update t a (p * t a)) a
      (Finsupp.update t a (p * t a) a / p) = t := by
    ext s
    by_cases hs : s = a
    · subst hs
      simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
    · simp [Finsupp.update_apply, hs]
  have h := hb.coeff_le (Finsupp.update t a (p * t a))
  rwa [coeff_subst_powSubst hp, ite_eq_left (by simp), ht] at h

/-- Substituting `c` after `X_0 ↦ X_0^p` is substituting `(c_0^p, c_1, ..., c_r)`. -/
theorem subst_subst_powSubst_zero {τ : Type*} {r : ℕ} {c : Fin (r + 1) → MvPowerSeries τ P}
    (hc : ∀ l, constantCoeff (c l) = 0) (hp : p ≠ 0) (H : MvPowerSeries (Fin (r + 1)) P) :
    subst c (subst (powSubst P p 0) H) = subst (Fin.cons (c 0 ^ p) fun l => c l.succ) H := by
  have hs : HasSubst (powSubst P p (0 : Fin (r + 1))) :=
    hasSubst_of_constantCoeff_zero fun m => by
      simp only [powSubst, map_pow, constantCoeff_X]
      exact zero_pow (by split_ifs <;> simp [hp])
  have hc' := hasSubst_of_constantCoeff_zero hc
  rw [subst_comp_subst_apply hs hc']
  congr 1
  funext m
  refine Fin.cases ?_ (fun l => ?_) m
  · simp only [powSubst, ite_true, subst_pow hc', subst_X hc', Fin.cons_zero]
  · simp only [powSubst, ite_eq_right (Fin.succ_ne_zero l), pow_one, subst_X hc', Fin.cons_succ]

end PowSubst

section Automorphism

/-- The family `(X_0, Φ_1, ..., Φ_r)` is an automorphism of the closed unit polydisc when the `Φ_l`
have integral coefficients and constant terms `0` and the linear part of `Φ_l` is `X_l` plus a
multiple of `X_0`: the matrix of the linear part is lower triangular with `1` on the diagonal. -/
theorem isUnitPolydiscAutomorphism_cons_X_zero {r : ℕ}
    {Φ : Fin r → MvPowerSeries (Fin (r + 1)) P} (hΦ : ∀ l u, w (coeff u (Φ l)) ≤ 1)
    (hΦ0 : ∀ l, constantCoeff (Φ l) = 0)
    (hlin : ∀ l (b : Fin (r + 1)), b ≠ 0 →
      coeff (Finsupp.single b 1) (Φ l) = if b = l.succ then 1 else 0) :
    IsUnitPolydiscAutomorphism w
      (Fin.cons (X 0) Φ : Fin (r + 1) → MvPowerSeries (Fin (r + 1)) P) := by
  have hX : ∀ b : Fin (r + 1), coeff (Finsupp.single b 1) (X 0 : MvPowerSeries (Fin (r + 1)) P) =
      if b = 0 then 1 else 0 := fun b => by
    rw [coeff_X]
    by_cases hb : b = 0
    · rw [ite_eq_left (by rw [hb]), ite_eq_left hb]
    · rw [ite_eq_right fun h => hb (Finsupp.single_left_injective one_ne_zero h), ite_eq_right hb]
  refine ⟨fun a u => ?_, fun a => ?_, ?_⟩
  · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨l, rfl⟩
    · rw [Fin.cons_zero, coeff_X]
      split_ifs <;> simp
    · rw [Fin.cons_succ]
      exact hΦ l u
  · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨l, rfl⟩
    · simp
    · simp [hΦ0 l]
  · rw [Matrix.det_of_isLowerTriangular _ fun a b hab => ?_]
    · rw [Finset.prod_eq_one fun a _ => ?_, map_one]
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨l, rfl⟩
      · simp [hX]
      · simp [hlin l l.succ (Fin.succ_ne_zero l)]
    · rw [OrderDual.toDual_lt_toDual] at hab
      have hb : b ≠ 0 := fun h => by
        rw [h] at hab
        exact Fin.not_lt_zero a hab
      simp only [Matrix.of_apply]
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨l, rfl⟩
      · rw [Fin.cons_zero, hX, ite_eq_right hb]
      · rw [Fin.cons_succ, hlin l b hb, ite_eq_right]
        rintro rfl
        exact lt_irrefl _ hab

end Automorphism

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

section Taylor

variable {R S : Type*} [Field R] [CommRing S] [Algebra R S] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Let `E^p = 0` and `E y = 1`. Then `E` kills `Σ_(i<p) (-y)^i E^i f / i!`. -/
theorem derivation_apply_sum_neg_pow_mul_eq_zero (E : Derivation R S S) (hE : E.toLinearMap ^ p = 0)
    {y : S} (hy : E y = 1) (f : S) :
    E (∑ i ∈ Finset.range p, ((i.factorial : R)⁻¹) • ((-y) ^ i * (E.toLinearMap ^ i) f)) = 0 := by
  have hp : p.Prime := Fact.out
  set a : ℕ → S := fun i => (i.factorial : R)⁻¹ • ((-y) ^ i * (E.toLinearMap ^ (i + 1)) f) with ha
  have hpow (i : ℕ) : (E.toLinearMap ^ (i + 1)) f = E ((E.toLinearMap ^ i) f) := by
    rw [pow_succ', Module.End.mul_apply]
    rfl
  have hstep (i : ℕ) (hi : i + 1 < p) :
      E (((i + 1).factorial : R)⁻¹ • ((-y) ^ (i + 1) * (E.toLinearMap ^ (i + 1)) f)) =
        a (i + 1) - a i := by
    have hne : ((i + 1 : ℕ) : R) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff R p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) hi
    have hfac : algebraMap R S ((i + 1).factorial : R)⁻¹ * ((i + 1 : ℕ) : S) =
        algebraMap R S (i.factorial : R)⁻¹ := by
      rw [← map_natCast (algebraMap R S), ← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv,
        mul_comm _ ((i + 1 : ℕ) : R), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [Algebra.smul_def, E.leibniz, E.map_algebraMap, smul_zero, add_zero, E.leibniz,
      E.leibniz_pow, map_neg, hy, ← hpow, Nat.add_sub_cancel, ha]
    simp only [smul_eq_mul, nsmul_eq_mul]
    simp only [Algebra.smul_def]
    linear_combination (-((-y) ^ i * (E.toLinearMap ^ (i + 1)) f)) * hfac
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  rw [map_sum, Finset.sum_range_succ', Finset.sum_congr rfl fun i hi =>
    hstep i (by simpa using Finset.mem_range.1 hi), Finset.sum_range_sub]
  simp [ha, hE]

end Taylor

namespace Model

namespace LineFlow

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat} (L : LineFlow Y)

variable {L} in
/-- The inverse of a series in the kernel of level `k` is in the kernel of level `k`. -/
theorem IsKernel.of_mul_eq_one {k : ℕ} {e e' : MvPowerSeries (Fin (j + 1)) P}
    (he : L.IsKernel k e) (hee : e * e' = 1) : L.IsKernel k e' := by
  intro m hm hmk
  have h := L.flowMap.coeff_mul m e e'
  rw [hee, HasseSchmidtMap.coeff_one, ite_eq_right hm.ne', Finset.sum_eq_single (0, m)] at h
  · rw [HasseSchmidtMap.coeff_zero_apply] at h
    calc L.flowMap.coeff m e' = e' * (e * L.flowMap.coeff m e') := by
          rw [← mul_assoc, mul_comm e', hee, one_mul]
      _ = 0 := by rw [← h, mul_zero]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have ha : 0 < a := Nat.pos_of_ne_zero fun ha => hne (by simp_all)
    rw [he a ha (by omega), zero_mul]
  · exact fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add m)) h

/-- The Leibniz rule for `θ_(p^k)` on the kernel of level `k`. -/
theorem flowMap_coeff_pow_mul [Fact p.Prime] {k : ℕ} {f g : MvPowerSeries (Fin (j + 1)) P}
    (hf : L.IsKernel k f) (hg : L.IsKernel k g) :
    L.flowMap.coeff (p ^ k) (f * g) =
      f * L.flowMap.coeff (p ^ k) g + g * L.flowMap.coeff (p ^ k) f :=
  congrArg Subtype.val ((L.layerDerivation k).leibniz ⟨f, hf⟩ ⟨g, hg⟩)

/-- The chain rule for `θ_(p^k)` and a polynomial in series of the kernel of level `k`. -/
private theorem flowMap_coeff_aeval [Fact p.Prime] {k r : ℕ}
    {c : Fin (r + 1) → MvPowerSeries (Fin (j + 1)) P} (hck : ∀ l, L.IsKernel k (c l))
    (Q : MvPolynomial (Fin (r + 1)) P) :
    L.IsKernel k (MvPolynomial.aeval c Q) ∧ L.flowMap.coeff (p ^ k) (MvPolynomial.aeval c Q) =
      ∑ l, MvPolynomial.aeval c (MvPolynomial.pderiv l Q) * L.flowMap.coeff (p ^ k) (c l) := by
  have hp : p.Prime := Fact.out
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    refine ⟨L.mem_kernelSubalgebra.1 ((L.kernelSubalgebra k).algebraMap_mem a), ?_⟩
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      flowMap_coeff_C, ite_eq_right (pow_pos hp.pos k).ne']
    simp
  | add Q Q' hQ hQ' =>
    rw [map_add]
    refine ⟨L.mem_kernelSubalgebra.1 (add_mem (L.mem_kernelSubalgebra.2 hQ.1)
      (L.mem_kernelSubalgebra.2 hQ'.1)), ?_⟩
    simp only [map_add, hQ.2, hQ'.2, add_mul, Finset.sum_add_distrib]
  | mul_X Q m hQ =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine ⟨L.mem_kernelSubalgebra.1 (mul_mem (L.mem_kernelSubalgebra.2 hQ.1)
      (L.mem_kernelSubalgebra.2 (hck m))), ?_⟩
    have hX : ∑ l, MvPolynomial.aeval c (MvPolynomial.pderiv l
        (MvPolynomial.X m : MvPolynomial (Fin (r + 1)) P)) * L.flowMap.coeff (p ^ k) (c l) =
          L.flowMap.coeff (p ^ k) (c m) := by
      rw [Finset.sum_eq_single m (fun l _ hl => by
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hl), map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ m) h), MvPolynomial.pderiv_X_self, map_one, one_mul]
    have e : ∀ l, MvPolynomial.aeval c (MvPolynomial.pderiv l (Q * MvPolynomial.X m)) *
        L.flowMap.coeff (p ^ k) (c l) =
          MvPolynomial.aeval c (MvPolynomial.pderiv l Q) * L.flowMap.coeff (p ^ k) (c l) * c m +
          MvPolynomial.aeval c Q * (MvPolynomial.aeval c (MvPolynomial.pderiv l
            (MvPolynomial.X m : MvPolynomial (Fin (r + 1)) P)) * L.flowMap.coeff (p ^ k) (c l)) :=
      fun l => by
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X]
        ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hX, L.flowMap_coeff_pow_mul hQ.1 (hck m), hQ.2]
    ring

/-- **The chain rule.** If the series `c_l` have constant terms `0` and lie in the kernel of level
`k`, then `θ_(p^k)(G(c)) = Σ_l (∂_l G)(c) θ_(p^k)(c_l)`. -/
theorem flowMap_coeff_subst [Fact p.Prime] {k r : ℕ}
    {c : Fin (r + 1) → MvPowerSeries (Fin (j + 1)) P} (hc0 : ∀ l, constantCoeff (c l) = 0)
    (hck : ∀ l, L.IsKernel k (c l)) (G : MvPowerSeries (Fin (r + 1)) P) :
    L.flowMap.coeff (p ^ k) (subst c G) =
      ∑ l, subst c (pderiv l G) * L.flowMap.coeff (p ^ k) (c l) := by
  have hS := hasSubst_of_constantCoeff_zero hc0
  have hord (F : MvPowerSeries (Fin (r + 1)) P) : F.order ≤ (subst c F).order := by
    have h1 : (1 : ℕ∞) ≤ ⨅ l, (c l).order :=
      le_iInf fun l => one_le_order_iff_constCoeff_eq_zero.mpr (hc0 l)
    calc F.order = 1 * F.order := (one_mul _).symm
      _ ≤ (⨅ l, (c l).order) * F.order := mul_le_mul' h1 le_rfl
      _ ≤ (subst c F).order := le_order_subst hS F
  ext u
  set N := p ^ k + u.degree + 2 with hN
  set Q : MvPolynomial (Fin (r + 1)) P := truncTotal N G with hQ
  set R := G - (Q : MvPowerSeries (Fin (r + 1)) P) with hR
  have hRo : ((N : ℕ) : ℕ∞) ≤ R.order := nat_le_order fun d hd => by
    rw [hR, map_sub, MvPolynomial.coeff_coe, hQ, coeff_truncTotal _ hd, sub_self]
  have hpoly : L.flowMap.coeff (p ^ k) (subst c (Q : MvPowerSeries (Fin (r + 1)) P)) =
      ∑ l, subst c (pderiv l (Q : MvPowerSeries (Fin (r + 1)) P)) *
        L.flowMap.coeff (p ^ k) (c l) := by
    rw [subst_coe, (L.flowMap_coeff_aeval hck Q).2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pderiv_coe, subst_coe]
  have h1 : coeff u (L.flowMap.coeff (p ^ k) (subst c R)) = 0 :=
    L.coeff_flowMap_coeff_eq_zero (p ^ k) (N := N) (fun v hv => coeff_of_lt_order
      (lt_of_lt_of_le (by exact_mod_cast hv) (hRo.trans (hord R)))) (by omega)
  have h2 (l : Fin (r + 1)) :
      coeff u (subst c (pderiv l R) * L.flowMap.coeff (p ^ k) (c l)) = 0 := by
    apply coeff_of_lt_order
    have h3 : ((p ^ k + u.degree + 1 : ℕ) : ℕ∞) ≤ (pderiv l R).order :=
      nat_le_order fun d hd => by
        rw [coeff_pderiv, coeff_of_lt_order, zero_mul]
        refine lt_of_lt_of_le ?_ hRo
        have : (d + Finsupp.single l 1).degree < N := by
          rw [map_add, Finsupp.degree_single]
          omega
        exact_mod_cast this
    refine lt_of_lt_of_le ?_ ((h3.trans (hord _)).trans (le_self_add.trans le_order_mul))
    exact_mod_cast (by omega : u.degree < p ^ k + u.degree + 1)
  have hG : G = (Q : MvPowerSeries (Fin (r + 1)) P) + R := (add_sub_cancel _ _).symm
  rw [hG, subst_add hS, map_add, hpoly, map_add, h1, add_zero]
  simp only [map_add (pderiv _), subst_add hS, add_mul, Finset.sum_add_distrib]
  rw [map_add, map_sum (coeff u) (fun l => subst c (pderiv l R) * L.flowMap.coeff (p ^ k) (c l)),
    Finset.sum_eq_zero fun l _ => h2 l, add_zero]

/-- The operator `E = g θ_(p^k)`. -/
def layerOp (k : ℕ) (g f : MvPowerSeries (Fin (j + 1)) P) : MvPowerSeries (Fin (j + 1)) P :=
  g * L.flowMap.coeff (p ^ k) f

/-- The projection `Σ_(i<p) (-y)^i E^i f / i!` for `E = g θ_(p^k)`. -/
def layerProj (k : ℕ) (y g f : MvPowerSeries (Fin (j + 1)) P) : MvPowerSeries (Fin (j + 1)) P :=
  ∑ i ∈ Finset.range p, ((i.factorial : P)⁻¹) • ((-y) ^ i * (L.layerOp k g)^[i] f)

/-- On the kernel of level `k`, `E` is the derivation `g D`. -/
private theorem coe_smul_layerDerivation_pow_apply [Fact p.Prime] {k : ℕ}
    (g f : L.kernelSubalgebra k) (i : ℕ) :
    (((g • L.layerDerivation k).toLinearMap ^ i) f : MvPowerSeries (Fin (j + 1)) P) =
      (L.layerOp k g)^[i] f := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl

theorem isKernel_layerOp_iterate [Fact p.Prime] {k : ℕ} {g f : MvPowerSeries (Fin (j + 1)) P}
    (hg : L.IsKernel k g) (hf : L.IsKernel k f) (i : ℕ) :
    L.IsKernel k ((L.layerOp k g)^[i] f) := by
  rw [← L.coe_smul_layerDerivation_pow_apply ⟨g, hg⟩ ⟨f, hf⟩ i]
  exact Subtype.prop _

theorem isKernel_layerProj [Fact p.Prime] {k : ℕ} {y g f : MvPowerSeries (Fin (j + 1)) P}
    (hy : L.IsKernel k y) (hg : L.IsKernel k g) (hf : L.IsKernel k f) :
    L.IsKernel k (L.layerProj k y g f) :=
  sum_mem fun i _ => Subalgebra.smul_mem _ (mul_mem (pow_mem (neg_mem
    (L.mem_kernelSubalgebra.2 hy)) i) (L.mem_kernelSubalgebra.2
      (L.isKernel_layerOp_iterate hg hf i))) _

theorem constantCoeff_layerProj [Fact p.Prime] (k : ℕ) {y : MvPowerSeries (Fin (j + 1)) P}
    (hy : constantCoeff y = 0) (g f : MvPowerSeries (Fin (j + 1)) P) :
    constantCoeff (L.layerProj k y g f) = constantCoeff f := by
  have hp : p.Prime := Fact.out
  rw [layerProj, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [smul_eq_C_mul, map_mul, map_mul, map_pow, map_neg, hy, neg_zero, zero_pow hi, zero_mul,
      mul_zero]
  · exact fun h => absurd (Finset.mem_range.2 hp.pos) h

/-- If `g θ_(p^k)(y) = 1`, then `θ_(p^k)` kills the projection `Σ_(i<p) (-y)^i E^i f / i!`. -/
theorem flowMap_coeff_layerProj [Fact p.Prime] {k : ℕ} {y g f : MvPowerSeries (Fin (j + 1)) P}
    (hy : L.IsKernel k y) (hg : L.IsKernel k g) (hf : L.IsKernel k f)
    (hgy : g * L.flowMap.coeff (p ^ k) y = 1) :
    L.flowMap.coeff (p ^ k) (L.layerProj k y g f) = 0 := by
  have hp : p.Prime := Fact.out
  have : CharP P p := (expChar_prime_iff (R := P) hp).1 inferInstance
  have : CharP (L.kernelSubalgebra k) p :=
    charP_of_injective_algebraMap (algebraMap P (L.kernelSubalgebra k)).injective p
  have : IsDomain (MvPowerSeries (Fin (j + 1)) P) := NoZeroDivisors.to_isDomain _
  obtain ⟨y, rfl⟩ : ∃ y' : L.kernelSubalgebra k, (y' : MvPowerSeries (Fin (j + 1)) P) = y :=
    ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨g, rfl⟩ : ∃ g' : L.kernelSubalgebra k, (g' : MvPowerSeries (Fin (j + 1)) P) = g :=
    ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨f, rfl⟩ : ∃ f' : L.kernelSubalgebra k, (f' : MvPowerSeries (Fin (j + 1)) P) = f :=
    ⟨⟨f, hf⟩, rfl⟩
  have hgy' : g * L.layerDerivation k y = 1 := Subtype.ext hgy
  have h0 := derivation_apply_sum_neg_pow_mul_eq_zero p (g • L.layerDerivation k)
    (derivation_smul_pow_char_eq_zero p (L.layerDerivation k) (L.layerDerivation_pow_char k) hgy')
    (y := y) (by rw [Derivation.smul_apply, smul_eq_mul, hgy']) f
  rw [Derivation.smul_apply, smul_eq_mul] at h0
  set F : L.kernelSubalgebra k := ∑ i ∈ Finset.range p, ((i.factorial : P)⁻¹) •
    ((-y) ^ i * ((g • L.layerDerivation k).toLinearMap ^ i) f) with hFdef
  have hF : L.layerProj k y g f = (F : MvPowerSeries (Fin (j + 1)) P) := by
    rw [hFdef, layerProj, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subalgebra.coe_smul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_neg,
      L.coe_smul_layerDerivation_pow_apply]
  have hDF : L.layerDerivation k F = 0 := by
    calc L.layerDerivation k F = (g * L.layerDerivation k y) * L.layerDerivation k F := by
          rw [hgy', one_mul]
      _ = 0 := by rw [mul_comm g, mul_assoc, h0, mul_zero]
  rw [hF, ← L.coe_layerDerivation]
  exact congrArg Subtype.val hDF

section Layer

open Polydisc

/-- **One layer of the kernel coordinates.** Let `c_0, ..., c_r` be coordinates of the kernel of
level `k`: integral series with constant terms `0` such that `G ↦ G(c)` keeps the sup norm of
bounded series and the bounded series of the kernel are the `G(c)` with `G` bounded. Let
`θ_(p^k)(c_0) = λ e` with `λ ≠ 0` and `e e' = 1` for an integral `e'`, and let the coefficients of
every `θ_(p^k)(c_l)` have valuation at most that of `λ`. Then `c_0^p, F_1, ..., F_r` are coordinates
of the kernel of level `k + 1`, where `F_l` is the projection of `c_l` for `y = c_0` and
`E = λ⁻¹ e' θ_(p^k)`. -/
theorem exists_layer_succ [Fact p.Prime] {k r : ℕ}
    (c : Fin (r + 1) → MvPowerSeries (Fin (j + 1)) P) (hc0 : ∀ l, constantCoeff (c l) = 0)
    (hc1 : ∀ l u, w (coeff u (c l)) ≤ 1)
    (hiso : ∀ g, IsUnitBounded w g → unitNorm w (subst c g) = unitNorm w g)
    (hker : ∀ f, IsUnitBounded w f → (L.IsKernel k f ↔ ∃ g, IsUnitBounded w g ∧ f = subst c g))
    {lam : P} (hlam : lam ≠ 0) {e e' : MvPowerSeries (Fin (j + 1)) P}
    (he' : ∀ u, w (coeff u e') ≤ 1) (hee : e * e' = 1)
    (hD0 : L.flowMap.coeff (p ^ k) (c 0) = C lam * e)
    (hDl : ∀ l u, w (coeff u (L.flowMap.coeff (p ^ k) (c l))) ≤ w lam) :
    ∃ F : Fin r → MvPowerSeries (Fin (j + 1)) P,
      F = (fun l => L.layerProj k (c 0) (C lam⁻¹ * e') (c l.succ)) ∧
      (∀ l, constantCoeff (F l) = 0) ∧ (∀ l u, w (coeff u (F l)) ≤ 1) ∧
      (∀ g, IsUnitBounded w g → unitNorm w (subst (Fin.cons (c 0 ^ p) F) g) = unitNorm w g) ∧
      ∀ f, IsUnitBounded w f →
        (L.IsKernel (k + 1) f ↔ ∃ g, IsUnitBounded w g ∧ f = subst (Fin.cons (c 0 ^ p) F) g) := by
  have hp : p.Prime := Fact.out
  have : CharP P p := (expChar_prime_iff (R := P) hp).1 inferInstance
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hck (l) : L.IsKernel k (c l) := (hker _ (HasIntegralCoeffs.isUnitBounded (hc1 l))).2
    ⟨X l, (hasIntegralCoeffs_X w l).isUnitBounded, (subst_X hs l).symm⟩
  -- The operator `E = g θ_(p^k)` with `g = λ⁻¹ e'`, so that `E c_0 = 1`.
  obtain ⟨g, hg⟩ : ∃ g, g = C lam⁻¹ * e' := ⟨_, rfl⟩
  rw [← hg]
  have hunit : C lam * e * g = 1 := by
    rw [hg, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hlam, map_one, one_mul, hee]
  have hgy : g * L.flowMap.coeff (p ^ k) (c 0) = 1 := by rw [hD0, mul_comm, hunit]
  have hgk : L.IsKernel k g := IsKernel.of_mul_eq_one (by
    rw [← hD0]
    exact L.mem_kernelSubalgebra.1 (L.flowMap_coeff_pow_mem (L.mem_kernelSubalgebra.2 (hck 0))))
    hunit
  -- Integral series of `B_k` are the `G(c)` with `G` integral, and `E` keeps them integral.
  have hpre (f) (hf : HasIntegralCoeffs w f) (hfk : L.IsKernel k f) :
      ∃ G, HasIntegralCoeffs w G ∧ f = subst c G := by
    obtain ⟨G, hG, rfl⟩ := (hker f hf.isUnitBounded).1 hfk
    exact ⟨G, hG.hasIntegralCoeffs ((hiso G hG).symm.trans_le hf.unitNorm_le_one), rfl⟩
  have hsubI (G : MvPowerSeries (Fin (r + 1)) P) (hG : HasIntegralCoeffs w G) :
      HasIntegralCoeffs w (subst c G) := by
    obtain ⟨hb, hle⟩ := unitNorm_subst_le (fun m => ⟨hc1 m, hc0 m⟩) hG.isUnitBounded
    exact hb.hasIntegralCoeffs (hle.trans hG.unitNorm_le_one)
  have hE (f) (hf : HasIntegralCoeffs w f) (hfk : L.IsKernel k f) :
      HasIntegralCoeffs w (L.layerOp k g f) := by
    obtain ⟨G, hG, rfl⟩ := hpre f hf hfk
    rw [layerOp, L.flowMap_coeff_subst hc0 hck, Finset.mul_sum]
    refine HasIntegralCoeffs.sum _ fun l _ => ?_
    rw [mul_left_comm, hg, mul_right_comm (C lam⁻¹)]
    refine (hsubI _ fun u => (valuation_coeff_pderiv_le_series G l u).trans (hG _)).mul
      (HasIntegralCoeffs.mul (fun u => ?_) he')
    rw [coeff_C_mul, map_mul]
    calc w lam⁻¹ * w (coeff u (L.flowMap.coeff (p ^ k) (c l))) ≤ w lam⁻¹ * w lam :=
          mul_le_mul_of_nonneg_left (hDl l u) zero_le
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hlam, map_one]
  have hit (f) (hf : HasIntegralCoeffs w f) (hfk : L.IsKernel k f) (i : ℕ) :
      HasIntegralCoeffs w ((L.layerOp k g)^[i] f) := by
    induction i with
    | zero => exact hf
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hE _ ih (L.isKernel_layerOp_iterate hgk hfk i)
  have hHex (l : Fin r) (i : ℕ) : ∃ G, HasIntegralCoeffs w G ∧
      (L.layerOp k g)^[i] (c l.succ) = subst c G ∧ (i = 0 → G = X l.succ) := by
    rcases i with _ | i
    · exact ⟨X l.succ, hasIntegralCoeffs_X w _, (subst_X hs _).symm, fun _ => rfl⟩
    · obtain ⟨G, hG, hGe⟩ := hpre _ (hit _ (hc1 l.succ) (hck l.succ) (i + 1))
        (L.isKernel_layerOp_iterate hgk (hck l.succ) (i + 1))
      exact ⟨G, hG, hGe, fun h => absurd h (Nat.succ_ne_zero i)⟩
  choose H hHI hHc hH0 using hHex
  -- The series `Φ_l = Σ_(i<p) (-X_0)^i H_(l,i) / i!` with `Φ_l(c) = F_l`.
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin r → MvPowerSeries (Fin (r + 1)) P,
      ∀ l, Φ l = ∑ i ∈ Finset.range p, ((i.factorial : P)⁻¹) • ((-X 0) ^ i * H l i) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin r → MvPowerSeries (Fin (j + 1)) P,
      F = fun l => L.layerProj k (c 0) g (c l.succ) := ⟨_, rfl⟩
  have hFl (l) : F l = L.layerProj k (c 0) g (c l.succ) := by rw [hF]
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
      coeff (Finsupp.single b 1) (Φ l) = if b = l.succ then 1 else 0 := by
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
  obtain ⟨c', hc'⟩ : ∃ c' : Fin (r + 1) → MvPowerSeries (Fin (j + 1)) P, c' = Fin.cons (c 0) F :=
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
      L.IsKernel k f ↔ ∃ G, IsUnitBounded w G ∧ f = subst c' G := by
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
    · rw [hc's, hFl, L.constantCoeff_layerProj k (hc0 0), hc0]
  have hck' (m) : L.IsKernel k (c' m) := by
    refine Fin.cases ?_ (fun l => ?_) m
    · rw [hc'0]
      exact hck 0
    · rw [hc's, hFl]
      exact L.isKernel_layerProj (hck 0) hgk (hck l.succ)
  have hD' (G : MvPowerSeries (Fin (r + 1)) P) :
      L.flowMap.coeff (p ^ k) (subst c' G) = subst c' (pderiv 0 G) * (C lam * e) := by
    rw [L.flowMap_coeff_subst hc0' hck', Fin.sum_univ_succ, hc'0, hD0,
      Finset.sum_eq_zero fun l _ => ?_, add_zero]
    rw [hc's, hFl, L.flowMap_coeff_layerProj (hck 0) hgk (hck l.succ) hgy, mul_zero]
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
  · rw [isKernel_succ_iff, hker' f hf]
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

end LineFlow

end Model

end Singularity
