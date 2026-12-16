/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective

/-!
# Division by an Artin-Schreier substitution

This file is part (c-ii) of step F26-8 of item F26 of the plan for Statement F (issue #1434), the
step `Singularity.Model.TaylorDataAutomorphismLift`. Over a spherically complete field, every
bounded series `G` in the variables `X_0, ..., X_(j-1)` is a sum `∑_(r < p) X_a^r H_r(AS)` for the
Artin-Schreier substitution `AS : X_a ↦ X_a^p - π^(p-1) X_a` with `|π| < 1`, with bounded series
`H_r` of sup norm at most that of `G`.

## Main definitions

* `Singularity.Polydisc.powSubst`: the substitution `X_a ↦ X_a^p`.
* `Singularity.Polydisc.residuePart`: the part of a series with exponents of `X_a` congruent to `r`
  modulo `p`, with these exponents `p e + r` replaced by `e`.

## Main results

* `Singularity.Polydisc.valuation_coeff_subst_sub_le`: substituting two families with integral
  coefficients and constant terms `0`, which differ by coefficients of absolute value at most `c`,
  gives series which differ by coefficients of absolute value at most `c` times a bound of the
  coefficients.
* `Singularity.Polydisc.eq_sum_X_pow_mul_subst_powSubst`: every series is `∑_(r < p) X_a^r G_r(X_a^p)`
  for its residue parts `G_r`.
* `Singularity.Polydisc.exists_eq_sum_X_pow_mul_subst_artinSchreierSubst`: the division by an
  Artin-Schreier substitution.
* `Singularity.Polydisc.exists_eq_subst_artinSchreierSubst`: over a large valued field of
  characteristic `p`, a bounded series whose values are invariant under the translations
  `x ↦ x + π c e_a` is `H(AS)` for a bounded series `H` with sup norm at most that of `G`.
* `Singularity.Polydisc.IsArtinSchreierTower.exists_eq_subst`: over a large valued field of
  characteristic `p`, a bounded series `f` whose values agree at points where the values of an
  Artin-Schreier tower `W` agree is `h(W)` for a bounded series `h` with sup norm at most that of
  `f`.

## Proof

The substitution `F : X_a ↦ X_a^p` gives `G = ∑_r X_a^r G_r(F)` exactly, and `AS - F` is
`-π^(p-1) X_a`. So the remainder `G - ∑_r X_a^r G_r(AS)` has coefficients at most `|π|^(p-1)` times
those of `G`. Repeating the division on the remainder gives remainders `G_i` with coefficients at
most `|π|^((p-1) i) ‖G‖`, and `H_r` is the sum of the residue parts of the `G_i`, which converges
coefficientwise over a spherically complete field. The sums up to `N` leave the remainder `G_N`,
and the rest of `H_r` has coefficients at most `|π|^((p-1) N) ‖G‖`, so the coefficients of
`G - ∑_r X_a^r H_r(AS)` are at most `|π|^((p-1) N) ‖G‖` for every `N`, hence `0`.

For a series `G` invariant under the translations, write `G = ∑_r X_a^r H_r(AS)` and fix a point
`x` of the open unit polydisc. In characteristic `p` the substitution `AS` has the same value at
`x` and at `x + π c e_a`, so the value of `G` at `x + π c e_a` is `Q(x_a + π c)` for the polynomial
`Q = ∑_r h_r Z^r` of degree below `p`, with `h_r` the value of `H_r` at `AS(x)`. The invariance
gives `p` distinct roots of `Q - Q(x_a)`, so `h_r = 0` for `r ≥ 1`. Since `AS` maps the open unit
polydisc onto itself, `H_r` vanishes there, so `H_r = 0` for `r ≥ 1` and `G = H_0(AS)`.

For a tower, induct on its construction. For an automorphism `V`, take `h = f(V⁻¹)`. For a member
`V(AS(W))`, the series `f` is constant on the fibres of `W`, so `f = g(W)` by induction. Two points
`z` and `z + π c e_a` have the same value under `AS`, and since `W` maps the open unit polydisc
onto itself they are values of `W` at points where `V(AS(W))` has the same value, so `g` has the
same value at both. So `g = H(AS)`, and `h = H(V⁻¹)` gives `f = h(V(AS(W)))`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section Difference

variable {P σ τ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- Products of factors with integral coefficients which differ by coefficients of absolute value
at most `c` differ by coefficients of absolute value at most `c`. -/
theorem valuation_coeff_prod_sub_le {ι : Type*} (s : Finset ι) {f g : ι → MvPowerSeries σ P}
    (hf : ∀ i, HasIntegralCoeffs w (f i)) (hg : ∀ i, HasIntegralCoeffs w (g i)) {c : ℝ≥0}
    (hfg : ∀ i u, w (coeff u (f i - g i)) ≤ c) (u : σ →₀ ℕ) :
    w (coeff u (∏ i ∈ s, f i - ∏ i ∈ s, g i)) ≤ c := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      show f i * ∏ k ∈ s, f k - g i * ∏ k ∈ s, g k =
        (f i - g i) * ∏ k ∈ s, f k + g i * (∏ k ∈ s, f k - ∏ k ∈ s, g k) by ring, map_add]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · exact (valuation_coeff_mul_le (hfg i) (HasIntegralCoeffs.prod s fun k _ => hf k) u).trans_eq
        (mul_one c)
    · exact (valuation_coeff_mul_le (hg i) ih u).trans_eq (one_mul c)

/-- **Substitutions of close families.** Substituting two families with integral coefficients and
constant terms `0`, which differ by coefficients of absolute value at most `c`, into a series with
coefficients of absolute value at most `B` gives series which differ by coefficients of absolute
value at most `B c`. -/
theorem valuation_coeff_subst_sub_le [Finite σ] {U V : σ → MvPowerSeries τ P}
    (hU0 : ∀ m, constantCoeff (U m) = 0) (hV0 : ∀ m, constantCoeff (V m) = 0)
    (hU : ∀ m, HasIntegralCoeffs w (U m)) (hV : ∀ m, HasIntegralCoeffs w (V m)) {c : ℝ≥0}
    (hUV : ∀ m u, w (coeff u (U m - V m)) ≤ c) {f : MvPowerSeries σ P} {B : ℝ≥0}
    (hf : ∀ u, w (coeff u f) ≤ B) (d : τ →₀ ℕ) :
    w (coeff d (subst U f - subst V f)) ≤ B * c := by
  classical
  have hUs := hasSubst_of_constantCoeff_zero hU0
  have hVs := hasSubst_of_constantCoeff_zero hV0
  have h1 := coeff_subst_finite hUs f d
  have h2 := coeff_subst_finite hVs f d
  have hpow : ∀ m n u, w (coeff u (U m ^ n - V m ^ n)) ≤ c := fun m n u => by
    simpa [Finset.prod_const, Finset.card_range] using
      valuation_coeff_prod_sub_le (Finset.range n) (f := fun _ => U m) (g := fun _ => V m)
        (fun _ => hU m) (fun _ => hV m) (fun _ => hUV m) u
  rw [map_sub, coeff_subst hUs, coeff_subst hVs,
    finsum_eq_sum_of_support_toFinset_subset _ h1 (s := h1.toFinset ∪ h2.toFinset)
      Finset.subset_union_left,
    finsum_eq_sum_of_support_toFinset_subset _ h2 (s := h1.toFinset ∪ h2.toFinset)
      Finset.subset_union_right, ← Finset.sum_sub_distrib]
  refine w.map_sum_le fun e _ => ?_
  rw [smul_eq_mul, smul_eq_mul, ← mul_sub, ← map_sub (coeff d), map_mul]
  exact mul_le_mul (hf e) (valuation_coeff_prod_sub_le e.support (f := fun m => U m ^ e m)
    (g := fun m => V m ^ e m) (fun m => (hU m).pow _) (fun m => (hV m).pow _)
    (fun m => hpow m (e m)) d) zero_le zero_le

end Difference

section Division

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

variable (P) in
/-- The substitution `X_a ↦ X_a^p` in the variable `X_a`, and the other variables are kept. -/
def powSubst (p : ℕ) (a : Fin j) : Fin j → MvPowerSeries (Fin j) P :=
  fun m => X m ^ (if m = a then p else 1)

/-- The part of `G` with exponents of `X_a` congruent to `r` modulo `p`, with these exponents
`p e + r` replaced by `e`. -/
def residuePart (p : ℕ) (a : Fin j) (r : ℕ) (G : MvPowerSeries (Fin j) P) :
    MvPowerSeries (Fin j) P :=
  fun u => coeff (Finsupp.update u a (p * u a + r)) G

theorem coeff_residuePart (a : Fin j) (r : ℕ) (G : MvPowerSeries (Fin j) P) (u : Fin j →₀ ℕ) :
    coeff u (residuePart p a r G) = coeff (Finsupp.update u a (p * u a + r)) G :=
  rfl

/-- The coefficients of `f(X_a^p)`: the coefficient of `f` at `d` with `d_a` replaced by `d_a / p`
when `p` divides `d_a`, and `0` otherwise. -/
theorem coeff_subst_powSubst (hp : p ≠ 0) (a : Fin j) (f : MvPowerSeries (Fin j) P)
    (d : Fin j →₀ ℕ) :
    coeff d (subst (powSubst P p a) f) =
      if p ∣ d a then coeff (Finsupp.update d a (d a / p)) f else 0 := by
  classical
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  have hk0 : ∀ m : Fin j, (if m = a then p else 1) ≠ 0 := fun m => by
    split_ifs
    · exact hp
    · exact one_ne_zero
  have hs : HasSubst (powSubst P p a) := hasSubst_of_constantCoeff_zero fun m => by
    simp only [powSubst, map_pow, constantCoeff_X]
    exact zero_pow (hk0 m)
  have hmono : ∀ e : Fin j →₀ ℕ, (e.prod fun m n => powSubst P p a m ^ n) =
      monomial (∑ m ∈ e.support, Finsupp.single m ((if m = a then p else 1) * e m)) 1 :=
    fun e => by
      simp only [Finsupp.prod, powSubst, ← pow_mul]
      simp only [X_pow_eq]
      rw [prod_monomial, Finset.prod_const_one]
  have hexp : ∀ (e : Fin j →₀ ℕ) t,
      (∑ m ∈ e.support, Finsupp.single m ((if m = a then p else 1) * e m)) t =
        (if t = a then p else 1) * e t := fun e t => by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single t]
    · simp
    · intro b _ hb
      simp [hb]
    · intro ht
      simp [Finsupp.notMem_support_iff.1 ht]
  rw [coeff_subst hs]
  simp_rw [hmono, coeff_monomial]
  split_ifs with hd
  · have he0 : d = ∑ m ∈ (Finsupp.update d a (d a / p)).support,
        Finsupp.single m ((if m = a then p else 1) * Finsupp.update d a (d a / p) m) := by
      ext t
      rw [hexp]
      by_cases ht : t = a
      · subst ht
        simp [Nat.mul_div_cancel' hd]
      · simp [ht, Finsupp.update_apply]
    rw [finsum_eq_single _ (Finsupp.update d a (d a / p))]
    · rw [ite_eq_left_iff.2 fun h => absurd he0 h, smul_eq_mul, mul_one]
    · intro e he
      have hne : ¬d = ∑ m ∈ e.support, Finsupp.single m ((if m = a then p else 1) * e m) := by
        intro h
        refine he (Finsupp.ext fun t => ?_)
        have h' := DFunLike.congr_fun h t
        rw [hexp] at h'
        by_cases ht : t = a
        · subst ht
          simp only [ite_true] at h'
          simp [h', Nat.mul_div_cancel_left _ hp0]
        · simp [ht, Finsupp.update_apply] at h' ⊢
          omega
      rw [ite_eq_right_iff.2 fun h => absurd h hne, smul_zero]
  · refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
    have hne : ¬d = ∑ m ∈ e.support, Finsupp.single m ((if m = a then p else 1) * e m) := by
      intro h
      have h' := DFunLike.congr_fun h a
      rw [hexp] at h'
      simp only [ite_true] at h'
      exact hd ⟨e a, h'⟩
    rw [ite_eq_right_iff.2 fun h => absurd h hne, smul_zero]

/-- **The split by residues.** Every series is `∑_(r < p) X_a^r G_r(X_a^p)` for its residue parts
`G_r`. -/
theorem eq_sum_X_pow_mul_subst_powSubst [NeZero p] (a : Fin j) (G : MvPowerSeries (Fin j) P) :
    G = ∑ r : Fin p, X a ^ (r : ℕ) * subst (powSubst P p a) (residuePart p a r G) := by
  classical
  have hp : p ≠ 0 := NeZero.ne p
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  have hva : ∀ (v : Fin j →₀ ℕ) (r : ℕ), (v - Finsupp.single a r) a = v a - r := fun v r => by
    simp
  ext v
  rw [map_sum]
  simp_rw [X_pow_eq, coeff_monomial_mul, coeff_subst_powSubst hp, coeff_residuePart, one_mul,
    hva]
  rw [Finset.sum_eq_single ⟨v a % p, Nat.mod_lt _ hp0⟩]
  · dsimp only
    have hle : Finsupp.single a (v a % p) ≤ v := Finsupp.single_le_iff.2 (Nat.mod_le _ _)
    have hdiv : v a - v a % p = p * (v a / p) := by
      have := Nat.div_add_mod (v a) p
      omega
    have hq : (v a - v a % p) / p = v a / p := by
      rw [hdiv, Nat.mul_div_cancel_left _ hp0]
    rw [ite_eq_left_iff.2 fun h => absurd hle h,
      ite_eq_left_iff.2 fun h => absurd ⟨v a / p, hdiv⟩ h, hq]
    refine congrArg (fun u => coeff u G) (Finsupp.ext fun t => ?_)
    by_cases ht : t = a
    · simp [ht, Finsupp.update_apply, Nat.div_add_mod]
    · simp [ht, Finsupp.update_apply]
  · intro r _ hr
    split_ifs with h1 h2
    · exfalso
      obtain ⟨q, hq⟩ := h2
      have hra : (r : ℕ) ≤ v a := Finsupp.single_le_iff.1 h1
      have hv : v a = r + p * q := by
        rw [← hq]
        exact (Nat.add_sub_of_le hra).symm
      refine hr (Fin.ext ?_)
      show (r : ℕ) = v a % p
      rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
    · rfl
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The remainder of the division.** For `|π| ≤ 1`, the remainder `G - ∑_r X_a^r G_r(AS)` of
the division of `G` by the Artin-Schreier substitution `AS` has coefficients at most
`|π|^(p-1)` times every bound `B` of the coefficients of `G`. -/
theorem valuation_coeff_sub_sum_subst_artinSchreierSubst_le [NeZero p] (a : Fin j) {π : P}
    (hπ : w π ≤ 1) {G : MvPowerSeries (Fin j) P} {B : ℝ≥0} (hG : ∀ u, w (coeff u G) ≤ B)
    (u : Fin j →₀ ℕ) :
    w (coeff u (G - ∑ r : Fin p, X a ^ (r : ℕ) *
      subst (artinSchreierSubst p a π) (residuePart p a r G))) ≤ B * w π ^ (p - 1) := by
  classical
  have hp : p ≠ 0 := NeZero.ne p
  have hX : ∀ m, HasIntegralCoeffs w (X m : MvPowerSeries (Fin j) P) := fun m u =>
    LineFlows.valuation_coeff_X_le_one w m u
  have hsplit := eq_sum_X_pow_mul_subst_powSubst (P := P) (p := p) a G
  have hrem : G - ∑ r : Fin p, X a ^ (r : ℕ) *
      subst (artinSchreierSubst p a π) (residuePart p a r G) =
      ∑ r : Fin p, X a ^ (r : ℕ) * (subst (powSubst P p a) (residuePart p a r G) -
        subst (artinSchreierSubst p a π) (residuePart p a r G)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← hsplit]
  rw [hrem, map_sum]
  refine w.map_sum_le fun r _ => ?_
  have hd := valuation_coeff_subst_sub_le (w := w) (U := powSubst P p a)
    (V := artinSchreierSubst p a π)
    (fun m => by
      simp only [powSubst, map_pow, constantCoeff_X]
      split_ifs
      · exact zero_pow hp
      · exact zero_pow one_ne_zero)
    (constantCoeff_artinSchreierSubst hp a π)
    (fun m => (hX m).pow _) (hasIntegralCoeffs_artinSchreierSubst a hπ)
    (c := w π ^ (p - 1))
    (fun m v => by
      by_cases hm : m = a
      · have hdiff : powSubst P p a m - artinSchreierSubst p a π m = C (π ^ (p - 1)) * X m := by
          simp [powSubst, artinSchreierSubst, hm]
        rw [hdiff, coeff_C_mul, map_mul, map_pow]
        exact mul_le_of_le_one_right zero_le (hX m v)
      · simp [powSubst, artinSchreierSubst, hm])
    (f := residuePart p a r G) (B := B) (fun v => by rw [coeff_residuePart]; exact hG _)
  exact (valuation_coeff_mul_le ((hX a).pow (r : ℕ)) hd u).trans_eq (one_mul _)

/-- **Division by an Artin-Schreier substitution.** Over a spherically complete field, for the
Artin-Schreier substitution `AS : X_a ↦ X_a^p - π^(p-1) X_a` with `|π| < 1`, every bounded series
`G` is `∑_(r < p) X_a^r H_r(AS)` for bounded series `H_r` with sup norm at most that of `G`. -/
theorem exists_eq_sum_X_pow_mul_subst_artinSchreierSubst [Fact p.Prime]
    (hsc : IsSphericallyComplete w) {π : P} (hπ : w π < 1) (a : Fin j)
    {G : MvPowerSeries (Fin j) P} (hG : IsUnitBounded w G) :
    ∃ H : Fin p → MvPowerSeries (Fin j) P,
      (∀ r, IsUnitBounded w (H r) ∧ unitNorm w (H r) ≤ unitNorm w G) ∧
        G = ∑ r : Fin p, X a ^ (r : ℕ) * subst (artinSchreierSubst p a π) (H r) := by
  classical
  have hpp : p.Prime := Fact.out
  have hp : p ≠ 0 := hpp.ne_zero
  have : NeZero p := ⟨hp⟩
  have hAS : HasSubst (artinSchreierSubst p a π) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst hp a π)
  have hX : ∀ r : ℕ, HasIntegralCoeffs w (X a ^ r : MvPowerSeries (Fin j) P) := fun r =>
    HasIntegralCoeffs.pow (fun u => LineFlows.valuation_coeff_X_le_one w a u) r
  have hc : w π ^ (p - 1) < 1 := pow_lt_one₀ zero_le hπ (by have := hpp.two_le; omega)
  set c : ℝ≥0 := w π ^ (p - 1) with hc_def
  set B : ℝ≥0 := ⟨unitNorm w G, hG.unitNorm_nonneg⟩ with hB_def
  have hB : ∀ u, w (coeff u G) ≤ B := fun u => NNReal.coe_le_coe.1 (hG.valuation_coeff_le u)
  let E : MvPowerSeries (Fin j) P → MvPowerSeries (Fin j) P := fun G' =>
    G' - ∑ r : Fin p, X a ^ (r : ℕ) * subst (artinSchreierSubst p a π) (residuePart p a r G')
  let Gs : ℕ → MvPowerSeries (Fin j) P := fun i => E^[i] G
  have hstep : ∀ i, Gs (i + 1) = Gs i - ∑ r : Fin p, X a ^ (r : ℕ) *
      subst (artinSchreierSubst p a π) (residuePart p a r (Gs i)) := fun i =>
    Function.iterate_succ_apply' E i G
  have hGs : ∀ i u, w (coeff u (Gs i)) ≤ B * c ^ i := by
    intro i
    induction i with
    | zero =>
      intro u
      rw [pow_zero, mul_one]
      exact hB u
    | succ i ih =>
      intro u
      rw [hstep, pow_succ, ← mul_assoc]
      exact valuation_coeff_sub_sum_subst_artinSchreierSubst_le a hπ.le ih u
  have hterm : ∀ (r : Fin p) u i, w (coeff u (residuePart p a r (Gs i))) ≤ B * c ^ i :=
    fun r u i => by rw [coeff_residuePart]; exact hGs i _
  have hsum : ∀ (r : Fin p) u, ∃ y,
      HasValuedSum w (fun i => coeff u (residuePart p a r (Gs i))) y := fun r u =>
    (tendsToZero_of_le_pow id (fun N => Set.finite_Iic N) hc
      fun i => hterm r u i).exists_hasValuedSum hsc
  choose y hy using hsum
  let H : Fin p → MvPowerSeries (Fin j) P := fun r u => y r u
  have hH : ∀ r u, coeff u (H r) = y r u := fun _ _ => rfl
  refine ⟨H, fun r => ?_, ?_⟩
  · have hle : ∀ u, w (coeff u (H r)) ≤ B := fun u => by
      rw [hH]
      exact (hy r u).valuation_le fun i =>
        (hterm r u i).trans (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hc.le))
    exact ⟨isUnitBounded_of_le hle,
      unitNorm_le_of_forall_le hG.unitNorm_nonneg fun u => NNReal.coe_le_coe.2 (hle u)⟩
  · have h0 : subst (artinSchreierSubst p a π) (0 : MvPowerSeries (Fin j) P) = 0 := by
      simpa using subst_sub hAS (0 : MvPowerSeries (Fin j) P) 0
    have htel : ∀ N, G - Gs N = ∑ r : Fin p, X a ^ (r : ℕ) *
        subst (artinSchreierSubst p a π) (∑ i ∈ Finset.range N, residuePart p a r (Gs i)) := by
      intro N
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, h0, mul_zero, Finset.sum_const_zero]
        exact sub_self G
      | succ N ih =>
        rw [hstep, show G - (Gs N - ∑ r : Fin p, X a ^ (r : ℕ) *
            subst (artinSchreierSubst p a π) (residuePart p a r (Gs N))) =
            (G - Gs N) + ∑ r : Fin p, X a ^ (r : ℕ) *
            subst (artinSchreierSubst p a π) (residuePart p a r (Gs N)) by ring, ih,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_add, ← subst_add hAS, Finset.sum_range_succ]
    have hbound : ∀ v N, w (coeff v (G - ∑ r : Fin p, X a ^ (r : ℕ) *
        subst (artinSchreierSubst p a π) (H r))) ≤ B * c ^ N := by
      intro v N
      have e1 : ∑ r : Fin p, X a ^ (r : ℕ) * subst (artinSchreierSubst p a π)
          (H r - ∑ i ∈ Finset.range N, residuePart p a r (Gs i)) =
          ∑ r : Fin p, X a ^ (r : ℕ) * subst (artinSchreierSubst p a π) (H r) - (G - Gs N) := by
        rw [htel N, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [subst_sub hAS, mul_sub]
      have e2 : G - ∑ r : Fin p, X a ^ (r : ℕ) * subst (artinSchreierSubst p a π) (H r) =
          Gs N - ∑ r : Fin p, X a ^ (r : ℕ) * subst (artinSchreierSubst p a π)
            (H r - ∑ i ∈ Finset.range N, residuePart p a r (Gs i)) := by
        rw [e1]
        ring
      rw [e2, map_sub]
      refine w.map_sub_le (hGs N v) ?_
      rw [map_sum]
      refine w.map_sum_le fun r _ => ?_
      have hd : ∀ u, w (coeff u (H r - ∑ i ∈ Finset.range N, residuePart p a r (Gs i))) ≤
          B * c ^ N := fun u => by
        rw [map_sub, hH, map_sum]
        exact (hy r u).valuation_sub_sum_le (Finset.range N) fun i hi =>
          (hterm r u i).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one zero_le hc.le (by simpa using hi)) zero_le)
      exact (valuation_coeff_mul_le (hX r) (fun u => LineFlows.coeff_subst_le w
        (constantCoeff_artinSchreierSubst hp a π) (hasIntegralCoeffs_artinSchreierSubst a hπ.le)
        hd u) v).trans_eq (one_mul _)
    rw [← sub_eq_zero]
    ext v
    rw [map_zero]
    by_contra hne
    have hpos : 0 < w (coeff v (G - ∑ r : Fin p, X a ^ (r : ℕ) *
        subst (artinSchreierSubst p a π) (H r))) := by
      rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
      exact hne
    have hz := tendsToZero_of_le_pow (w := w) (g := fun _ : ℕ => coeff v (G -
      ∑ r : Fin p, X a ^ (r : ℕ) * subst (artinSchreierSubst p a π) (H r))) id
      (fun N => Set.finite_Iic N) hc fun N => hbound v N
    exact absurd (hz _ hpos) (Set.infinite_univ.mono fun i _ => by simp)

end Division

section Invariance

variable {k P : Type*} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0} {j p : ℕ}

/-- The translates `x + π c e_a` of a point `x` of the open unit polydisc, for `|π| < 1` and `c` in
`ℕ`, lie in the open unit polydisc. -/
theorem InOpenUnitPolydisc.update_add_mul_natCast {x : Fin j → P} (hx : InOpenUnitPolydisc w x)
    {π : P} (hπ : w π < 1) (a : Fin j) (c : ℕ) :
    InOpenUnitPolydisc w (Function.update x a (x a + π * c)) := by
  have hnat : ∀ n : ℕ, w (n : P) ≤ 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (w.map_add _ _).trans (max_le ih w.map_one.le)
  intro m
  by_cases hm : m = a
  · rw [hm, Function.update_self]
    refine (w.map_add _ _).trans_lt (max_lt (hx a) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (hnat c)).trans_lt hπ
  · rw [Function.update_of_ne hm]
    exact hx m

/-- In characteristic `p`, the Artin-Schreier substitution `X_a ↦ X_a^p - π^(p-1) X_a` has the
same value at a point `x` of the open unit polydisc and at its translates `x + π c e_a`, for `c` in
`ℕ`. -/
theorem hasValueAt_artinSchreierSubst_update [hp : Fact p.Prime] [CharP P p]
    (hsc : IsSphericallyComplete w) {x : Fin j → P} (hx : InOpenUnitPolydisc w x) {π : P}
    (hπ : w π < 1) (a : Fin j) (c : ℕ) (m : Fin j) :
    HasValueAt w (Function.update x a (x a + π * c)) (artinSchreierSubst p a π m)
      (if m = a then x a ^ p - π ^ (p - 1) * x a else x m) := by
  convert hasValueAt_artinSchreierSubst (p := p) hsc a π (hx.update_add_mul_natCast hπ a c) m
    using 1
  by_cases hm : m = a
  · simp only [hm, ite_true, Function.update_self]
    have hc : (c : P) ^ p = c := by rw [← frobenius_def, map_natCast]
    have hπp : π ^ (p - 1) * π = π ^ p := pow_sub_one_mul hp.out.ne_zero π
    rw [add_pow_char, mul_pow, hc]
    linear_combination (c : P) * hπp
  · simp [hm]

/-- **Series invariant under the Artin-Schreier translations.** Over a large valued field of
characteristic `p`, let `π ≠ 0` with `|π| < 1`, and let `G` be a bounded series whose values are
invariant under the translations `x ↦ x + π c e_a` of the open unit polydisc, for `c` in `ℕ`. Then
`G = H(AS)` for the Artin-Schreier substitution `AS : X_a ↦ X_a^p - π^(p-1) X_a` and a bounded
series `H` with sup norm at most that of `G`. -/
theorem exists_eq_subst_artinSchreierSubst [hp : Fact p.Prime] [CharP P p]
    (hP : IsLargeValuedField k w) {π : P} (hπ0 : π ≠ 0) (hπ : w π < 1) (a : Fin j)
    {G : MvPowerSeries (Fin j) P} (hG : IsUnitBounded w G)
    (hinv : ∀ z, InOpenUnitPolydisc w z → ∀ (c : ℕ) y, HasValueAt w z G y →
      HasValueAt w (Function.update z a (z a + π * c)) G y) :
    ∃ H, IsUnitBounded w H ∧ unitNorm w H ≤ unitNorm w G ∧
      G = subst (artinSchreierSubst p a π) H := by
  classical
  have hsc := hP.isSphericallyComplete
  have := hP.isAlgClosed
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have : NeZero p := ⟨hp0⟩
  obtain ⟨H, hHb, hGH⟩ := exists_eq_sum_X_pow_mul_subst_artinSchreierSubst (p := p) hsc hπ a hG
  have hASi : ∀ m, HasIntegralCoeffs w (artinSchreierSubst p a π m) :=
    hasIntegralCoeffs_artinSchreierSubst a hπ.le
  have hAS0 : ∀ m, constantCoeff (artinSchreierSubst p a π m) = 0 :=
    constantCoeff_artinSchreierSubst hp0 a π
  have hX : HasIntegralCoeffs w (X a : MvPowerSeries (Fin j) P) := fun u =>
    LineFlows.valuation_coeff_X_le_one w a u
  have hzero : ∀ r : Fin p, (r : ℕ) ≠ 0 → H r = 0 := by
    intro r hr
    refine eq_zero_of_forall_hasValueAt hP (hHb r).1 fun z hz => ?_
    obtain ⟨x, hx, hxz⟩ := isOpenSurjective_artinSchreierSubst hp.out hsc a hπ z hz
    choose h hh using fun s => exists_hasValueAt hsc (hHb s).1 hz
    let xc : ℕ → Fin j → P := fun c => Function.update x a (x a + π * c)
    have hxc : ∀ c, InOpenUnitPolydisc w (xc c) := fun c => hx.update_add_mul_natCast hπ a c
    have hAS : ∀ c m, HasValueAt w (xc c) (artinSchreierSubst p a π m) (z m) := by
      intro c m
      rw [(hxz m).unique (hasValueAt_artinSchreierSubst (p := p) hsc a π hx m)]
      exact hasValueAt_artinSchreierSubst_update hsc hx hπ a c m
    have hval : ∀ c, HasValueAt w (xc c) G (∑ s : Fin p, (x a + π * c) ^ (s : ℕ) * h s) := by
      intro c
      rw [hGH]
      refine HasValueAt.sum fun s _ => ?_
      have hXv : HasValueAt w (xc c) (X a ^ (s : ℕ)) ((x a + π * c) ^ (s : ℕ)) := by
        simpa [xc] using (hasValueAt_X (w := w) (xc c) a).pow hsc hX (hxc c) s
      exact hXv.mul hsc (hX.pow _).isUnitBounded
        (unitNorm_subst_le (fun m => ⟨hASi m, hAS0 m⟩) (hHb s).1).1 (hxc c)
        (HasValueAt.subst hsc hASi hAS0 (hHb s).1 (hxc c) (hAS c) (hh s))
    let Q : Polynomial P := ∑ s : Fin p, Polynomial.C (h s) * Polynomial.X ^ (s : ℕ)
    have hQ : ∀ T, Q.eval T = ∑ s : Fin p, T ^ (s : ℕ) * h s := fun T => by
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    have hroot : ∀ c : ℕ, Q.eval (x a + π * c) = Q.eval (x a) := by
      intro c
      have h0 := hval 0
      simp only [xc, Nat.cast_zero, mul_zero, add_zero, Function.update_eq_self] at h0
      rw [hQ, hQ]
      exact (hval c).unique (hinv x hx c _ h0)
    have hR : Q - Polynomial.C (Q.eval (x a)) = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (Finset.range p)
        (v := fun c : ℕ => x a + π * c) ?_ ?_ ?_
      · intro c hc c' hc' hcc
        have h' : (c : P) = c' := mul_left_cancel₀ hπ0 (add_left_cancel hcc)
        rw [CharP.natCast_eq_natCast P p, Nat.ModEq,
          Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_coe.1 hc)),
          Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_coe.1 hc'))] at h'
        exact h'
      · rw [Finset.card_range]
        refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt (Polynomial.degree_sum_fin_lt h) ?_)
        exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
      · intro c _
        simp [hroot c]
    have hcoeff : h r = 0 := by
      have h' := congrArg (fun f : Polynomial P => f.coeff (r : ℕ)) hR
      simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, hr,
        Fin.val_inj] using h'
    exact hcoeff ▸ hh r
  have h0 : subst (artinSchreierSubst p a π) (0 : MvPowerSeries (Fin j) P) = 0 := by
    simpa using subst_sub (hasSubst_of_constantCoeff_zero hAS0) (0 : MvPowerSeries (Fin j) P) 0
  refine ⟨H 0, (hHb 0).1, (hHb 0).2, ?_⟩
  rw [hGH, Finset.sum_eq_single (0 : Fin p)]
  · simp
  · intro r _ hr
    rw [hzero r fun h0' => hr (Fin.ext (by simpa using h0')), h0, mul_zero]
  · simp

/-- **Series constant on the fibres of an Artin-Schreier tower.** Over a large valued field of
characteristic `p`, let `W` be an Artin-Schreier tower and `f` a bounded series whose values at two
points of the open unit polydisc agree whenever the values of `W` there agree. Then `f = h(W)` for
a bounded series `h` with sup norm at most that of `f`. -/
theorem IsArtinSchreierTower.exists_eq_subst [hp : Fact p.Prime] [CharP P p]
    (hP : IsLargeValuedField k w) {r : ℕ} {W : Fin j → MvPowerSeries (Fin j) P}
    (hW : IsArtinSchreierTower w p r W) {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f)
    (hfib : ∀ x x' b : Fin j → P, InOpenUnitPolydisc w x → InOpenUnitPolydisc w x' →
      (∀ m, HasValueAt w x (W m) (b m)) → (∀ m, HasValueAt w x' (W m) (b m)) →
      ∀ y, HasValueAt w x f y → HasValueAt w x' f y) :
    ∃ h, IsUnitBounded w h ∧ unitNorm w h ≤ unitNorm w f ∧ f = subst W h := by
  classical
  have hsc := hP.isSphericallyComplete
  have := hP.isAlgClosed
  have hp0 : p ≠ 0 := hp.out.ne_zero
  induction hW generalizing f with
  | base V hV hV0 =>
    obtain ⟨c, hci, hc0, -, hVc⟩ := hV.exists_inverse hV0
    have hs := unitNorm_subst_le (fun m => ⟨hci m, hc0 m⟩) hf
    refine ⟨subst c f, hs.1, hs.2, ?_⟩
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hc0)
      (hasSubst_of_constantCoeff_zero hV0), show (fun m => subst V (c m)) = X from funext hVc,
      subst_self, id_eq]
  | step r W a π V hW hπ0 hπ hV hV0 ih =>
    have hWi := hW.hasIntegralCoeffs hp0
    have hW0 := hW.constantCoeff_eq_zero hp0
    have hASi : ∀ m, HasIntegralCoeffs w (artinSchreierSubst p a π m) :=
      hasIntegralCoeffs_artinSchreierSubst a hπ.le
    have hAS0 : ∀ m, constantCoeff (artinSchreierSubst p a π m) = 0 :=
      constantCoeff_artinSchreierSubst hp0 a π
    have hASs := hasSubst_of_constantCoeff_zero hAS0
    have hVb : ∀ m, IsUnitBounded w (V m) := fun m => HasIntegralCoeffs.isUnitBounded (hV.1 m)
    have hUb : ∀ m, IsUnitBounded w (subst (artinSchreierSubst p a π) (V m)) := fun m =>
      (unitNorm_subst_le (fun l => ⟨hASi l, hAS0 l⟩) (hVb m)).1
    -- `f` is constant on the fibres of `W`, so `f = g(W)`
    obtain ⟨g, hgb, hgn, hfg⟩ := ih hf fun x x' b hx hx' hxb hx'b => by
      obtain ⟨t, ht, hxt⟩ := hx.exists_le
      have hb : InOpenUnitPolydisc w b := fun m =>
        (HasValueAt.valuation_le_of_constantCoeff_eq_zero (hWi m) (hW0 m) ht.le hxt
          (hxb m)).trans_lt ht
      choose u hu using fun m => exists_hasValueAt hsc (hUb m) hb
      exact hfib x x' u hx hx' (fun m => HasValueAt.subst hsc hWi hW0 (hUb m) hx hxb (hu m))
        fun m => HasValueAt.subst hsc hWi hW0 (hUb m) hx' hx'b (hu m)
    -- `g` is invariant under the translations `z ↦ z + π c e_a`
    have hinv : ∀ z, InOpenUnitPolydisc w z → ∀ (c : ℕ) y, HasValueAt w z g y →
        HasValueAt w (Function.update z a (z a + π * c)) g y := by
      intro z hz c y hy
      have hzc := hz.update_add_mul_natCast hπ a c
      let s : Fin j → P := fun m => if m = a then z a ^ p - π ^ (p - 1) * z a else z m
      have hsz : ∀ m, HasValueAt w z (artinSchreierSubst p a π m) (s m) := fun m =>
        hasValueAt_artinSchreierSubst hsc a π hz m
      have hszc : ∀ m, HasValueAt w (Function.update z a (z a + π * c))
          (artinSchreierSubst p a π m) (s m) := hasValueAt_artinSchreierSubst_update hsc hz hπ a c
      have hs : InOpenUnitPolydisc w s := by
        obtain ⟨t, ht, hzt⟩ := hz.exists_le
        exact fun m => (HasValueAt.valuation_le_of_constantCoeff_eq_zero (hASi m) (hAS0 m) ht.le
          hzt (hsz m)).trans_lt ht
      choose v hv using fun m => exists_hasValueAt hsc (hVb m) hs
      obtain ⟨x, hx, hxz⟩ := hW.isOpenSurjective hsc z hz
      obtain ⟨x', hx', hxz'⟩ := hW.isOpenSurjective hsc _ hzc
      obtain ⟨y', hy'⟩ := exists_hasValueAt hsc hgb hzc
      have hfx : HasValueAt w x f y := by
        rw [hfg]
        exact HasValueAt.subst hsc hWi hW0 hgb hx hxz hy
      have hfx' : HasValueAt w x' f y' := by
        rw [hfg]
        exact HasValueAt.subst hsc hWi hW0 hgb hx' hxz' hy'
      have h := hfib x x' v hx hx'
        (fun m => HasValueAt.subst hsc hWi hW0 (hUb m) hx hxz
          (HasValueAt.subst hsc hASi hAS0 (hVb m) hz hsz (hv m)))
        (fun m => HasValueAt.subst hsc hWi hW0 (hUb m) hx' hxz'
          (HasValueAt.subst hsc hASi hAS0 (hVb m) hzc hszc (hv m))) y hfx
      rw [h.unique hfx']
      exact hy'
    -- so `g = H(AS)`, and `f = (H ∘ V⁻¹)(V ∘ AS ∘ W)`
    obtain ⟨H, hHb, hHn, hgH⟩ := exists_eq_subst_artinSchreierSubst hP hπ0 hπ a hgb hinv
    obtain ⟨c, hci, hc0, -, hVc⟩ := hV.exists_inverse hV0
    have hcs := hasSubst_of_constantCoeff_zero hc0
    have hVs := hasSubst_of_constantCoeff_zero hV0
    have hs := unitNorm_subst_le (fun m => ⟨hci m, hc0 m⟩) hHb
    refine ⟨subst c H, hs.1, hs.2.trans (hHn.trans hgn), ?_⟩
    have hH : subst V (subst c H) = H := by
      rw [subst_comp_subst_apply hcs hVs, show (fun m => subst V (c m)) = X from funext hVc,
        subst_self, id_eq]
    have hUs : HasSubst fun m => subst (artinSchreierSubst p a π) (V m) :=
      hasSubst_of_constantCoeff_zero fun m => constantCoeff_subst_eq_zero hASs hAS0 (hV0 m)
    calc f = subst W (subst (artinSchreierSubst p a π) (subst V (subst c H))) := by
          rw [hH, hfg, hgH]
      _ = _ := by
          rw [subst_comp_subst_apply hVs hASs,
            subst_comp_subst_apply hUs (hasSubst_of_constantCoeff_zero hW0)]

end Invariance

end Polydisc

end Singularity
