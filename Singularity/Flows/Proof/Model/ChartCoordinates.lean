/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Order
import Singularity.Flows.Proof.Model.InitialDefs
import Singularity.Flows.Proof.Polydisc.Subst

/-!
# Virtual coordinates from charts

Item F19 of the plan for Statement F (issue #1434), part 3. This file proves step 3 of the
initial model, `Singularity.Model.VirtualCoordinatesOfCharts`: a map `Φ : F → P[[X]]` that is,
for every `c > 1`, a `c`-chart `Θ` followed by a `c`-automorphism `U`, is a system of virtual
coordinates.

* The constant term of `Φ(h) = Θ(h)(U)` is that of `Θ(h)`, which is `η(h)`, since the `U_i` have
  zero constant terms.
* The coefficients of `Θ(h)` are at most `c^|u| |η(h)|`, so `Θ(h)` is bounded by `|η(h)|` on the
  polydisc of radius `1/c`, and the `U_i` are bounded by `1/c` on the polydisc of radius `1/c²`.
  So `Φ(h)` is bounded by `|η(h)|` on the polydisc of radius `1/c²`: its coefficients are at
  most `c^(2|u|) |η(h)|`. This holds for every `c > 1`, so they are at most `|η(h)|`.
* For the sums, call a series of cost `M` if it is `∑ a_s Φ(h_s)` with `|a_s| |η(h_s)| ≤ M`
  (`Singularity.Model.IsCostBounded`). Sums of series of cost `M` have cost `M`, and products
  of series of costs `M` and `M'` have cost `M M'`. Since `Θ(τ_i) = η(τ_i)(1 + X_i)`, the series
  `U_i = Φ(τ_i)/η(τ_i) - 1` has cost `1`, and so has every monomial `U^d`. With `V` the inverse of
  `U`, `X_m = V_m(U) = ∑_d V_{m,d} U^d`. On the monomials `u` with exponents below `p^N` only
  finitely many `d` contribute, and `|V_{m,d}| ≤ c^|d|`, so for `c` close to `1` the finite sum
  has cost at most the given bound.

## Main definitions

* `Singularity.Model.IsCostBounded w η Φ M f`: `f` is a combination `∑ a_s Φ(h_s)` with
  `|a_s| |η(h_s)| ≤ M`.

## Main results

* `Singularity.Model.coeff_prod_pow_eq_zero`: the monomial `U^d` in series without constant
  terms has no terms of degree below `|d|`.
* `Singularity.Model.valuation_coeff_subst_le`: the coefficients of a `c`-chart followed by a
  `c`-bounded substitution are at most `c^(2|u|) |η(h)|`.
* `Singularity.Model.isVirtualCoordinates_of_forall_chart`: the criterion.
* `Singularity.Model.virtualCoordinatesOfCharts`: step 3 of the initial model.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Filter Topology

universe u

noncomputable section

namespace Singularity

namespace Model

open Polydisc

section Limits

/-- If `x ≤ y c^d` for every `c > 1`, then `x ≤ y`. -/
theorem le_of_forall_one_lt_le_mul_pow {x y : ℝ≥0} {d : ℕ}
    (h : ∀ c : ℝ≥0, 1 < c → x ≤ y * c ^ d) : x ≤ y := by
  have ht : Tendsto (fun c : ℝ≥0 => y * c ^ d) (𝓝[>] 1) (𝓝 y) := by
    have hc : Continuous fun c : ℝ≥0 => y * c ^ d := continuous_const.mul (continuous_pow d)
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall h)

/-- For `c > 1` and every `E` there is `c' > 1` with `c'^E ≤ c`. -/
theorem exists_one_lt_pow_le {c : ℝ≥0} (hc : 1 < c) (E : ℕ) :
    ∃ c' : ℝ≥0, 1 < c' ∧ c' ^ E ≤ c := by
  have ht : Tendsto (fun c' : ℝ≥0 => c' ^ E) (𝓝[>] 1) (𝓝 1) := by
    simpa using ((continuous_pow E).tendsto (1 : ℝ≥0)).mono_left nhdsWithin_le_nhds
  obtain ⟨c', h1, h2⟩ :=
    ((ht.eventually (gt_mem_nhds hc)).and (eventually_mem_nhdsWithin (a := (1 : ℝ≥0)))).exists
  exact ⟨c', h2, h1.le⟩

end Limits

section Order

variable {R σ τ : Type*} [CommRing R]

/-- The monomial `U^d` in series `U_s` without constant terms has no terms of degree below
`|d|`. -/
theorem coeff_prod_pow_eq_zero {U : σ → MvPowerSeries τ R} (hU : ∀ s, constantCoeff (U s) = 0)
    {d : σ →₀ ℕ} {e : τ →₀ ℕ} (h : e.degree < d.degree) :
    coeff e (d.prod fun s n => U s ^ n) = 0 := by
  apply coeff_of_lt_order
  refine lt_of_lt_of_le ?_ (le_order_prod (fun s => U s ^ d s) d.support)
  calc (e.degree : ℕ∞) < d.degree := by exact_mod_cast h
    _ = ∑ s ∈ d.support, ((d s : ℕ) : ℕ∞) := by rw [Finsupp.degree_apply, Nat.cast_sum]
    _ ≤ ∑ s ∈ d.support, (U s ^ d s).order :=
      Finset.sum_le_sum fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (hU s)

end Order

section Bounds

variable {P σ : Type*} [Field P] (w : Valuation P ℝ≥0)

/-- On the polydisc of radius `a` in every direction, the term of exponent `u` is the value of the
coefficient times `a^|u|`. -/
theorem gaussTerm_const (a : ℝ) (f : MvPowerSeries σ P) (u : σ →₀ ℕ) :
    gaussTerm (seminormOfValuation w (RingHom.id P)) (fun _ => a) f u =
      (w (coeff u f) : ℝ) * a ^ u.degree := by
  simp [gaussTerm, Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra k P] {w} {n : ℕ}

/-- The coefficients of a `c`-chart followed by a `c`-bounded substitution are at most
`c^(2|u|) |η(h)|`: the chart is bounded by `|η(h)|` on the polydisc of radius `1/c`, and the
substitution maps the polydisc of radius `1/c²` into it. -/
theorem valuation_coeff_subst_le {η : F →ₐ[k] P} {c : ℝ≥0} (hc : 1 < c) {τ : Fin n → F}
    {Θ : F →ₐ[k] MvPowerSeries (Fin n) P} (hΘ : IsTaylorChart w η c τ Θ)
    {U : Fin n → MvPowerSeries (Fin n) P} (hU : IsWeightBounded w c U) (h : F)
    (u : Fin n →₀ ℕ) : w (coeff u (subst U (Θ h))) ≤ w (η h) * c ^ (2 * u.degree) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast zero_lt_one.trans hc
  have hc1 : (c : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hc.le)
  have hci : (0 : ℝ) < (c : ℝ)⁻¹ := inv_pos.2 hc0
  have hr : ∀ _ : Fin n, (0 : ℝ) < (c : ℝ)⁻¹ := fun _ => hci
  have hρ : ∀ _ : Fin n, (0 : ℝ) < (c : ℝ)⁻¹ ^ 2 := fun _ => pow_pos hci 2
  have hf : ∀ t, gaussTerm (seminormOfValuation w (RingHom.id P)) (fun _ => (c : ℝ)⁻¹) (Θ h) t ≤
      w (η h) := fun t => by
    rw [gaussTerm_const, inv_pow]
    rw [mul_inv_le_iff₀ (pow_pos hc0 _), mul_comm]
    exact_mod_cast hΘ.valuation_coeff_le h t
  have hg : ∀ i t,
      gaussTerm (seminormOfValuation w (RingHom.id P)) (fun _ => (c : ℝ)⁻¹ ^ 2) (U i) t ≤
      (c : ℝ)⁻¹ := fun i t => by
    rw [gaussTerm_const]
    by_cases ht : t = 0
    · subst ht
      rw [coeff_zero_eq_constantCoeff_apply, hU.1 i]
      simp
    · have hd : t.degree ≠ 0 := fun h0 => ht ((Finsupp.degree_eq_zero_iff t).1 h0)
      calc (w (coeff t (U i)) : ℝ) * ((c : ℝ)⁻¹ ^ 2) ^ t.degree
          ≤ (c : ℝ) ^ t.degree * ((c : ℝ)⁻¹ ^ 2) ^ t.degree := by
            gcongr
            exact_mod_cast hU.2 i t
        _ = (c : ℝ)⁻¹ ^ t.degree := by
            rw [← mul_pow, sq, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
        _ ≤ (c : ℝ)⁻¹ := pow_le_of_le_one hci.le hc1 hd
  have hgb : ∀ i, IsGaussBounded (seminormOfValuation w (RingHom.id P)) (fun _ => (c : ℝ)⁻¹ ^ 2)
      (U i) := fun i => ⟨_, hg i⟩
  have hle : ∀ i, gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (c : ℝ)⁻¹ ^ 2) (U i) ≤
      (c : ℝ)⁻¹ := fun i =>
    gaussNorm_le_of_forall_le hci.le (hg i)
  have key := gaussTerm_subst_le (isNonarchimedean_seminormOfValuation w) hρ
    (hasSubst_of_constantCoeff_zero hU.1) hgb (r := fun _ => (c : ℝ)⁻¹) hle ⟨_, hf⟩ u
  have hnorm := gaussNorm_le_of_forall_le (by positivity) hf
  have h2 := key.trans hnorm
  rw [gaussTerm_const, ← pow_mul, inv_pow, mul_inv_le_iff₀ (pow_pos hc0 _)] at h2
  exact_mod_cast h2

end Bounds

section Cost

variable {k F P σ : Type*} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P]
  (w : Valuation P ℝ≥0) (η : F →ₐ[k] P) (Φ : F →ₐ[k] MvPowerSeries σ P)

/-- The series `f` has cost `M` for `Φ`: it is a finite combination `∑ a_s Φ(h_s)` with
`|a_s| |η(h_s)| ≤ M`. -/
def IsCostBounded (M : ℝ≥0) (f : MvPowerSeries σ P) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (h : ι → F) (a : ι → P),
    (∀ s, w (a s) * w (η (h s)) ≤ M) ∧ f = ∑ s, a s • Φ (h s)

variable {w η Φ}

theorem isCostBounded_zero (M : ℝ≥0) : IsCostBounded w η Φ M 0 :=
  ⟨Empty, inferInstance, isEmptyElim, isEmptyElim, isEmptyElim, by simp⟩

theorem isCostBounded_map (h : F) : IsCostBounded w η Φ (w (η h)) (Φ h) :=
  ⟨Unit, inferInstance, fun _ => h, fun _ => 1, fun _ => by simp, by simp⟩

theorem isCostBounded_one : IsCostBounded w η Φ 1 1 := by
  simpa using isCostBounded_map (w := w) (η := η) (Φ := Φ) 1

namespace IsCostBounded

variable {M M' : ℝ≥0} {f g : MvPowerSeries σ P}

theorem mono (hf : IsCostBounded w η Φ M f) (hM : M ≤ M') : IsCostBounded w η Φ M' f := by
  obtain ⟨ι, _, h, a, hb, rfl⟩ := hf
  exact ⟨ι, inferInstance, h, a, fun s => (hb s).trans hM, rfl⟩

theorem add (hf : IsCostBounded w η Φ M f) (hg : IsCostBounded w η Φ M g) :
    IsCostBounded w η Φ M (f + g) := by
  obtain ⟨ι, _, h, a, hb, rfl⟩ := hf
  obtain ⟨ι', _, h', a', hb', rfl⟩ := hg
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim h h', Sum.elim a a', ?_, ?_⟩
  · rintro (s | s)
    · exact hb s
    · exact hb' s
  · rw [Fintype.sum_sum_type]
    rfl

theorem smul (hf : IsCostBounded w η Φ M f) (b : P) : IsCostBounded w η Φ (w b * M) (b • f) := by
  obtain ⟨ι, _, h, a, hb, rfl⟩ := hf
  refine ⟨ι, inferInstance, h, fun s => b * a s, fun s => ?_, ?_⟩
  · rw [map_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb s) zero_le
  · rw [Finset.smul_sum]
    simp only [mul_smul]

theorem mul (hf : IsCostBounded w η Φ M f) (hg : IsCostBounded w η Φ M' g) :
    IsCostBounded w η Φ (M * M') (f * g) := by
  obtain ⟨ι, _, h, a, hb, rfl⟩ := hf
  obtain ⟨ι', _, h', a', hb', rfl⟩ := hg
  refine ⟨ι × ι', inferInstance, fun x => h x.1 * h' x.2, fun x => a x.1 * a' x.2,
    fun x => ?_, ?_⟩
  · calc w (a x.1 * a' x.2) * w (η (h x.1 * h' x.2))
        = (w (a x.1) * w (η (h x.1))) * (w (a' x.2) * w (η (h' x.2))) := by
          rw [map_mul, map_mul, map_mul]
          ring
      _ ≤ M * M' := mul_le_mul' (hb x.1) (hb' x.2)
  · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    dsimp only
    rw [map_mul, smul_mul_smul_comm]

theorem pow (hf : IsCostBounded w η Φ 1 f) (e : ℕ) : IsCostBounded w η Φ 1 (f ^ e) := by
  induction e with
  | zero => simpa using isCostBounded_one
  | succ e ih => simpa [pow_succ] using ih.mul hf

/-- A combination with any finite index set is one indexed by `Fin r`. -/
theorem exists_fin (hf : IsCostBounded w η Φ M f) :
    ∃ (r : ℕ) (h : Fin r → F) (a : Fin r → P),
      (∀ s, w (a s) * w (η (h s)) ≤ M) ∧ f = ∑ s, a s • Φ (h s) := by
  obtain ⟨ι, _, h, a, hb, rfl⟩ := hf
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun s => h (e.symm s), fun s => a (e.symm s), fun s => hb _, ?_⟩
  exact (Equiv.sum_comp e.symm fun s => a s • Φ (h s)).symm

end IsCostBounded

theorem isCostBounded_sum {ι : Type*} (s : Finset ι) {M : ℝ≥0} {f : ι → MvPowerSeries σ P}
    (hf : ∀ i ∈ s, IsCostBounded w η Φ M (f i)) : IsCostBounded w η Φ M (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (IsCostBounded w η Φ M) (fun _ _ => IsCostBounded.add)
    (isCostBounded_zero M) hf

theorem isCostBounded_prod {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ P}
    (hf : ∀ i ∈ s, IsCostBounded w η Φ 1 (f i)) : IsCostBounded w η Φ 1 (∏ i ∈ s, f i) :=
  Finset.prod_induction _ (IsCostBounded w η Φ 1) (fun _ _ ha hb => by simpa using ha.mul hb)
    isCostBounded_one hf

end Cost

section Criterion

variable {k F P : Type*} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : F →ₐ[k] P} {n : ℕ} {Φ : F →ₐ[k] MvPowerSeries (Fin n) P}

/-- If `Φ = Θ(U)` for a chart `Θ` at `τ` and a substitution `U` without constant terms, then
`U_i = Φ(τ_i)/η(τ_i) - 1`, a combination of cost `1`. -/
theorem isCostBounded_of_eq_subst {c : ℝ≥0} {τ : Fin n → F}
    {Θ : F →ₐ[k] MvPowerSeries (Fin n) P} (hΘ : IsTaylorChart w η c τ Θ)
    {U : Fin n → MvPowerSeries (Fin n) P} (hs : HasSubst U) (hΦ : ∀ h, Φ h = subst U (Θ h))
    (i : Fin n) : IsCostBounded w η Φ 1 (U i) := by
  have hne : η (τ i) ≠ 0 := (map_ne_zero η).2 (hΘ.ne_zero i)
  have hw : w (η (τ i)) ≠ 0 := (Valuation.ne_zero_iff w).2 hne
  have e1 : subst U (1 : MvPowerSeries (Fin n) P) = 1 := by
    rw [← coe_substAlgHom hs, map_one]
  have hU : U i = (η (τ i))⁻¹ • Φ (τ i) + (-1 : P) • Φ 1 := by
    rw [map_one, neg_one_smul, hΦ, hΘ.apply_eq, subst_mul hs, subst_C, subst_add hs, e1,
      subst_X hs, smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
    ring
  rw [hU]
  refine (((isCostBounded_map (τ i)).smul _).mono (le_of_eq ?_)).add
    (((isCostBounded_map 1).smul _).mono (le_of_eq ?_))
  · rw [map_inv₀, inv_mul_cancel₀ hw]
  · simp

/-- **Virtual coordinates from charts.** If for every `c > 1` the map `Φ` is a `c`-chart followed
by a `c`-automorphism, then `Φ` is a system of virtual coordinates. -/
theorem isVirtualCoordinates_of_forall_chart
    (hΦ : ∀ c : ℝ≥0, 1 < c → ∃ (τ : Fin n → F) (Θ : F →ₐ[k] MvPowerSeries (Fin n) P)
      (U : Fin n → MvPowerSeries (Fin n) P), IsTaylorChart w η c τ Θ ∧
        IsAlmostAutomorphism w c U ∧ ∀ h, Φ h = subst U (Θ h)) :
    IsVirtualCoordinates p w η Φ where
  constantCoeff_eq h := by
    obtain ⟨τ, Θ, U, hΘ, hU, hΦ⟩ := hΦ 2 one_lt_two
    have hs := hasSubst_of_constantCoeff_zero hU.1.1
    have e : Θ h = C (η h) + (Θ h - C (η h)) := by ring
    rw [hΦ, e, subst_add hs, subst_C, map_add, constantCoeff_C,
      constantCoeff_subst_eq_zero hs hU.1.1
        (by rw [map_sub, constantCoeff_C, hΘ.constantCoeff_eq, sub_self]), add_zero]
  valuation_coeff_le h u := le_of_forall_one_lt_le_mul_pow (d := 2 * u.degree) fun c hc => by
    obtain ⟨τ, Θ, U, hΘ, hU, hΦ⟩ := hΦ c hc
    rw [hΦ]
    exact valuation_coeff_subst_le hc hΘ hU.1 h u
  exists_sum N m c hc := by
    set D := n * p ^ N
    let B : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => D
    obtain ⟨c', hc', hc'c⟩ := exists_one_lt_pow_le hc (n * D)
    obtain ⟨τ, Θ, U, hΘ, ⟨hUw, V, hVw, hUV, -⟩, hΦc⟩ := hΦ c' hc'
    have hs := hasSubst_of_constantCoeff_zero hUw.1
    have hcost : IsCostBounded w η Φ c
        (∑ d ∈ Finset.Iic B, coeff d (V m) • d.prod fun s e => U s ^ e) := by
      refine isCostBounded_sum _ fun d hd => ?_
      have hp : IsCostBounded w η Φ 1 (d.prod fun s e => U s ^ e) :=
        isCostBounded_prod _ fun s _ => (isCostBounded_of_eq_subst hΘ hs hΦc s).pow _
      refine (hp.smul _).mono ?_
      have hdeg : d.degree ≤ n * D := by
        rw [Finsupp.degree_eq_sum]
        calc ∑ i, d i ≤ ∑ _i : Fin n, D :=
              Finset.sum_le_sum fun i _ => by
                simpa [B] using Finsupp.le_def.1 (Finset.mem_Iic.1 hd) i
          _ = n * D := by simp
      calc w (coeff d (V m)) * 1 ≤ c' ^ d.degree := by rw [mul_one]; exact hVw.2 m d
        _ ≤ c' ^ (n * D) := pow_le_pow_right₀ hc'.le hdeg
        _ ≤ c := hc'c
    obtain ⟨r, h, a, hb, heq⟩ := hcost.exists_fin
    refine ⟨r, h, a, hb, fun u hu => ?_⟩
    have hdu : u.degree < D := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ i, u i < ∑ _i : Fin n, p ^ N :=
            Finset.sum_lt_sum_of_nonempty ⟨m, Finset.mem_univ _⟩ fun i _ => hu i
        _ = D := by simp [D]
    have hsupp : Function.support (fun d => coeff d (V m) •
        coeff u (d.prod fun s e => U s ^ e)) ⊆ ↑(Finset.Iic B) := by
      intro d hd
      by_contra hdB
      apply hd
      simp only [Finset.coe_Iic, Set.mem_Iic, Finsupp.le_def, not_forall, not_le] at hdB
      obtain ⟨i, hi⟩ := hdB
      have : u.degree < d.degree :=
        hdu.trans (lt_of_lt_of_le (by simpa [B] using hi) (Finsupp.le_degree i d))
      simp only [coeff_prod_pow_eq_zero hUw.1 this, smul_zero]
    rw [← heq, ← hUV m, coeff_subst hs, finsum_eq_sum_of_support_subset _ hsupp, map_sum]
    simp only [map_smul]

end Criterion

variable (k : Type u) [Field k] (p : ℕ)

/-- **Step 3 of the initial model.** A map that is, for every `c > 1`, a `c`-chart followed by a
`c`-automorphism is a system of virtual coordinates. -/
theorem virtualCoordinatesOfCharts : VirtualCoordinatesOfCharts.{u} k p := by
  intro F P _ _ _ _ w η n Φ hΦ
  exact isVirtualCoordinates_of_forall_chart hΦ

end Model

end Singularity
