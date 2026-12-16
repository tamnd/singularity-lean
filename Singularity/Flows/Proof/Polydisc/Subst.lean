/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Singularity.Flows.Proof.Polydisc.Eval

/-!
# Substitution of bounded series into bounded series

Item F7 of the plan for Statement F (issue #1434). Let `f = ∑ a_d T^d` be a power series in the
variables `T_i`, bounded on the polydisc of radii `r`, and let `g_i` be power series in the
variables `S_j` with zero constant terms, bounded on the polydisc of radii `ρ`, with sup norms
`|g_i|_ρ ≤ r_i`. The substitution `f(g) = ∑ a_d g^d` is Mathlib's `MvPowerSeries.subst`. Its
coefficient of exponent `u` is the finite sum `∑_d a_d [S^u] g^d`, and since
`|g^d|_ρ ≤ ∏ |g_i|_ρ^{d_i} ≤ r^d`, the ultrametric inequality gives `|f(g)|_ρ ≤ |f|_r`.

## Main results

* `Singularity.Polydisc.exists_gaussTerm_subst_le`: each term of `f(g)` is bounded by
  `v(a_d)` times a term of `g^d`, for some `d`.
* `Singularity.Polydisc.gaussNorm_subst_le`: `|f(g)|_ρ ≤ |f|_r`, and `f(g)` is bounded
  (`Singularity.Polydisc.IsGaussBounded.subst`).
* `Singularity.Polydisc.IsGaussRestricted.subst`: if `f` and the `g_i` are restricted, so is
  `f(g)`.
* `Singularity.Polydisc.eval_subst`: over a complete ultrametric field, `f(g)(x) = f(g(x))` at
  every point `x` of the polydisc of radii `ρ`, for restricted `f` and `g_i`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Filter Topology

namespace Singularity.Polydisc

section Bound

variable {A σ τ : Type*} [CommRing A] {v : MulRingSeminorm A} {r : σ → ℝ} {ρ : τ → ℝ}

theorem isGaussBounded_one (hρ : ∀ j, 0 < ρ j) : IsGaussBounded v ρ (1 : MvPowerSeries τ A) := by
  simpa using isGaussBounded_coe (v := v) hρ (1 : MvPolynomial τ A)

/-- A finite product of bounded series is bounded, with sup norm at most the product of the sup
norms. -/
theorem gaussNorm_prod_le (hv : IsNonarchimedean v) (hρ : ∀ j, 0 < ρ j) {ι : Type*}
    (s : Finset ι) {g : ι → MvPowerSeries τ A} (hg : ∀ i, IsGaussBounded v ρ (g i)) :
    IsGaussBounded v ρ (∏ i ∈ s, g i) ∧ gaussNorm v ρ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, gaussNorm v ρ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using isGaussBounded_one hρ, by simp [gaussNorm_one hρ]⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact ⟨(hg j).mul hv hρ ih.1, (gaussNorm_mul_le_of_isGaussBounded hv hρ (hg j) ih.1).trans
      (mul_le_mul_of_nonneg_left ih.2 (gaussNorm_nonneg _ _ _ fun a => apply_nonneg v a))⟩

theorem gaussNorm_pow_le (hv : IsNonarchimedean v) (hρ : ∀ j, 0 < ρ j)
    {g : MvPowerSeries τ A} (hg : IsGaussBounded v ρ g) (n : ℕ) :
    gaussNorm v ρ (g ^ n) ≤ gaussNorm v ρ g ^ n := by
  simpa using (gaussNorm_prod_le hv hρ (Finset.range n) (g := fun _ => g) fun _ => hg).2

/-- If the `g_i` are bounded with `|g_i|_ρ ≤ r_i`, then `g^d` is bounded with `|g^d|_ρ ≤ r^d`. -/
theorem gaussNorm_prod_pow_le (hv : IsNonarchimedean v) (hρ : ∀ j, 0 < ρ j)
    {g : σ → MvPowerSeries τ A} (hg : ∀ i, IsGaussBounded v ρ (g i))
    (hle : ∀ i, gaussNorm v ρ (g i) ≤ r i) (d : σ →₀ ℕ) :
    IsGaussBounded v ρ (d.prod fun s e => g s ^ e) ∧
      gaussNorm v ρ (d.prod fun s e => g s ^ e) ≤ d.prod (r · ^ ·) := by
  have h := gaussNorm_prod_le hv hρ d.support (g := fun i => g i ^ d i)
    fun i => (hg i).pow hv hρ (d i)
  refine ⟨h.1, h.2.trans (Finset.prod_le_prod₀ (fun i _ => gaussNorm_nonneg _ _ _
    fun a => apply_nonneg v a) fun i _ => (gaussNorm_pow_le hv hρ (hg i) (d i)).trans ?_)⟩
  exact pow_le_pow_left₀ (gaussNorm_nonneg _ _ _ fun a => apply_nonneg v a) (hle i) _

/-- Each term of `f(g)` is at most `v(a_d)` times the term of the same exponent of `g^d`, for
some `d`: the coefficient of `f(g)` is a finite sum, and `v` is ultrametric. -/
theorem exists_gaussTerm_subst_le (hv : IsNonarchimedean v) (hρ : ∀ j, 0 < ρ j)
    {g : σ → MvPowerSeries τ A} (hs : HasSubst g) (f : MvPowerSeries σ A) (u : τ →₀ ℕ) :
    ∃ d, gaussTerm v ρ (subst g f) u ≤
      v (coeff d f) * gaussTerm v ρ (d.prod fun s e => g s ^ e) u := by
  classical
  have hfin := coeff_subst_finite hs f u
  obtain ⟨d, -, hd⟩ := IsNonarchimedean.finset_image_add hv
    (g := fun d => coeff d f • coeff u (d.prod fun s e => g s ^ e)) (s := hfin.toFinset)
    fun x => by rw [map_zero]; exact apply_nonneg v x
  refine ⟨d, ?_⟩
  rw [gaussTerm, coeff_subst hs, finsum_eq_sum _ hfin, gaussTerm, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_radius_pos hρ u).le
  rwa [smul_eq_mul, map_mul] at hd

/-- The terms of `f(g)` are at most `|f|_r`. -/
theorem gaussTerm_subst_le (hv : IsNonarchimedean v) (hρ : ∀ j, 0 < ρ j)
    {g : σ → MvPowerSeries τ A} (hs : HasSubst g) (hg : ∀ i, IsGaussBounded v ρ (g i))
    (hle : ∀ i, gaussNorm v ρ (g i) ≤ r i) {f : MvPowerSeries σ A} (hf : IsGaussBounded v r f)
    (u : τ →₀ ℕ) : gaussTerm v ρ (subst g f) u ≤ gaussNorm v r f := by
  obtain ⟨d, hd⟩ := exists_gaussTerm_subst_le hv hρ hs f u
  have h := gaussNorm_prod_pow_le hv hρ hg hle d
  refine hd.trans (le_trans ?_ (hf.gaussTerm_le d))
  exact mul_le_mul_of_nonneg_left ((h.1.gaussTerm_le u).trans h.2) (apply_nonneg v _)

theorem IsGaussBounded.subst (hv : IsNonarchimedean v) (hρ : ∀ j, 0 < ρ j)
    {g : σ → MvPowerSeries τ A} (hs : HasSubst g) (hg : ∀ i, IsGaussBounded v ρ (g i))
    (hle : ∀ i, gaussNorm v ρ (g i) ≤ r i) {f : MvPowerSeries σ A} (hf : IsGaussBounded v r f) :
    IsGaussBounded v ρ (MvPowerSeries.subst g f) :=
  ⟨gaussNorm v r f, gaussTerm_subst_le hv hρ hs hg hle hf⟩

/-- `|f(g)|_ρ ≤ |f|_r` when the `g_i` have zero constant terms and `|g_i|_ρ ≤ r_i`. -/
theorem gaussNorm_subst_le (hv : IsNonarchimedean v) (hρ : ∀ j, 0 < ρ j)
    {g : σ → MvPowerSeries τ A} (hs : HasSubst g) (hg : ∀ i, IsGaussBounded v ρ (g i))
    (hle : ∀ i, gaussNorm v ρ (g i) ≤ r i) {f : MvPowerSeries σ A} (hf : IsGaussBounded v r f) :
    gaussNorm v ρ (subst g f) ≤ gaussNorm v r f :=
  gaussNorm_le_of_forall_le (gaussNorm_nonneg _ _ _ fun a => apply_nonneg v a)
    (gaussTerm_subst_le hv hρ hs hg hle hf)

/-- For restricted `f` and `g_i` with `|g_i|_ρ ≤ r_i`, only finitely many pairs `(d, u)` have
`v(a_d) v([S^u] g^d) ρ^u ≥ ε`. -/
theorem finite_setOf_le_mul_gaussTerm (hv : IsNonarchimedean v) (hρ : ∀ j, 0 < ρ j)
    {g : σ → MvPowerSeries τ A} (hg : ∀ i, IsGaussRestricted v ρ (g i))
    (hle : ∀ i, gaussNorm v ρ (g i) ≤ r i) {f : MvPowerSeries σ A}
    (hf : IsGaussRestricted v r f) {ε : ℝ} (hε : 0 < ε) :
    {p : (σ →₀ ℕ) × (τ →₀ ℕ) |
      ε ≤ v (coeff p.1 f) * gaussTerm v ρ (p.1.prod fun s e => g s ^ e) p.2}.Finite := by
  have hgb : ∀ i, IsGaussBounded v ρ (g i) := fun i => (hg i).isGaussBounded hρ
  have hfin : ∀ d : σ →₀ ℕ,
      {u | ε ≤ v (coeff d f) * gaussTerm v ρ (d.prod fun s e => g s ^ e) u}.Finite := by
    intro d
    have hA : IsGaussRestricted v ρ (d.prod fun s e => g s ^ e) :=
      Subring.prod_mem (gaussRestricted v hv ρ hρ) fun i _ => Subring.pow_mem _ (hg i) _
    rcases (apply_nonneg v (coeff d f)).eq_or_lt with h0 | hc
    · refine Set.finite_empty.subset fun u hu => ?_
      rw [Set.mem_ofPred_eq, ← h0, zero_mul] at hu
      exact absurd hu (not_le.2 hε)
    · exact (hA (ε / v (coeff d f)) (div_pos hε hc)).subset fun u hu => by
        rw [Set.mem_ofPred_eq, div_le_iff₀' hc]
        exact hu
  refine ((hf ε hε).biUnion fun d _ => (Set.finite_singleton d).prod (hfin d)).subset
    fun p hp => Set.mem_biUnion (x := p.1) ?_ ⟨rfl, hp⟩
  have h := gaussNorm_prod_pow_le hv hρ hgb hle p.1
  exact le_trans hp (mul_le_mul_of_nonneg_left ((h.1.gaussTerm_le p.2).trans h.2)
    (apply_nonneg v _))

/-- If `f` and the `g_i` are restricted, with zero constant terms and `|g_i|_ρ ≤ r_i`, then
`f(g)` is restricted. -/
theorem IsGaussRestricted.subst (hv : IsNonarchimedean v) (hρ : ∀ j, 0 < ρ j)
    {g : σ → MvPowerSeries τ A} (hs : HasSubst g) (hg : ∀ i, IsGaussRestricted v ρ (g i))
    (hle : ∀ i, gaussNorm v ρ (g i) ≤ r i) {f : MvPowerSeries σ A}
    (hf : IsGaussRestricted v r f) : IsGaussRestricted v ρ (MvPowerSeries.subst g f) :=
  fun ε hε => ((finite_setOf_le_mul_gaussTerm hv hρ hg hle hf hε).image Prod.snd).subset
    fun u hu => by
      obtain ⟨d, hd⟩ := exists_gaussTerm_subst_le hv hρ hs f u
      exact ⟨(d, u), le_trans hu hd, rfl⟩

end Bound

section Eval

variable {K σ τ : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : σ → ℝ} {ρ : τ → ℝ} {x : τ → K}

/-- The value at `x` of a finite product of restricted series is the product of the values. -/
theorem eval_prod (hρ : ∀ j, 0 < ρ j) {ι : Type*} (s : Finset ι) {g : ι → MvPowerSeries τ K}
    (hg : ∀ i, IsGaussRestricted (normSeminorm K) ρ (g i)) (hx : x ∈ polydisc ρ) :
    eval x (∏ i ∈ s, g i) = ∏ i ∈ s, eval x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, eval_mul hρ (hg j)
      (Subring.prod_mem (gaussRestricted _ isNonarchimedean_normSeminorm ρ hρ) fun i _ => hg i)
      hx, ih]

/-- `g^d(x) = g(x)^d`. -/
theorem eval_prod_pow (hρ : ∀ j, 0 < ρ j) {g : σ → MvPowerSeries τ K}
    (hg : ∀ i, IsGaussRestricted (normSeminorm K) ρ (g i)) (hx : x ∈ polydisc ρ) (d : σ →₀ ℕ) :
    eval x (d.prod fun s e => g s ^ e) = monomialValue (fun i => eval x (g i)) d := by
  rw [Finsupp.prod, eval_prod hρ d.support (g := fun i => g i ^ d i) (fun i =>
    Subring.pow_mem (gaussRestricted _ isNonarchimedean_normSeminorm ρ hρ) (hg i) _) hx]
  exact Finset.prod_congr rfl fun i _ => eval_pow hρ (hg i) hx (d i)

omit [CompleteSpace K] in
/-- The point `g(x)` lies in the polydisc of radii `r` when `|g_i|_ρ ≤ r_i`. -/
theorem eval_mem_polydisc_of_le (hρ : ∀ j, 0 < ρ j) {g : σ → MvPowerSeries τ K}
    (hg : ∀ i, IsGaussRestricted (normSeminorm K) ρ (g i))
    (hle : ∀ i, gaussNorm (normSeminorm K) ρ (g i) ≤ r i) (hx : x ∈ polydisc ρ) :
    (fun i => eval x (g i)) ∈ polydisc r :=
  fun i => (norm_eval_le hρ (hg i) hx).trans (hle i)

/-- `f(g)(x) = f(g(x))`: substitution followed by evaluation is evaluation at the value of the
substituted series, for restricted `f` and `g_i` with zero constant terms and `|g_i|_ρ ≤ r_i`. -/
theorem eval_subst (hρ : ∀ j, 0 < ρ j) {g : σ → MvPowerSeries τ K} (hs : HasSubst g)
    (hg : ∀ i, IsGaussRestricted (normSeminorm K) ρ (g i))
    (hle : ∀ i, gaussNorm (normSeminorm K) ρ (g i) ≤ r i) {f : MvPowerSeries σ K}
    (hf : IsGaussRestricted (normSeminorm K) r f) (hx : x ∈ polydisc ρ) :
    eval x (subst g f) = eval (fun i => eval x (g i)) f := by
  set F : (σ →₀ ℕ) → (τ →₀ ℕ) → K := fun d u =>
    coeff d f * evalTerm (d.prod fun s e => g s ^ e) x u with hFdef
  have hF : Summable (Function.uncurry F) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.eventually_cofinite.2 ((finite_setOf_le_mul_gaussTerm
      isNonarchimedean_normSeminorm hρ hg hle hf hε).subset fun p hp => ?_)
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_norm, not_lt] at hp ⊢
    refine hp.trans ?_
    simp only [Function.uncurry, hFdef, norm_mul, normSeminorm_apply]
    exact mul_le_mul_of_nonneg_left (norm_evalTerm_le hx _ _) (norm_nonneg _)
  have h1 : ∀ d, Summable (F d) := fun d => hF.prod_factor d
  have h2 : ∀ u, Summable fun d => F d u := fun u => hF.prod_symm.prod_factor u
  have hu : ∀ u, evalTerm (subst g f) x u = ∑' d, F d u := fun u => by
    have hfin := coeff_subst_finite hs f u
    simp only [smul_eq_mul] at hfin
    simp only [hFdef, evalTerm, ← mul_assoc]
    rw [tsum_mul_right, tsum_eq_finsum hfin, coeff_subst hs]
    simp only [smul_eq_mul]
  have hd : ∀ d, ∑' u, F d u = evalTerm f (fun i => eval x (g i)) d := fun d => by
    simp only [hFdef]
    rw [tsum_mul_left, evalTerm, ← eval_prod_pow hρ hg hx d]
    rfl
  rw [eval, tsum_congr hu, hF.tsum_comm' h1 h2, tsum_congr hd]
  rfl

end Eval

end Singularity.Polydisc
