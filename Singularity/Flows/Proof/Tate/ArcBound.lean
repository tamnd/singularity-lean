/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.MvPowerSeries.Expand
import Singularity.Flows.Proof.Polydisc.SupNormValues
import Singularity.Flows.Proof.Tate.DistinguishedStep

/-!
# A radius bound for series that factor through a series in one variable

Part of item R-W of the plan for Statement F (issue #1434). Let `F` be a complete ultrametric field
of characteristic `p` that is large over a subfield `k`, `G` a bounded series in one variable
without constant term with a coefficient of norm above `|λ|`, and `A_l`, `O_l` series with
coefficients of norm at most `1`, where `A_l` has no constant term, takes equal values where `G`
does on the open unit disc, and equals `O_l(G / λ)` wherever `|G| < |λ|`. If a `p`-power of every
fibre-constant restricted series descends along every distinguished series (`FibreDescent`), the
coefficients `o_{l,e}` of the `O_l` decay at a common geometric rate: `|o_{l,e}| r^e ≤ ρ` for all
`l` and `e > 0`, with `r > 1` and `ρ < 1`.

## Main definitions

* `Singularity.Tate.FibreDescent`: some `p`-power of each restricted series that is constant on the
  fibres of a distinguished series `H` on the closed unit disc is a bounded series in `H`.

## Main results

* `Singularity.Tate.norm_coeff_rescale`: the coefficients of `f(cX)` are those of `f` times
  `c^|t|`.
* `Singularity.Tate.eval_rescale_const`: the value of `f(cX)` at `x` is the value of `f` at `c x`.
* `Singularity.Tate.isRestrictedSeries_rescale`: `f(cX)` is restricted when `f` is bounded and
  `|c| < 1`.
* `Singularity.Tate.exists_coeff_bound_of_fibreConst`: the geometric bound on the `o_{l,e}`.

## Proof

Pick `c` with `|c| < 1` close enough to `1` that `G'(X) = G(cX)` still has a coefficient of norm
above `|λ|`; `G'` is restricted. Among its coefficients of largest norm take the one `δ` of
largest degree `D`; then `H = δ⁻¹ G'` is distinguished of degree `D`, and its tail bound is the
largest norm below `|δ|` of a later coefficient of `G'`, or `|λ|`, divided by `|δ|`. The series
`f_l(X) = A_l(cX)` is restricted, has coefficients of norm at most `|c|`, and is constant on the
fibres of `H` on the closed disc. The descent gives a bounded `b` with `b(y) = f_l(μ)^(p^v)` over
each `|y| < 1`, so `|b| ≤ |c|^(p^v)`. Put `κ = λ / δ`. At `y = κ x` the point `cμ` has
`G(cμ) = λ x`, so `b(κ x) = O_l(x)^(p^v)` on the open disc and `b(κX) = O_l^(p^v)` as series.
In characteristic `p` the coefficient of `X^(p^v e)` on the right is `o_{l,e}^(p^v)`, which gives
`|o_{l,e}| ≤ |κ|^e |c|`. Take `r = |κ|⁻¹` and `ρ = |c|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity.Tate

open Polydisc

/-- **Fibre descent** in characteristic `p` over `F`: for every series `H` in one variable without
constant term that is distinguished of degree `D` with tail bound `0 < θ < 1`, and every restricted
`f` that takes equal values at points of the closed unit disc where `H` does, some `p^v`-th power
of `f` descends along `H` through a bounded series `b`: over every `|y| < 1` there is `μ` in the
closed unit disc with `H(μ) = y` and `b(y) = f(μ)^(p^v)`. -/
def FibreDescent (p : ℕ) (F : Type*) [NormedField F] [IsUltrametricDist F] : Prop :=
  ∀ (H : MvPowerSeries (Fin 1) F) (D : ℕ) (θ : ℝ), IsDistinguished H D θ → 0 < θ → θ < 1 →
    constantCoeff H = 0 → ∀ f : MvPowerSeries (Fin 1) F, IsRestrictedSeries f →
    (∀ μ μ' : Fin 1 → F, ‖μ 0‖ ≤ 1 → ‖μ' 0‖ ≤ 1 → eval μ H = eval μ' H → eval μ f = eval μ' f) →
    ∃ (v : ℕ) (b : MvPowerSeries (Fin 1) F), IsBoundedSeries b ∧ ∀ y : F, ‖y‖ < 1 →
      ∃ μ : Fin 1 → F, ‖μ 0‖ ≤ 1 ∧ eval μ H = y ∧ eval (fun _ => y) b = eval μ f ^ p ^ v

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {p : ℕ}

omit [IsUltrametricDist F] [CompleteSpace F] in
/-- Substituting `cX` multiplies the coefficient of `X^t` by `c^|t|`, in norm. -/
theorem norm_coeff_rescale {σ : Type*} (c : F) (f : MvPowerSeries σ F) (t : σ →₀ ℕ) :
    ‖coeff t (rescale (fun _ => c) f)‖ = ‖c‖ ^ t.degree * ‖coeff t f‖ := by
  simp only [coeff_rescale, norm_mul, norm_pow, Finsupp.prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]

omit [IsUltrametricDist F] [CompleteSpace F] in
/-- The value of `f(cX)` at `x` is the value of `f` at `c x`. -/
theorem eval_rescale_const {σ : Type*} (c : F) (x : σ → F) (f : MvPowerSeries σ F) :
    eval x (rescale (fun _ => c) f) = eval (c • x) f := by
  unfold eval
  refine tsum_congr fun t => ?_
  simp only [evalTerm, Polydisc.monomialValue, coeff_rescale, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finsupp.prod_mul]
  ring

omit [IsUltrametricDist F] [CompleteSpace F] in
/-- For `|c| < 1` and a bounded series `f` in finitely many variables, `f(cX)` is restricted. -/
theorem isRestrictedSeries_rescale {σ : Type*} [Finite σ] {c : F} (hc : ‖c‖ < 1)
    {f : MvPowerSeries σ F} (hf : IsBoundedSeries f) :
    IsRestrictedSeries (rescale (fun _ => c) f) := by
  have h := hf.isGaussRestricted_mul_radius (norm_nonneg c) hc
  refine isRestrictedSeries_iff.2 fun ε hε => (h ε hε).subset fun t ht => ?_
  have ht' : ε ≤ ‖coeff t (rescale (fun _ => c) f)‖ := ht
  show ε ≤ gaussTerm (normSeminorm F) (fun i => ‖c‖ * (1 : σ → ℝ) i) f t
  rwa [gaussTerm_mul_radius, gaussTerm_normSeminorm_one, ← norm_coeff_rescale]

/-- Let `G` be a bounded series in one variable without constant term with a coefficient of norm
above `|λ|`, and `A_l`, `O_l` series with coefficients of norm at most `1`, where `A_l` has no
constant term, `A_l` takes equal values where `G` does on the open unit disc, and
`A_l = O_l(G / λ)` where `|G| < |λ|`. Under fibre descent there are `r > 1` and `ρ < 1` with
`|o_{l,e}| r^e ≤ ρ` for every coefficient `o_{l,e}` of `X^e`, `e > 0`, of every `O_l`. -/
theorem exists_coeff_bound_of_fibreConst {k : Type*} [Field k] [Algebra k F] [CharP F p]
    [Fact p.Prime] (hF : IsLargeValuedField k (NormedField.valuation (K := F)))
    (hD : FibreDescent p F) {ι : Type*} {lam : F} (hlam : lam ≠ 0)
    {G : MvPowerSeries (Fin 1) F} (hGb : IsBoundedSeries G) (hG0 : constantCoeff G = 0)
    (hGd : ∃ u, ‖lam‖ < ‖coeff u G‖) {A O : ι → MvPowerSeries (Fin 1) F}
    (hA : ∀ l u, ‖coeff u (A l)‖ ≤ 1) (hA0 : ∀ l, constantCoeff (A l) = 0)
    (hO : ∀ l u, ‖coeff u (O l)‖ ≤ 1)
    (hF1 : ∀ z z' : Fin 1 → F, ‖z 0‖ < 1 → ‖z' 0‖ < 1 → eval z G = eval z' G →
      ∀ l, eval z (A l) = eval z' (A l))
    (hF2 : ∀ z : Fin 1 → F, ‖z 0‖ < 1 → ‖eval z G‖ < ‖lam‖ →
      ∀ l, eval z (A l) = eval (fun _ => eval z G / lam) (O l)) :
    ∃ r ρ : ℝ≥0, 1 < r ∧ ρ < 1 ∧ ∀ l e, 0 < e →
      ‖coeff (Finsupp.single 0 e) (O l)‖ * (r : ℝ) ^ e ≤ ρ := by
  classical
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨u0, hu0⟩ := hGd
  have hlam0 : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  have hGu0 : 0 < ‖coeff u0 G‖ := hlam0.trans hu0
  have hN : u0.degree ≠ 0 := fun h => by
    rw [Finsupp.degree_eq_zero_iff] at h
    rw [h, coeff_zero_eq_constantCoeff_apply, hG0, norm_zero] at hGu0
    exact lt_irrefl 0 hGu0
  -- the radius `|c|`, with `|c|^|u0| = t` between `|λ| / |g_u0|` and `1`
  obtain ⟨t, hqt, ht1⟩ := exists_between ((div_lt_one hGu0).2 hu0)
  have ht0 : 0 < t := (div_pos hlam0 hGu0).trans hqt
  obtain ⟨c, hc⟩ := hF.surjective (NNReal.mk (t ^ ((u0.degree : ℝ)⁻¹)) (Real.rpow_nonneg ht0.le _))
  have hcn : ‖c‖ = t ^ ((u0.degree : ℝ)⁻¹) := by
    rw [← coe_nnnorm, ← NormedField.valuation_apply, hc, NNReal.coe_mk]
  have hc1 : ‖c‖ < 1 := by
    rw [hcn]
    exact Real.rpow_lt_one ht0.le ht1 (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)))
  have hcN : ‖c‖ ^ u0.degree = t := by rw [hcn]; exact Real.rpow_inv_natCast_pow ht0.le hN
  obtain ⟨G', hG'⟩ : ∃ G', rescale (fun _ => c) G = G' := ⟨_, rfl⟩
  have hG'r : IsRestrictedSeries G' := by rw [← hG']; exact isRestrictedSeries_rescale hc1 hGb
  have hG'n : ∀ u, ‖coeff u G'‖ = ‖c‖ ^ u.degree * ‖coeff u G‖ := fun u => by
    rw [← hG', norm_coeff_rescale]
  have hu0' : ‖lam‖ < ‖coeff u0 G'‖ := by rw [hG'n, hcN]; exact (div_lt_iff₀ hGu0).1 hqt
  -- the dominant coefficient `δ` of `G'`, of largest degree among those of largest norm
  have hS := isRestrictedSeries_iff.1 hG'r ‖lam‖ hlam0
  have hmem : ∀ u, u ∈ hS.toFinset ↔ ‖lam‖ ≤ ‖coeff u G'‖ := fun u => hS.mem_toFinset
  obtain ⟨u1, hu1S, hu1⟩ :=
    hS.toFinset.exists_max_image (fun u => ‖coeff u G'‖) ⟨u0, (hmem u0).2 hu0'.le⟩
  obtain ⟨u2, hu2S, hu2⟩ := Finset.exists_max_image
    (hS.toFinset.filter fun u => ‖coeff u G'‖ = ‖coeff u1 G'‖) (· 0)
    ⟨u1, Finset.mem_filter.2 ⟨hu1S, rfl⟩⟩
  obtain ⟨-, hu21⟩ := Finset.mem_filter.1 hu2S
  obtain ⟨δ, hδ⟩ : ∃ δ, coeff u2 G' = δ := ⟨_, rfl⟩
  have hM : ∀ u, ‖coeff u G'‖ ≤ ‖δ‖ := fun u => by
    rw [← hδ, hu21]
    by_cases hu : ‖lam‖ ≤ ‖coeff u G'‖
    · exact hu1 u ((hmem u).2 hu)
    · exact (not_le.1 hu).le.trans ((hmem u1).1 hu1S)
  have hlamδ : ‖lam‖ < ‖δ‖ := hu0'.trans_le (hM u0)
  have hδ0 : 0 < ‖δ‖ := hlam0.trans hlamδ
  have hδne : δ ≠ 0 := norm_pos_iff.1 hδ0
  have htail : ∀ u : Fin 1 →₀ ℕ, u2 0 < u 0 → ‖coeff u G'‖ < ‖δ‖ := fun u hu => by
    refine (hM u).lt_of_ne fun h => (hu2 u (Finset.mem_filter.2 ⟨(hmem u).2 ?_, ?_⟩)).not_gt hu
    · rw [h]; exact hlamδ.le
    · rw [h, ← hδ, hu21]
  -- the tail bound `θ`: the largest of `|λ|` and the later coefficients above `|λ|`
  obtain ⟨θ, hθl, hθT, hθ1⟩ : ∃ θ : ℝ, ‖lam‖ ≤ θ ∧
      (∀ u : Fin 1 →₀ ℕ, u2 0 < u 0 → ‖coeff u G'‖ ≤ θ) ∧ θ < ‖δ‖ := by
    let T := insert ‖lam‖ ((hS.toFinset.filter fun u => u2 0 < u 0).image fun u => ‖coeff u G'‖)
    refine ⟨T.max' (Finset.insert_nonempty _ _), T.le_max' _ (Finset.mem_insert_self _ _),
      fun u hu => ?_, (Finset.max'_lt_iff _ _).2 fun y hy => ?_⟩
    · by_cases hl : ‖lam‖ ≤ ‖coeff u G'‖
      · exact T.le_max' _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(hmem u).2 hl, hu⟩)))
      · exact (not_le.1 hl).le.trans (T.le_max' _ (Finset.mem_insert_self _ _))
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hlamδ
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
        exact htail u (Finset.mem_filter.1 hu).2
  -- the distinguished series `H = δ⁻¹ G'`
  obtain ⟨H, hH⟩ : ∃ H, C δ⁻¹ * G' = H := ⟨_, rfl⟩
  have hHn : ∀ u, ‖coeff u H‖ = ‖coeff u G'‖ / ‖δ‖ := fun u => by
    rw [← hH, coeff_C_mul, norm_mul, norm_inv, inv_mul_eq_div]
  have hH0 : constantCoeff H = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← norm_eq_zero, hHn, hG'n,
      coeff_zero_eq_constantCoeff_apply, hG0, norm_zero, mul_zero, zero_div]
  have hHev : ∀ μ : Fin 1 → F, eval (c • μ) G = δ * eval μ H := fun μ => by
    rw [← hH, eval_C_mul, mul_inv_cancel_left₀ hδne, ← hG', eval_rescale_const]
  have hHd : IsDistinguished H (u2 0) (θ / ‖δ‖) := by
    refine ⟨isRestrictedSeries_iff.2 fun ε hε => (isRestrictedSeries_iff.1 hG'r (ε * ‖δ‖)
      (mul_pos hε hδ0)).subset fun u hu => ?_, fun u => ?_, ?_, ?_, fun u hu => ?_⟩
    · have hu' : ε ≤ ‖coeff u H‖ := hu
      rw [hHn, le_div_iff₀ hδ0] at hu'
      exact hu'
    · rw [hHn]; exact div_le_one_of_le₀ (hM u) hδ0.le
    · rw [hH0, norm_zero]; exact one_pos
    · rw [single_zero_apply, ← hH, coeff_C_mul, hδ, inv_mul_cancel₀ hδne]
    · rw [hHn]; exact div_le_div_of_nonneg_right (hθT u hu) hδ0.le
  -- the scale `κ = δ⁻¹ λ` of the descended series
  have hκ : ‖δ⁻¹ * lam‖ = ‖lam‖ / ‖δ‖ := by rw [norm_mul, norm_inv, inv_mul_eq_div]
  have hκ0 : 0 < ‖δ⁻¹ * lam‖ := by rw [hκ]; exact div_pos hlam0 hδ0
  have hκ1 : ‖δ⁻¹ * lam‖ < 1 := by rw [hκ]; exact (div_lt_one hδ0).2 hlamδ
  have hlt : ∀ ν : Fin 1 → F, ‖ν 0‖ ≤ 1 → ‖(c • ν) 0‖ < 1 := fun ν hν => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg c) hν).trans_lt hc1
  refine ⟨‖δ⁻¹ * lam‖₊⁻¹, ‖c‖₊, ?_, ?_, fun l e _ => ?_⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_one, NNReal.coe_inv, coe_nnnorm]
    exact (one_lt_inv₀ hκ0).2 hκ1
  · rw [← NNReal.coe_lt_coe, NNReal.coe_one, coe_nnnorm]
    exact hc1
  -- descend `f = A_l(cX)` along `H`
  obtain ⟨f, hf⟩ : ∃ f, rescale (fun _ => c) (A l) = f := ⟨_, rfl⟩
  have hAb : IsBoundedSeries (A l) := isBoundedSeries_iff.2 ⟨1, hA l⟩
  have hOb : IsBoundedSeries (O l) := isBoundedSeries_iff.2 ⟨1, hO l⟩
  have hfr : IsRestrictedSeries f := by rw [← hf]; exact isRestrictedSeries_rescale hc1 hAb
  have hfs : supNorm f ≤ ‖c‖ := supNorm_le (norm_nonneg c) fun u => by
    rw [← hf, norm_coeff_rescale]
    rcases eq_or_ne u 0 with rfl | hu
    · rw [coeff_zero_eq_constantCoeff_apply, hA0, norm_zero, mul_zero]
      exact norm_nonneg c
    · exact (mul_le_of_le_one_right (by positivity) (hA l u)).trans (pow_le_of_le_one
        (norm_nonneg c) hc1.le ((Finsupp.degree_eq_zero_iff u).not.2 hu))
  have hfib : ∀ μ μ' : Fin 1 → F, ‖μ 0‖ ≤ 1 → ‖μ' 0‖ ≤ 1 → eval μ H = eval μ' H →
      eval μ f = eval μ' f := fun μ μ' hμ hμ' h => by
    rw [← hf, eval_rescale_const, eval_rescale_const]
    exact hF1 _ _ (hlt μ hμ) (hlt μ' hμ') (by rw [hHev, hHev, h]) l
  obtain ⟨v, b, hb, hbv⟩ := hD H (u2 0) (θ / ‖δ‖) hHd (div_pos (hlam0.trans_le hθl) hδ0)
    ((div_lt_one hδ0).2 hθ1) hH0 f hfr hfib
  have hbs : ∀ y : F, ‖y‖ < 1 → ‖eval (fun _ => y) b‖ ≤ ‖c‖ ^ p ^ v := fun y hy => by
    obtain ⟨μ, hμ1, -, hμb⟩ := hbv y hy
    rw [hμb, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_eval_le_supNorm (fun i => ?_)
      hfr.isBoundedSeries).trans hfs) _
    rwa [Fin.fin_one_eq_zero i]
  -- `b(κ x) = O_l(x)^(p^v)` on the open disc
  have hid : ∀ x : F, ‖x‖ < 1 →
      eval (fun _ => δ⁻¹ * lam * x) b = eval (fun _ => x) (O l) ^ p ^ v := fun x hx => by
    have hκx : ‖δ⁻¹ * lam * x‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right hκ0.le hx.le).trans_lt hκ1
    obtain ⟨μ, hμ1, hμ, hμb⟩ := hbv _ hκx
    have hE : eval (c • μ) G = lam * x := by
      rw [hHev, hμ, mul_assoc, mul_inv_cancel_left₀ hδne]
    have hEl : ‖eval (c • μ) G‖ < ‖lam‖ := by
      rw [hE, norm_mul]; exact mul_lt_of_lt_one_right hlam0 hx
    rw [hμb, ← hf, eval_rescale_const, hF2 _ (hlt μ hμ1) hEl l, hE, mul_div_cancel_left₀ x hlam]
  have hbκ : IsBoundedSeries (rescale (fun _ => δ⁻¹ * lam) b) :=
    (isRestrictedSeries_rescale hκ1 hb).isBoundedSeries
  have hser : rescale (fun _ => δ⁻¹ * lam) b = O l ^ p ^ v := sub_eq_zero.1 <|
    eq_zero_of_forall_eval_eq_zero hF (hbκ.sub (hOb.pow _)) fun z hz => by
      have hz' : z = fun _ => z 0 := funext fun i => congrArg z (Subsingleton.elim i 0)
      rw [eval_sub_of_isBoundedSeries hz hbκ (hOb.pow _), eval_pow_of_isBoundedSeries hz hOb,
        eval_rescale_const, hz', ← hid _ (hz 0)]
      exact sub_eq_zero.2 rfl
  have hbsup : supNorm b ≤ ‖c‖ ^ p ^ v := by
    rw [supNorm_eq_iSup_norm_eval hF hb]
    refine Real.iSup_le (fun z => ?_) (by positivity)
    have hz' : z.1 = fun _ => z.1 0 := funext fun i => congrArg z.1 (Subsingleton.elim i 0)
    rw [hz']
    exact hbs _ (z.2 0)
  -- compare the coefficients of `X^(p^v e)` with Frobenius
  have hcoeff : coeff (p ^ v • Finsupp.single 0 e) (O l ^ p ^ v) =
      coeff (Finsupp.single 0 e) (O l) ^ p ^ v := by
    rw [← map_iterateFrobenius_expand p hp (O l) v, coeff_map, coeff_expand_smul,
      iterateFrobenius_def]
  have hle : ‖coeff (Finsupp.single 0 e) (O l)‖ ^ p ^ v ≤ (‖δ⁻¹ * lam‖ ^ e * ‖c‖) ^ p ^ v := by
    rw [← norm_pow, ← hcoeff, ← hser, norm_coeff_rescale, Finsupp.smul_single, smul_eq_mul,
      Finsupp.degree_single, mul_pow, ← pow_mul, mul_comm e]
    exact mul_le_mul_of_nonneg_left ((norm_coeff_le_supNorm hb _).trans hbsup) (by positivity)
  have h1 := le_of_pow_le_pow_left₀ (pow_ne_zero v hp) (by positivity) hle
  rw [NNReal.coe_inv, coe_nnnorm, coe_nnnorm, inv_pow, ← div_eq_mul_inv,
    div_le_iff₀ (pow_pos hκ0 e), mul_comm ‖c‖]
  exact h1

end Singularity.Tate
