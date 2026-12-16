/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCentreContinuity
import Singularity.Frames.CubeSkeletonTranslate
import Singularity.Frames.NonValuativePatching
import Singularity.Algebra.PBasisRing
import Singularity.Control.CrossingVisible
import Singularity.Control.Gauss
import Singularity.Control.TaylorMonomialBasic

/-!
# The monomial clause at an invariant point

Let `R` be a ring of characteristic `p` with a seminorm `v ≤ 1`, and `τ` a ring map to power series
over `R` in variables `X_a` with `τ(x_a) = x_a (1 + X_a)`, `τ(b_m) = b_m` and Taylor coefficients
bounded by `v`. This file is item 7d.3b2 of Statement P (issue #1432), the second part of the
monomial clause of Theorem 7.12.

* If `f = ∑_α g_α x^α` with `g_α ∈ R^p[b]` and exponents `α < p`, then `|f| = max_α |g_α| |x|^α`.
  Modulo the ideal of power series vanishing at all exponents below `p`, `τ(g)` is the constant
  `g` for `g ∈ R^p[b]`, so `τ(f) ≡ ∑_α g_α x^α ∏_a (1 + X_a)^(α_a)`. Reading off the coefficient of
  `X^α` after the substitution `X_a ↦ X_a - 1` gives `g_α x^α` as a combination of Taylor
  coefficients of `f` with integer coefficients, so `|g_α x^α| ≤ |f|`.
* At a point invariant under the unit Taylor ball, this applies to the local ring at the centre of
  a point over the rescaled point, for a log Taylor map and chart coordinates `x_a` that are
  monomials of the chart with standard exponents.

## Main results

* `Singularity.seminorm_eq_iSup_of_mem_frobeniusAdjoin`: the abstract monomial formula.
* `Singularity.IsLogTaylorMap.map_mono_of_coe_eq_single`: `τ(e^a) = e^a (1 + X_j)` when `a` is the
  `j`-th unit vector.
* `Singularity.LinkFrame.CubeFrame.IsUnitBallInvariantAt.seminorm_eq_iSup_pBasis`: the monomial
  formula at an invariant point.
* `Singularity.BethPoint.functionFieldValuation_rpowPos`: valuations at `w^s` are powers.
* `Singularity.LinkFrame.CubeFrame.functionFieldValuation_gaussExtOf_eq_iSup_of_rescale`: the
  homogeneous monomial formula at every radius.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPowerSeries

universe u

namespace Singularity

section Core

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- In characteristic `p`, `F^p - F(0)^p` vanishes at every exponent whose entries are below `p`:
`F - F(0)` is a sum `∑ X_i h_i`, so `F^p - F(0)^p = ∑ X_i^p h_i^p`. -/
theorem pow_sub_C_mem_lowVanishing {σ : Type*} [Fintype σ] (F : MvPowerSeries σ R) :
    F ^ p - C (constantCoeff F ^ p) ∈ lowVanishing (R := R) (id : σ → σ) p := by
  have : CharP (MvPowerSeries σ R) p := charP_of_injective_ringHom MvPowerSeries.C_injective p
  obtain ⟨h, hh, -⟩ := exists_eq_sum_X_mul (n := 0) (g := F - C (constantCoeff F)) fun d hd => by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hd
    rw [hd, coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_C, sub_self]
  rw [map_pow, ← sub_pow_char, hh, sum_pow_char]
  exact sum_mem fun i _ => by
    rw [mul_pow]
    exact Ideal.mul_mem_right _ _ (X_pow_mem_lowVanishing id p i)

/-- **The monomial formula.** Let `v ≤ 1` be a multiplicative seminorm on `R` of characteristic
`p`, and `τ` a ring map to power series over `R` with `τ(f)(0) = f`, `|coeff_d τ(f)| ≤ |f|`,
`τ(x_a) = x_a (1 + X_a)` and `τ(b_m) = b_m`. If `f = ∑_α g_α x^α` over the exponents `α < p` with
every `g_α` in `R^p[b]`, then `|f| = max_α |g_α| |x|^α`. -/
theorem seminorm_eq_iSup_of_mem_frobeniusAdjoin (v : MulRingSeminorm R) (hv : ∀ f, v f ≤ 1)
    {r s : ℕ} (τ : R →+* MvPowerSeries (Fin r) R) (hτ : ∀ f, constantCoeff (τ f) = f)
    (hc : ∀ f d, v (coeff d (τ f)) ≤ v f) (x : Fin r → R)
    (hx : ∀ a, τ (x a) = C (x a) * (1 + X a)) (b : Fin s → R) (hb : ∀ m, τ (b m) = C (b m))
    (G : (Fin r → Fin p) → R) (hG : ∀ α, G α ∈ frobeniusAdjoin p b) {f : R}
    (hf : f = ∑ α, G α * taylorMonomial x fun a => (α a : ℕ)) :
    v f = ⨆ α, v (G α) * ∏ a, v (x a) ^ (α a : ℕ) := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (by omega : p ≠ 1)
  have : NeZero p := ⟨by omega⟩
  obtain ⟨ν, hν⟩ : ∃ ν : (Fin r → Fin p) → Fin r →₀ ℕ, ∀ α a, ν α a = α a :=
    ⟨fun α => Finsupp.equivFunOnFinite.symm fun a => (α a : ℕ), fun _ _ => rfl⟩
  obtain ⟨box, hbox⟩ : ∃ box : Fin r →₀ ℕ, ∀ a, box a = p - 1 :=
    ⟨Finsupp.equivFunOnFinite.symm fun _ => p - 1, fun _ => rfl⟩
  let P : (Fin r → Fin p) → MvPolynomial (Fin r) R := fun α =>
    ∏ j, (MvPolynomial.C ((1 : Fin r → R) j) + MvPolynomial.X j) ^ ν α j
  have hB : ∀ α, MvPolynomial.bind₁ (fun j => MvPolynomial.X j - MvPolynomial.C ((1 : Fin r → R) j))
      (P α) = MvPolynomial.monomial (ν α) 1 := fun α => bind₁_prod_C_add_X 1 (ν α)
  have hPbox : ∀ α, ∀ m ∈ (P α).support, m ≤ box := fun α m hm =>
    (le_of_mem_support_prod_C_add_X 1 (ν α) hm).trans (Finsupp.le_def.mpr fun a => by
      rw [hν, hbox]; have := (α a).isLt; omega)
  have hτx : ∀ α, τ (taylorMonomial x fun a => (α a : ℕ)) =
      C (taylorMonomial x fun a => (α a : ℕ)) * (P α : MvPowerSeries (Fin r) R) := fun α => by
    have hcoe : ((P α : MvPolynomial (Fin r) R) : MvPowerSeries (Fin r) R) =
        ∏ j, (1 + X j) ^ (α j : ℕ) := by
      simp only [P]
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, map_add, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X,
        Pi.one_apply, map_one, hν]
    rw [hcoe]
    simp only [taylorMonomial, map_prod, map_pow, hx, mul_pow, Finset.prod_mul_distrib]
  -- the elements of `R^p[b]` are constants modulo the low vanishing ideal
  have hA : ∀ g ∈ frobeniusAdjoin p b, τ g - C g ∈ lowVanishing (R := R) id p := by
    rintro g ⟨c, rfl⟩
    have hbc : ∀ e : Fin s → ℕ, τ (taylorMonomial b e) = C (taylorMonomial b e) := fun e => by
      simp only [taylorMonomial, map_prod, map_pow, hb]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun e _ => ?_
    have h := pow_sub_C_mem_lowVanishing (p := p) (τ (c e))
    rw [hτ] at h
    rw [map_mul τ, hbc, map_mul C, ← sub_mul, map_pow τ]
    exact Ideal.mul_mem_right _ _ h
  have hmod : τ f - ∑ α, C (G α * taylorMonomial x fun a => (α a : ℕ)) *
      (P α : MvPowerSeries (Fin r) R) ∈ lowVanishing (R := R) id p := by
    rw [hf, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun α _ => ?_
    have h := Ideal.mul_mem_right (C (taylorMonomial x fun a => (α a : ℕ)) *
      (P α : MvPowerSeries (Fin r) R)) _ (hA _ (hG α))
    convert h using 1
    rw [map_mul, hτx, map_mul]
    ring
  -- reading off the coefficient of `X^α` after `X_a ↦ X_a - 1`
  have hext : ∀ α₀, extract (1 : Fin r → R) box (ν α₀) (τ f) =
      G α₀ * taylorMonomial x fun a => (α₀ a : ℕ) := fun α₀ => by
    have hF : ∀ α (m : Fin r →₀ ℕ), m ≤ box → coeff m (C (G α * taylorMonomial x fun a =>
        (α a : ℕ)) * (P α : MvPowerSeries (Fin r) R)) = (G α * taylorMonomial x fun a =>
          (α a : ℕ)) * (P α).coeff m := fun α m _ => by
      rw [coeff_C_mul, MvPolynomial.coeff_coe]
    rw [show extract (1 : Fin r → R) box (ν α₀) (τ f) = extract (1 : Fin r → R) box (ν α₀)
        (∑ α, C (G α * taylorMonomial x fun a => (α a : ℕ)) * (P α : MvPowerSeries (Fin r) R)) by
      rw [extract_apply, extract_apply]
      refine Finset.sum_congr rfl fun m hm => congrArg (· * _) ?_
      rw [← sub_eq_zero, ← map_sub]
      refine hmod m fun i => ?_
      have h := Finsupp.le_def.mp (Finset.mem_Iic.mp hm) i
      rw [hbox] at h
      show m i < p
      omega, map_sum, Finset.sum_eq_single α₀]
    · rw [extract_eq 1 box (ν α₀) (P α₀) (hPbox α₀) _ (hF α₀), hB, MvPolynomial.coeff_monomial]
      simp only [↓reduceIte, mul_one]
    · intro α _ hα
      have hne : ν α ≠ ν α₀ := fun h => hα (funext fun a => Fin.ext (by rw [← hν, ← hν, h]))
      rw [extract_eq 1 box (ν α₀) (P α) (hPbox α) _ (hF α), hB, MvPolynomial.coeff_monomial]
      simp only [hne, ↓reduceIte, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hle : ∀ α₀, v (extract (1 : Fin r → R) box (ν α₀) (τ f)) ≤ v f := fun α₀ => by
    rw [extract_apply]
    refine seminorm_sum_le hv _ _ (apply_nonneg v f) fun m _ => ?_
    rw [map_mul]
    calc _ ≤ v f * 1 := mul_le_mul (hc f m) (hv _) (apply_nonneg _ _) (apply_nonneg _ _)
      _ = v f := mul_one _
  have hval : ∀ α, v (G α * taylorMonomial x fun a => (α a : ℕ)) =
      v (G α) * ∏ a, v (x a) ^ (α a : ℕ) := fun α => by
    simp only [taylorMonomial, map_mul, map_prod, map_pow]
  refine le_antisymm ?_ (ciSup_le fun α => by rw [← hval, ← hext α]; exact hle α)
  rw [hf]
  refine seminorm_sum_le hv _ _ (Real.iSup_nonneg fun α => by rw [← hval]; exact apply_nonneg _ _)
    fun α _ => ?_
  rw [hval]
  exact le_ciSup (f := fun α => v (G α) * ∏ a, v (x a) ^ (α a : ℕ)) (Finite.bddAbove_range _) α

end Core

section Chart

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Ideal R} {Ch : LogChart R P} {s : ℕ}
  {b : Fin s → R} {τ : R →+* MvPowerSeries (Fin Ch.rank ⊕ Fin Ch.dim ⊕ Fin s) R}

/-- For a log Taylor map `τ`, a monomial `e^a` of the chart whose exponent is the `j`-th unit vector
satisfies `τ(e^a) = e^a (1 + X_j)`. -/
theorem IsLogTaylorMap.map_mono_of_coe_eq_single (hτ : IsLogTaylorMap Ch b τ) {a : Ch.monoid}
    {j : Fin Ch.rank} (ha : (a : Fin Ch.rank → ℤ) = Pi.single j 1) :
    τ (Ch.mono a) = C (Ch.mono a) * (1 + X (Sum.inl j)) := by
  rw [hτ.map_mono_eq, ha, coe_monoUnit_single]

end Chart

namespace BethPoint

variable {X : Scheme.{u}} [IsIntegral X]

/-- The valuation of the function field at `w^s` is the `s`-th power of the valuation at `w`. -/
theorem functionFieldValuation_rpowPos (w : BethPoint X) (hw : w.IsValuative) {s : ℝ} (hs : 0 < s)
    (q : X.functionField) :
    ((w.rpowPos s hs).functionFieldValuation (hw.rpowPos hs) q : ℝ) =
      (w.functionFieldValuation hw q : ℝ) ^ s := by
  obtain ⟨a, t, -, rfl⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk w.centre) q
  rw [map_div₀, map_div₀, NNReal.coe_div, NNReal.coe_div, functionFieldValuation_algebraMap,
    functionFieldValuation_algebraMap, Real.div_rpow (apply_nonneg _ _) (apply_nonneg _ _)]
  exact congr_arg₂ (· / ·) ((w.rpowPos s hs).functionFieldValuation_algebraMap _ a)
    ((w.rpowPos s hs).functionFieldValuation_algebraMap _ t)

end BethPoint

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var} {C : A.CubeFrame S}

/-- **The monomial clause at an invariant point (MC0).** Let `z` be invariant under the unit Taylor
ball of `Ξ`, `w'` a point over the rescaled point on a normalized blowup along `Ξ`, with a log chart,
lifts `b` of an absolute `p`-basis and a log Taylor map `τ` at its centre, and let the local ring
there have characteristic `p`. For elements `x_a` with `τ(x_a) = x_a (1 + X_a)`, every
`f = ∑_α g_α x^α` over the exponents `α < p` with every `g_α` in `R^p[b]` has
`|f|_w' = max_α |g_α|_w' |x|_w'^α`. -/
theorem IsUnitBallInvariantAt.seminorm_eq_iSup_pBasis {p : ℕ} [Fact p.Prime]
    {Ξ : C.frame.X.IdealSheafData} {z : C.frame.Link} (h : C.IsUnitBallInvariantAt p Ξ z)
    {Y : Scheme.{u}} {f : Y ⟶ C.frame.X} (hf : IsNormalizedBlowup f Ξ) {w' : BethPoint Y}
    (hw' : w'.LiesOver f (C.rescale z)) [CharP (Y.presheaf.stalk w'.centre) p]
    (Ch : LogChart (Y.presheaf.stalk w'.centre) (pullbackIdealAt f C.cubeBoundary w'.centre))
    {s : ℕ} (b : Fin s → Y.presheaf.stalk w'.centre)
    (hb : ∃ _ : ExpChar (ResidueField (Y.presheaf.stalk w'.centre)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m)))
    (τ : Y.presheaf.stalk w'.centre →+*
      MvPowerSeries (Fin Ch.rank ⊕ Fin Ch.dim ⊕ Fin s) (Y.presheaf.stalk w'.centre))
    (hτ : IsLogTaylorMap Ch b τ) (x : Fin Ch.rank → Y.presheaf.stalk w'.centre)
    (hx : ∀ a, τ (x a) = MvPowerSeries.C (x a) * (1 + MvPowerSeries.X (Sum.inl a)))
    (G : (Fin Ch.rank → Fin p) → Y.presheaf.stalk w'.centre) (hG : ∀ α, G α ∈ frobeniusAdjoin p b)
    {g : Y.presheaf.stalk w'.centre} (hg : g = ∑ α, G α * taylorMonomial x fun a => (α a : ℕ)) :
    w'.seminorm g = ⨆ α, w'.seminorm (G α) * ∏ a, w'.seminorm (x a) ^ (α a : ℕ) := by
  let e : Fin Ch.rank ↪ Fin Ch.rank ⊕ Fin Ch.dim ⊕ Fin s := Function.Embedding.inl
  have hZ : ∀ t, killCompl (R := Y.presheaf.stalk w'.centre) e (MvPowerSeries.X (Sum.inr t)) = 0 := fun t =>
    killCompl_X_eq_zero fun ⟨i, hi⟩ => Sum.inl_ne_inr hi
  refine seminorm_eq_iSup_of_mem_frobeniusAdjoin w'.seminorm w'.le_one
    ((killCompl e).toRingHom.comp τ) (fun r => ?_) (fun r d => h.2 Y f hf w' hw' Ch s b hb τ hτ r
      (d.embDomain e)) x (fun a => ?_) b (fun m => ?_) G hG hg
  · rw [← coeff_zero_eq_constantCoeff_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coeff_killCompl, Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply,
      hτ.constantCoeff_eq]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hx, map_mul, map_add,
      map_one, killCompl_C]
    exact congrArg (fun F => MvPowerSeries.C (x a) * (1 + F))
      (killCompl_X (R := Y.presheaf.stalk w'.centre) (e := e) a)
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hτ.map_pBasis,
      map_add, killCompl_C, hZ, add_zero]

/-- **The monomial clause at every radius (MCρ), homogeneous form.** If the monomial formula holds
over the rescaled `ζ_ρ₀` and `g`, `g_α`, `x_a` are `ι(c) t^n` of matching weights, it holds at `ζ_ρ`. -/
theorem functionFieldValuation_gaussExtOf_eq_iSup_of_rescale {p : ℕ} [NeZero p] {w : A.Link}
    (hw : w.toBethPoint.IsValuative) {ρ₀ ρ : Patching.Var → ℝ} (hρ₀ : ρ₀ ∈ cubeBox S)
    (hρ : ρ ∈ cubeBox S) {Ξ : C.frame.X.IdealSheafData} (hΞ : C.frame.IsStable Ξ) {Y : Scheme.{u}}
    [IsIntegral Y] {f : Y ⟶ C.frame.X} (hf : IsNormalizedBlowup f Ξ) {w' : BethPoint Y}
    (hw' : w'.LiesOver f (C.rescale (C.gaussExtOf w ρ₀ hρ₀))) {r : ℕ}
    (x : Fin r → Y.presheaf.stalk w'.centre) (G : (Fin r → Fin p) → Y.presheaf.stalk w'.centre)
    {g : Y.presheaf.stalk w'.centre}
    (h0 : w'.seminorm g = ⨆ α, w'.seminorm (G α) * ∏ a, w'.seminorm (x a) ^ (α a : ℕ))
    (cx : Fin r → A.X.functionField) (nx : Fin r → S → ℤ)
    (hxh : ∀ a, (blowupFieldEquiv hΞ hf).symm (algebraMap _ Y.functionField (x a)) =
      C.ι (cx a) * ∏ v, C.coordFn v ^ nx a v)
    (cG : (Fin r → Fin p) → A.X.functionField) (nG : (Fin r → Fin p) → S → ℤ)
    (hGh : ∀ α, (blowupFieldEquiv hΞ hf).symm (algebraMap _ Y.functionField (G α)) =
      C.ι (cG α) * ∏ v, C.coordFn v ^ nG α v)
    (cg : A.X.functionField) (ng : S → ℤ)
    (hgh : (blowupFieldEquiv hΞ hf).symm (algebraMap _ Y.functionField g) =
      C.ι cg * ∏ v, C.coordFn v ^ ng v)
    (hn : ∀ α, nG α + ∑ a, (α a : ℤ) • nx a = ng) :
    ((C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw ρ hρ)
      ((blowupFieldEquiv hΞ hf).symm (algebraMap _ Y.functionField g)) : ℝ) =
      ⨆ α, ((C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation
          (C.isValuative_gaussExtOf hw ρ hρ)
          ((blowupFieldEquiv hΞ hf).symm (algebraMap _ Y.functionField (G α))) : ℝ) *
        ∏ a, ((C.gaussExtOf w ρ hρ).toBethPoint.functionFieldValuation
          (C.isValuative_gaussExtOf hw ρ hρ)
          ((blowupFieldEquiv hΞ hf).symm (algebraMap _ Y.functionField (x a))) : ℝ) ^ (α a : ℕ) := by
  set e := blowupFieldEquiv hΞ hf
  set Q : Y.presheaf.stalk w'.centre → C.frame.X.functionField := fun y =>
    e.symm (algebraMap _ Y.functionField y) with hQ
  let V : ∀ σ : Patching.Var → ℝ, σ ∈ cubeBox S → C.frame.X.functionField → ℝ := fun σ hσ q =>
    (C.gaussExtOf w σ hσ).toBethPoint.functionFieldValuation (C.isValuative_gaussExtOf hw σ hσ) q
  let ab : A.X.functionField → ℝ := fun c => (w.toBethPoint.functionFieldValuation hw c : ℝ)
  let E : (Patching.Var → ℝ) → (S → ℤ) → ℝ := fun σ n => Real.exp (∑ v, (n v : ℝ) * σ v)
  let K : (Fin r → Fin p) → ℝ := fun α => ab (cG α) * ∏ a, ab (cx a) ^ (α a : ℕ)
  have hmono : ∀ σ hσ (c : A.X.functionField) (n : S → ℤ),
      V σ hσ (C.ι c * ∏ v, C.coordFn v ^ n v) = ab c * E σ n := fun σ hσ c n =>
    C.functionFieldValuation_gaussExtOf_monomial hw hσ c n
  have hterm : ∀ σ hσ α, V σ hσ (Q (G α)) * ∏ a, V σ hσ (Q (x a)) ^ (α a : ℕ) = K α * E σ ng := by
    intro σ hσ α
    simp only [hQ, hGh, hxh, hmono]
    have hE : E σ (nG α + ∑ a, (α a : ℤ) • nx a) =
        E σ (nG α) * ∏ a, E σ (nx a) ^ (α a : ℕ) := by
      simp only [E, ← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add]
      congr 1
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_sum, Int.cast_mul, Int.cast_natCast, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v _ => by ring)
    rw [← hn α, hE]
    simp only [K, mul_pow, Finset.prod_mul_distrib]
    ring
  have hlhs : ∀ σ hσ, V σ hσ (Q g) = ab cg * E σ ng := fun σ hσ => by simp only [hQ, hgh, hmono]
  have hEpos : ∀ σ n, 0 < E σ n := fun σ n => Real.exp_pos _
  have hK : ∀ α, 0 ≤ K α := fun α => mul_nonneg (NNReal.coe_nonneg _) (by positivity)
  set t := 1 / (1 + C.shift (C.gaussExtOf w ρ₀ hρ₀))
  have htp : 0 < t := by have := C.shift_nonneg (C.gaussExtOf w ρ₀ hρ₀); positivity
  have hz := C.isValuative_gaussExtOf hw ρ₀ hρ₀
  have hc : w'.comap f = (C.gaussExtOf w ρ₀ hρ₀).toBethPoint.rpowPos _ htp := hw'.eq_comap.symm
  have hv : (w'.comap f).IsValuative := by rw [hc]; exact hz.rpowPos htp
  have hval : ∀ y, w'.seminorm y = V ρ₀ hρ₀ (Q y) ^ t := fun y => by
    rw [← BethPoint.functionFieldValuation_comap_eq f w' hv
      (e : C.frame.X.functionField →+* Y.functionField)
      (fun a => blowupFieldEquiv_algebraMap hΞ hf w'.centre a) (Q y) y
      (e.apply_symm_apply _).symm,
      BethPoint.functionFieldValuation_congr hc hv (hz.rpowPos htp),
      BethPoint.functionFieldValuation_rpowPos]
  simp only [hval] at h0
  have hpow : ∀ α, V ρ₀ hρ₀ (Q (G α)) ^ t * ∏ a, (V ρ₀ hρ₀ (Q (x a)) ^ t) ^ (α a : ℕ) =
      (K α * E ρ₀ ng) ^ t := fun α => by
    have hV : ∀ q, 0 ≤ V ρ₀ hρ₀ q := fun q => NNReal.coe_nonneg _
    rw [← hterm ρ₀ hρ₀ α, Real.mul_rpow (hV _) (Finset.prod_nonneg fun a _ => pow_nonneg (hV _) _),
      ← Real.finsetProd_rpow _ _ fun a _ => pow_nonneg (hV _) _]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => Real.rpow_pow_comm (hV _) _ _)
  simp only [hpow, hlhs] at h0
  obtain ⟨α₀, hα₀⟩ := Finite.exists_max K
  have hsup : (⨆ α, (K α * E ρ₀ ng) ^ t) = (K α₀ * E ρ₀ ng) ^ t :=
    le_antisymm (ciSup_le fun α => Real.rpow_le_rpow (mul_nonneg (hK α) (hEpos _ _).le)
      (mul_le_mul_of_nonneg_right (hα₀ α) (hEpos _ _).le) htp.le)
      (le_ciSup (f := fun α => (K α * E ρ₀ ng) ^ t) (Finite.bddAbove_range _) α₀)
  rw [hsup, Real.rpow_left_inj (mul_nonneg (NNReal.coe_nonneg _) (hEpos _ _).le)
    (mul_nonneg (hK _) (hEpos _ _).le) htp.ne'] at h0
  have hcg : ab cg = K α₀ := mul_right_cancel₀ (hEpos _ _).ne' h0
  show V ρ hρ (Q g) = ⨆ α, V ρ hρ (Q (G α)) * ∏ a, V ρ hρ (Q (x a)) ^ (α a : ℕ)
  simp only [hterm ρ hρ, hlhs ρ hρ, hcg]
  exact le_antisymm (le_ciSup (f := fun α => K α * E ρ ng) (Finite.bddAbove_range _) α₀)
    (ciSup_le fun α => mul_le_mul_of_nonneg_right (hα₀ α) (hEpos _ _).le)

end LinkFrame.CubeFrame

end Singularity
