/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussCompare
import Singularity.Frames.CubeLogRegular
import Singularity.Frames.WallHomChart

/-!
# Leading forms on a product chart

This file collects the ring level steps of the condition (W0) at a Gauss point, the step (G.4b) of the plan for Statement P(a) (item PC.5c.2 of issue #1432). There `GaussChoice.dz_mem_unitDegrees` is applied to two choices of Gauss data: `c₁` on a normalized blowup `ρ : Z ⟶ X_T` along `Ξ`, and `c₂` on the base change `Y = Y₀ ×_{X_S} X_T` of a normalized blowup `f₀ : Y₀ ⟶ X_S`, whose chart is a product (`Restricts.exists_gaussChoice_prod`).

* **Division of fractions** (`WallQuotient.isFrac_div_of_mul_eq_of_isFrac`): if `κ t^m` and `ν t^n` are fractions of `D_y` with `κ ≠ 0` and `κ t^m x = ν t^n`, then `x` is the fraction `(ν / κ) t^(n - m)`. This extends `isFrac_div_of_mul_eq` from elements of `D` to fractions.
* **A retraction of the local ring of an affine space** (`exists_stalk_retraction`): if `W = 𝔸^n_V` locally and the coordinates `t_v` lie in the maximal ideal at `w`, then `t_v ↦ 0` extends to a retraction `𝒪_{W,w} → 𝒪_{V,p(w)}` of the stalk map of `p`. It is the lift through the localization of the constant coefficient map of `𝒪_{V,p(w)}[t]`.
* **Leading forms on a product chart** (`LogChart.exists_lead_prod`): let the chart `C₂` of `R₂` be a product `ℕ^V × Q₀` of the chart `C₀` of `R₀`, with monomial `j(e^c) t^b` at `(b, c)`, along a map `j : R₀ → R₂` with a retraction `r` killing the `t_v`. For a positive form `μ` and `z ≠ 0` in `R₀`, the element `j(z) t^b` has a leading part along `μ` supported on monomials of `t`-degree `b`.
* **Stalk maps and the comparison map** (`GaussChoice.stalkHom_stalkMap`): the map `φ` of `GaussChoice.stalkHom` carries the stalk map of `c₂` to the stalk map of `c₁`.

## Main results

* `Singularity.WallQuotient.isFrac_div_of_mul_eq_of_isFrac`
* `Singularity.exists_stalk_retraction`
* `Singularity.LogChart.exists_lead_prod`
* `Singularity.GaussChoice.stalkHom_stalkMap`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped LaurentPolynomial

universe u

namespace Singularity

namespace WallQuotient

open LaurentPolynomial

variable {F : Type*} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]

/-- **Division of fractions.** If `μ t^m` and `ν t^n` are fractions of `D_y` for a graded `D`, `μ ≠ 0`, and `μ t^m x = ν t^n` in `D_y`, then `(ν / μ) t^(n - m)` is a fraction equal to `x`. Clearing the homogeneous denominators `c t^e` and `c' t^e'` reduces this to `isFrac_div_of_mul_eq`. -/
theorem isFrac_div_of_mul_eq_of_isFrac (hD : IsGraded D) {μ ν : F} {m n : ℤ}
    (hM : IsFrac D y μ m) (hN : IsFrac D y ν n) (hμ : μ ≠ 0) {x : Localization.AtPrime y}
    (hx : frac D y μ m * x = frac D y ν n) :
    IsFrac D y (ν / μ) (n - m) ∧ frac D y (ν / μ) (n - m) = x := by
  obtain ⟨s, hs, c, e, hsc, hcm⟩ := id hM
  obtain ⟨s', hs', c', e', hsc', hcn⟩ := id hN
  have hc0 : ∀ {s : D} {c : F} {e : ℤ}, s ∉ y → (s : F[T;T⁻¹]) = C c * T e → c ≠ 0 := by
    rintro s c e hs hsc rfl
    refine hs ?_
    rw [show s = 0 from Subtype.ext (by simp [hsc])]
    exact y.zero_mem
  have hc := hc0 hs hsc
  have hc' := hc0 hs' hsc'
  have hS : IsFrac D y c e := isFrac_of_mem (hsc ▸ s.2)
  have hS' : IsFrac D y c' e' := isFrac_of_mem (hsc' ▸ s'.2)
  have hM' : C (c' * (c * μ)) * T (e' + (e + m)) ∈ D := by
    have := D.mul_mem (hsc' ▸ s'.2) hcm
    rwa [C_mul_T_mul_C_mul_T] at this
  have hN' : C (c * (c' * ν)) * T (e + (e' + n)) ∈ D := by
    have := D.mul_mem (hsc ▸ s.2) hcn
    rwa [C_mul_T_mul_C_mul_T] at this
  have hx' : frac D y (c' * (c * μ)) (e' + (e + m)) * x = frac D y (c * (c' * ν)) (e + (e' + n)) := by
    rw [← frac_mul hS' (hS.mul hM), ← frac_mul hS hM, ← frac_mul hS (hS'.mul hN),
      ← frac_mul hS' hN]
    calc frac D y c' e' * (frac D y c e * frac D y μ m) * x
        = frac D y c e * (frac D y c' e' * (frac D y μ m * x)) := by ring
      _ = _ := by rw [hx]
  obtain ⟨h1, h2⟩ := isFrac_div_of_mul_eq hD hM' hN' (mul_ne_zero hc' (mul_ne_zero hc hμ)) hx'
  have hr : c * (c' * ν) / (c' * (c * μ)) = ν / μ := by
    field_simp
  have he : e + (e' + n) - (e' + (e + m)) = n - m := by ring
  rw [hr, he] at h1 h2
  exact ⟨h1, h2⟩

end WallQuotient

/-- **A retraction of the local ring of an affine space.** Let `W` be the base change of `𝔸^n_Z ⟶ Z` along `V ⟶ Z`, with maps `a : W ⟶ 𝔸^n_Z` and `p : W ⟶ V`, and let the coordinates `t_v` lie in the maximal ideal of `𝒪_{W,w}`. Then there is a ring map `r : 𝒪_{W,w} → 𝒪_{V,p(w)}` with `r ∘ p^* = id` and `r(t_v) = 0`. The local ring `𝒪_{W,w}` is the localization of `𝒪_{V,p(w)}[t]` at the inverse image of its maximal ideal, and `r` is the lift of the constant coefficient map: an element outside that prime has a unit constant coefficient, since it differs from its constant coefficient by an element of the ideal of the `t_v`. -/
theorem exists_stalk_retraction {n : Type u} {W V Z : Scheme.{u}} {a : W ⟶ 𝔸(n; Z)}
    {p : W ⟶ V} {g : V ⟶ Z} (h : IsPullback a p (𝔸(n; Z) ↘ Z) g) (w : W)
    (hm : ∀ v, W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v)) ∈
      maximalIdeal (W.presheaf.stalk w)) :
    ∃ r : W.presheaf.stalk w →+* V.presheaf.stalk (p w), (∀ x, r ((p.stalkMap w).hom x) = x) ∧
      ∀ v, r (W.presheaf.germ ⊤ w trivial (a.appTop (AffineSpace.coord Z v))) = 0 := by
  classical
  let := (pullbackStalkHom a p w).toAlgebra
  have := isLocalization_stalk_of_isPullback h w
  have hsub : ∀ f, pullbackStalkHom a p w f -
      pullbackStalkHom a p w (MvPolynomial.C (MvPolynomial.constantCoeff f)) ∈
        maximalIdeal (W.presheaf.stalk w) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C x => simp
    | add f f' hf hf' =>
      simp only [map_add]
      rw [add_sub_add_comm]
      exact add_mem hf hf'
    | mul_X f v hf =>
      rw [map_mul, map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (by rw [pullbackStalkHom_X]; exact hm v)
  have hunit : ∀ f ∈ ((maximalIdeal (W.presheaf.stalk w)).comap
      (pullbackStalkHom a p w)).primeCompl, IsUnit (MvPolynomial.constantCoeff f) := by
    intro f hf
    by_contra hu
    refine hf ?_
    change pullbackStalkHom a p w f ∈ maximalIdeal (W.presheaf.stalk w)
    have hC : pullbackStalkHom a p w (MvPolynomial.C (MvPolynomial.constantCoeff f)) ∈
        maximalIdeal (W.presheaf.stalk w) := by
      rw [pullbackStalkHom_C]
      exact map_nonunit _ _ ((mem_maximalIdeal _).2 hu)
    simpa using add_mem (hsub f) hC
  have hunit' : ∀ f : ((maximalIdeal (W.presheaf.stalk w)).comap
      (pullbackStalkHom a p w)).primeCompl,
      IsUnit (MvPolynomial.constantCoeff (f : MvPolynomial n (V.presheaf.stalk (p w)))) :=
    fun f => hunit f f.2
  refine ⟨IsLocalization.lift (S := W.presheaf.stalk w) hunit', fun x => ?_, fun v => ?_⟩
  · have := IsLocalization.lift_eq (S := W.presheaf.stalk w) hunit' (MvPolynomial.C x)
    rwa [RingHom.algebraMap_toAlgebra, pullbackStalkHom_C, MvPolynomial.constantCoeff_C] at this
  · have := IsLocalization.lift_eq (S := W.presheaf.stalk w) hunit' (MvPolynomial.X v)
    rwa [RingHom.algebraMap_toAlgebra, pullbackStalkHom_X, MvPolynomial.constantCoeff_X] at this

namespace LogChart

section Product

variable {R₀ R₂ : Type u} [CommRing R₀] [IsLocalRing R₀] [CommRing R₂] [IsLocalRing R₂]
  {P₀ : Ideal R₀} {P₂ : Ideal R₂} {C₀ : LogChart R₀ P₀} {C₂ : LogChart R₂ P₂} {V : Type*}
  [Fintype V] {j : R₀ →+* R₂} {t : V → R₂} {ψ : C₂.monoid ≃+ (V →₀ ℕ) × C₀.monoid}

omit [Fintype V] in
/-- A form `μ` on a product chart `ℕ^V × Q₀` restricts to a form `μ₀` on `Q₀`. -/
theorem exists_dotProduct_eq_prod (ψ : C₂.monoid ≃+ (V →₀ ℕ) × C₀.monoid)
    (μ : Fin C₂.rank → ℤ) : ∃ μ₀ : Fin C₀.rank → ℤ, ∀ a : C₀.monoid,
      μ₀ ⬝ᵥ (a : Fin C₀.rank → ℤ) = μ ⬝ᵥ ((ψ.symm (0, a) : C₂.monoid) : Fin C₂.rank → ℤ) :=
  exists_dotProduct_eq_of_closure_eq_top C₀.isToric.closure_eq_top
    { toFun := fun a => μ ⬝ᵥ ((ψ.symm (0, a) : C₂.monoid) : Fin C₂.rank → ℤ)
      map_zero' := by
        change μ ⬝ᵥ ((ψ.symm (0, 0) : C₂.monoid) : Fin C₂.rank → ℤ) = 0
        rw [Prod.mk_zero_zero, map_zero, ZeroMemClass.coe_zero, dotProduct_zero]
      map_add' := fun a b => by
        rw [show ((0 : V →₀ ℕ), a + b) = (0, a) + (0, b) by rw [Prod.mk_add_mk, add_zero],
          map_add, AddSubmonoid.coe_add, dotProduct_add] }

variable (hψ : ∀ x, C₂.mono x = j (C₀.mono (ψ x).2) * ∏ v, t v ^ (ψ x).1 v)
include hψ

theorem mono_symm_prod (b : V →₀ ℕ) (a : C₀.monoid) :
    C₂.mono (ψ.symm (b, a)) = j (C₀.mono a) * ∏ v, t v ^ b v := by
  rw [hψ, AddEquiv.apply_symm_apply]

theorem map_mono_prod (a : C₀.monoid) : j (C₀.mono a) = C₂.mono (ψ.symm (0, a)) := by
  rw [mono_symm_prod hψ]
  simp

variable {μ : Fin C₂.rank → ℤ} {μ₀ : Fin C₀.rank → ℤ}
  (hμ₀ : ∀ a : C₀.monoid, μ₀ ⬝ᵥ (a : Fin C₀.rank → ℤ) =
    μ ⬝ᵥ ((ψ.symm (0, a) : C₂.monoid) : Fin C₂.rank → ℤ))
include hμ₀

/-- `j` carries `J_{μ₀}(τ)` into `J_μ(τ)`. -/
theorem map_mem_formIdeal_prod {τ : ℤ} {z : R₀} (hz : z ∈ C₀.formIdeal μ₀ τ) :
    j z ∈ C₂.formIdeal μ τ := by
  have : C₀.formIdeal μ₀ τ ≤ (C₂.formIdeal μ τ).comap j := by
    rw [formIdeal, monoIdeal, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_mono_prod hψ]
    refine mono_mem_formIdeal ?_
    have ha' : τ ≤ μ₀ ⬝ᵥ (a : Fin C₀.rank → ℤ) := ha
    rwa [hμ₀] at ha'
  exact this hz

/-- A retraction `r` of `j` killing the `t_v` carries `J_μ(τ)` into `J_{μ₀}(τ)`: it sends the monomial at `(b, c)` to `e^c` if `b = 0` and to `0` otherwise. -/
theorem retract_mem_formIdeal_prod {r : R₂ →+* R₀} (hrj : ∀ z, r (j z) = z)
    (hrt : ∀ v, r (t v) = 0) {τ : ℤ} {z : R₂} (hz : z ∈ C₂.formIdeal μ τ) :
    r z ∈ C₀.formIdeal μ₀ τ := by
  classical
  have : C₂.formIdeal μ τ ≤ (C₀.formIdeal μ₀ τ).comap r := by
    rw [formIdeal, monoIdeal, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, hψ, map_mul, hrj, map_prod]
    by_cases h0 : (ψ x).1 = 0
    · have hx' : x = ψ.symm (0, (ψ x).2) := by
        rw [← h0]
        exact (ψ.symm_apply_apply x).symm
      simp only [h0, Finsupp.coe_zero, Pi.zero_apply, pow_zero, map_one, Finset.prod_const_one,
        mul_one]
      refine mono_mem_formIdeal ?_
      rw [hμ₀, ← hx']
      exact hx
    · obtain ⟨v, hv⟩ : ∃ v, (ψ x).1 v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 (Finsupp.ext hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [map_pow, hrt, zero_pow hv]), mul_zero]
      exact zero_mem _
  exact this hz

omit hμ₀

/-- **Leading forms on a product chart.** Let the chart `C₂` of `R₂` be a product `ℕ^V × Q₀` of the chart `C₀` of `R₀`, with monomial `j(e^c) t^b` at `(b, c)`, and let `r` be a retraction of `j` with `r(t_v) = 0`. For a positive form `μ`, a nonzero `z ∈ R₀` and `b ∈ ℕ^V`, the element `j(z) t^b` has a leading part along `μ`, of some level `s`, supported on monomials whose `ℕ^V` part is `b`. Take the leading part of `z` along the restriction `μ₀` of `μ` to `Q₀` and multiply it by `t^b`; the level is exact because `r` carries `J_μ` into `J_{μ₀}`. -/
theorem exists_lead_prod (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R₀] [Algebra 𝕜 R₂]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] [IsNoetherianRing R₀]
    [IsNoetherianRing R₂] {r : R₂ →+* R₀} (hrj : ∀ z, r (j z) = z) (hrt : ∀ v, r (t v) = 0)
    (hμ : ∀ a : C₂.monoid, a ≠ 0 → 0 < μ ⬝ᵥ (a : Fin C₂.rank → ℤ)) {z : R₀} (hz : z ≠ 0)
    (b : V →₀ ℕ) :
    ∃ (s : ℤ) (S : Finset C₂.monoid) (c : C₂.monoid → R₂),
      (∀ x ∈ S, μ ⬝ᵥ (x : Fin C₂.rank → ℤ) = s) ∧ (∀ x ∈ S, (ψ x).1 = b) ∧
      j z * C₂.mono (ψ.symm (b, 0)) - ∑ x ∈ S, C₂.mono x * c x ∈ C₂.formIdeal μ (s + 1) ∧
      j z * C₂.mono (ψ.symm (b, 0)) ∉ C₂.formIdeal μ (s + 1) := by
  classical
  obtain ⟨μ₀, hμ₀⟩ := exists_dotProduct_eq_prod ψ μ
  have hμ' : ∀ a ∈ C₂.monoid, a ≠ 0 → 0 < μ ⬝ᵥ a :=
    fun a ha h0 => hμ ⟨a, ha⟩ fun h => h0 (congrArg Subtype.val h)
  have hμ₀' : ∀ a ∈ C₀.monoid, a ≠ 0 → 0 < μ₀ ⬝ᵥ a := fun a ha h0 => by
    rw [show a = ((⟨a, ha⟩ : C₀.monoid) : Fin C₀.rank → ℤ) from rfl, hμ₀]
    refine hμ _ fun h => h0 ?_
    have := congrArg (fun w => (ψ w).2) h
    simp only [AddEquiv.apply_symm_apply, map_zero, Prod.snd_zero] at this
    exact congrArg Subtype.val this
  obtain ⟨s₀, h1, h2⟩ := exists_level hμ₀' 𝕜 hz
  obtain ⟨F, c, hF, hFc⟩ := exists_sub_mem_formIdeal h1
  set b' := ψ.symm (b, 0)
  have hsplit : ∀ a, ((ψ.symm (b, a) : C₂.monoid) : Fin C₂.rank → ℤ) =
      (b' : Fin C₂.rank → ℤ) + (ψ.symm (0, a) : C₂.monoid) := by
    intro a
    rw [← AddSubmonoid.coe_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hmono : ∀ a, C₂.mono (ψ.symm (b, a)) = j (C₀.mono a) * C₂.mono b' := by
    intro a
    rw [mono_symm_prod hψ, mono_symm_prod hψ, C₀.mono_zero, map_one, one_mul]
  refine ⟨s₀ + μ ⬝ᵥ (b' : Fin C₂.rank → ℤ), F.image fun a => ψ.symm (b, a),
    fun x => j (c (ψ x).2), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    rw [hsplit, dotProduct_add, ← hμ₀, hF a ha]
    ring
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    simp
  · rw [Finset.sum_image fun a _ a' _ h => by
      simpa using congrArg (fun w => (ψ w).2) h]
    have : j z * C₂.mono b' - ∑ a ∈ F, C₂.mono (ψ.symm (b, a)) * j (c (ψ (ψ.symm (b, a))).2) =
        j (z - ∑ a ∈ F, C₀.mono a * c a) * C₂.mono b' := by
      rw [map_sub, sub_mul, map_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hmono, AddEquiv.apply_symm_apply, map_mul]
      ring
    rw [this, show (s₀ : ℤ) + μ ⬝ᵥ (b' : Fin C₂.rank → ℤ) + 1 =
      (s₀ + 1) + μ ⬝ᵥ (b' : Fin C₂.rank → ℤ) by ring]
    exact mul_mem_formIdeal (map_mem_formIdeal_prod hψ hμ₀ hFc) (mono_mem_formIdeal le_rfl)
  · have hjz : j z ∉ C₂.formIdeal μ (s₀ + 1) := fun h =>
      h2 (by simpa [hrj] using retract_mem_formIdeal_prod hψ hμ₀ hrj hrt h)
    have hm := unit_mul_mono_notMem_formIdeal hμ' 𝕜 1 b'
    rw [Units.val_one, one_mul] at hm
    exact mul_notMem_formIdeal hμ' 𝕜 (map_mem_formIdeal_prod hψ hμ₀ h1) hjz
      (mono_mem_formIdeal le_rfl) hm

end Product

end LogChart

/-- The image in the function field of an irreducible scheme does not change along a specialization of stalks. -/
theorem algebraMap_stalkSpecializes {X : Scheme.{u}} [IrreducibleSpace X] {x x' : X}
    (h : x ⤳ x') (a : X.presheaf.stalk x') :
    algebraMap (X.presheaf.stalk x) X.functionField ((X.presheaf.stalkSpecializes h).hom a) =
      algebraMap (X.presheaf.stalk x') X.functionField a := by
  simp [RingHom.algebraMap_toAlgebra, ← ConcreteCategory.comp_apply]

namespace GaussChoice

variable {X : Scheme.{u}} {p : ℕ} {π I₁ I₂ : X.IdealSheafData} {w : LinkPoint X π}

set_option backward.isDefEq.respectTransparency false in
/-- The square `k ≫ f₂ = W.ι ≫ f₁` on stalks: the stalk map of `f₂`, followed by the stalk map of `k` and the identification of the stalks of `W` and `Y`, is the stalk map of `f₁`. -/
theorem stalkMap_stalkIso_of_comp_eq {Y Z : Scheme.{u}} {W : Y.Opens} {f₁ : Y ⟶ X}
    {f₂ : Z ⟶ X} {k : W.toScheme ⟶ Z} (hk : k ≫ f₂ = W.ι ≫ f₁) {x : Y} (hxW : x ∈ W) {z : Z}
    (hz : k ⟨x, hxW⟩ = z) (h : f₁ x ⤳ f₂ z) :
    f₂.stalkMap z ≫ Z.presheaf.stalkSpecializes (specializes_of_eq hz) ≫ k.stalkMap ⟨x, hxW⟩ ≫
      (W.stalkIso ⟨x, hxW⟩).hom = X.presheaf.stalkSpecializes h ≫ f₁.stalkMap x := by
  subst hz
  rw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp, ← Category.assoc,
    ← Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_congr_hom _ _ hk, Scheme.Hom.stalkMap_comp,
    Category.assoc, Category.assoc, ← Scheme.Opens.stalkIso_inv, Iso.inv_hom_id,
    Category.comp_id]
  rfl

/-- **Stalk maps and the comparison map.** The map `φ : 𝒪_{Z,x} → 𝒪_{Y,y}` of `stalkHom` carries the image of the stalk map of `c₂` to the image of the stalk map of `c₁`, read at the equal points `c₁.f(y) = c₂.f(x)` of `X`. -/
theorem stalkHom_stalkMap (c₁ : GaussChoice p π I₁ w.toBethPoint)
    (c₂ : GaussChoice p π I₂ w.toBethPoint) {W : c₁.Y.Opens} (hW : c₁.point.centre ∈ W)
    {k : W.toScheme ⟶ c₂.Y} (hk : k ≫ c₂.f = W.ι ≫ c₁.f)
    (hx : k ⟨c₁.point.centre, hW⟩ = c₂.point.centre)
    (h : c₁.f c₁.point.centre ⤳ c₂.f c₂.point.centre)
    (a : X.presheaf.stalk (c₂.f c₂.point.centre)) :
    stalkHom c₁ c₂ hW k hx ((c₂.f.stalkMap c₂.point.centre).hom a) =
      (c₁.f.stalkMap c₁.point.centre).hom ((X.presheaf.stalkSpecializes h).hom a) := by
  have key := stalkMap_stalkIso_of_comp_eq hk hW hx h
  rw [stalkHom, RingHom.comp_apply, RingHom.comp_apply]
  exact congrArg (fun f => f.hom a) key

end GaussChoice

end Singularity
