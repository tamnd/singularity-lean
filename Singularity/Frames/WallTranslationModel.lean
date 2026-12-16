/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Binomial
import Singularity.Frames.FlowDivisibility
import Singularity.Frames.WallStalkModel
import Singularity.Frames.WallTranslationClosure
import Singularity.Frames.WallTranslationGauss

/-!
# The rescaled translation on a wall model

This file proves the transport step of part (A) of item PC.4s.3c of issue #1432 (comment 7649392215). Let `X_T → X_S` restrict the cube frame `A_T` to `A_S` with `T = S ∪ {v}`, let `ρ : Z ⟶ X_T` with `Z` integral, and let `e : D_y ≅ 𝒪_{Z,z}` be a model of a stalk of `Z` by a graded subring `D` of `K_S[T, T⁻¹]`, compatible with the Laurent map `T ↦ t_v` as in `LinkFrame.CubeFrame.Restricts.exists_wallModel`. Let `θ^Z` extend the translation `∂/∂t_v` of `A_T` along a map `ι : K_T → K(Z)` compatible with the maps of local rings, and let `c ∈ K_S`. If the rescaled flow `∑ c^m θ^Z_m T^m` maps `𝒪_{Z,z}` into `𝒪_{Z,z}⟦X⟧`, then its conjugate by `e` is a scaled translation of `D_y` with constant `c` (`WallQuotient.IsScaledTranslation`).

**The model is compatible with the function fields** (`LinkFrame.CubeFrame.algebraMap_wallModel`). For `d ∈ D`, the image of `e(d)` in `K(Z)` is `ι(d(t_v))`. Write `d(t_v) = f / h` with `f` and `h` in the local ring of `X_T` at `ρ z`, and `e⁻¹(f) = a / s`, `e⁻¹(h) = b / t`. The compatibility of `e` gives `a(t_v) = f s(t_v)` and `b(t_v) = h t(t_v)`, so `d b s = a t` in `D`, and applying `e` gives the claim.

**The translation on Laurent monomials** (`LinkFrame.CubeFrame.Restricts.translation_laurentMap`). The translation `∂/∂t_v` fixes `K_S` since `v ∉ S`, and maps `t_v` to `t_v + X`. Hence it maps `t_v^n` to `t_v^n (1 + t_v⁻¹ X)^n` for every integer `n`, with the binomial series `(1 + X)^n = ∑ binom(n, k) X^k` (`Singularity.map_zpow_of_eq_C_add_X`).

**The scaled translation** (`LinkFrame.CubeFrame.isScaledTranslation_of_map_eq`). The coefficient of `X^k` of the rescaled flow at `κ t_v^n` is `binom(n, k) c^k κ t_v^(n - k)`. It lies in `D_y`, so it is a fraction of `D` with a homogeneous denominator (`WallQuotient.isFrac_of_map_eq`).

## Main results

* `Singularity.map_zpow_of_eq_C_add_X`: a ring map `φ` with `φ(t) = t + X` has `φ(t^n) = t^n (1 + t⁻¹ X)^n`.
* `Singularity.WallQuotient.isFrac_of_map_eq`: an element of `D_y` whose image in a field is the image of `κ t^n` is the fraction `κ t^n`.
* `Singularity.LinkFrame.CubeFrame.Restricts.translation_map`: the translation `∂/∂t_v` fixes `K_S`.
* `Singularity.LinkFrame.CubeFrame.algebraMap_wallModel`: the model is compatible with the function fields.
* `Singularity.LinkFrame.CubeFrame.isScaledTranslation_of_map_eq`: the conjugated rescaled flow is a scaled translation.
* `Singularity.LinkFrame.CubeFrame.exists_isScaledTranslation`: the conjugated rescaled flow exists when the rescaled flow is integral.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory
open scoped LaurentPolynomial

universe u

namespace Singularity

section Binomial

open PowerSeries

variable {K : Type*} [Field K]

/-- A ring map `φ : K → K⟦X⟧` with `φ(t) = t + X` maps `t^n` to `t^n (1 + t⁻¹ X)^n` for every integer `n`, where `(1 + X)^n` is the binomial series. -/
theorem map_zpow_of_eq_C_add_X (φ : K →+* PowerSeries K) {t : K} (ht : t ≠ 0)
    (hφ : φ t = C t + X) (n : ℤ) :
    φ (t ^ n) = C (t ^ n) * rescale t⁻¹ (binomialSeries K n) := by
  set ψ : ℤ → PowerSeries K := fun n => C (t ^ n) * rescale t⁻¹ (binomialSeries K n)
  have hadd (m n : ℤ) : ψ (m + n) = ψ m * ψ n := by
    simp only [ψ, zpow_add₀ ht, binomialSeries_add, map_mul]
    ring
  have h0 : ψ 0 = 1 := by simp [ψ]
  have h1 : ψ 1 = φ t := by
    have h : binomialSeries K (1 : ℤ) = 1 + X := by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, binomialSeries_nat, pow_one]
    simp only [ψ, zpow_one, hφ, h, map_add, map_one, rescale_X]
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
  have hnat (m : ℕ) : φ (t ^ (m : ℤ)) = ψ m := by
    induction m with
    | zero => rw [Nat.cast_zero, zpow_zero, map_one, h0]
    | succ m ih => rw [Nat.cast_succ, zpow_add₀ ht, map_mul, ih, zpow_one, ← h1, ← hadd]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hnat m
  · have h := hadd (m : ℤ) (-(m : ℤ))
    rw [add_neg_cancel, h0] at h
    have h' : φ (t ^ (-(m : ℤ))) * ψ m = 1 := by
      rw [← hnat, ← map_mul, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, map_one]
    change φ (t ^ (-(m : ℤ))) = ψ (-(m : ℤ))
    calc φ (t ^ (-(m : ℤ))) = φ (t ^ (-(m : ℤ))) * (ψ m * ψ (-(m : ℤ))) := by rw [← h, mul_one]
      _ = ψ (-(m : ℤ)) := by rw [← mul_assoc, h', one_mul]

/-- The coefficients of `b`-rescaled `a (1 + t⁻¹ X)^n` are `binom(n, k) b^k a t^(-k)`. -/
theorem coeff_rescale_C_mul_rescale_binomialSeries (a b t : K) (n : ℤ) (k : ℕ) :
    coeff k (rescale b (C a * rescale t⁻¹ (binomialSeries K n))) =
      ((Ring.choose n k : ℤ) : K) * b ^ k * a * t⁻¹ ^ k := by
  rw [coeff_rescale, coeff_C_mul, coeff_rescale, binomialSeries_coeff, zsmul_eq_mul, mul_one]
  ring

end Binomial

namespace WallQuotient

open LaurentPolynomial

variable {F K : Type*} [Field F] [Field K] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
  {Λ : F[T;T⁻¹] →+* K} {Ψ : Localization.AtPrime y →+* K}

/-- `Ψ(a / s) Λ(s) = Λ(a)` for a ring map `Ψ : D_y → K` that extends `Λ : F[t, t⁻¹] → K`. -/
theorem map_mk'_mul (hΨ : ∀ d : D, Ψ (algebraMap D _ d) = Λ d) (a : D) (s : y.primeCompl) :
    Ψ (IsLocalization.mk' _ a s) * Λ (s : D) = Λ a := by
  rw [← hΨ, ← hΨ, ← map_mul, IsLocalization.mk'_spec]

/-- An injective `Λ` does not vanish on the elements of `D` outside `y`. -/
theorem map_coe_primeCompl_ne_zero (hΛ : Function.Injective Λ) (s : y.primeCompl) :
    Λ (s : D) ≠ 0 :=
  (map_ne_zero_iff _ hΛ).mpr fun h0 => s.2 (by
    rw [show (s : D) = 0 from Subtype.ext h0]
    exact y.zero_mem)

/-- A ring map `Ψ : D_y → K` that extends an injective map `Λ : F[t, t⁻¹] → K` is injective. -/
theorem injective_of_map_eq (hΨ : ∀ d : D, Ψ (algebraMap D _ d) = Λ d)
    (hΛ : Function.Injective Λ) : Function.Injective Ψ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl x
  have h1 := map_mk'_mul hΨ a s
  rw [hx, zero_mul] at h1
  have ha : (a : F[T;T⁻¹]) = 0 := hΛ (h1.symm.trans (map_zero _).symm)
  change IsLocalization.mk' (Localization.AtPrime y) a s = 0
  rw [show a = 0 from Subtype.ext ha, IsLocalization.mk'_zero]

/-- The image of a fraction `κ t^n` under a ring map `Ψ : D_y → K` that extends an injective map `Λ : F[t, t⁻¹] → K` is `Λ(κ t^n)`. -/
theorem map_frac (hΨ : ∀ d : D, Ψ (algebraMap D _ d) = Λ d) (hΛ : Function.Injective Λ)
    {κ : F} {n : ℤ} (h : IsFrac D y κ n) : Ψ (frac D y κ n) = Λ (C κ * T n) := by
  obtain ⟨p, c, e, hpc, hpn⟩ := isFrac_iff_exists_fracRep.mp h
  have hs := map_coe_primeCompl_ne_zero hΛ p.2
  rw [frac_eq ⟨c, e, hpc, hpn⟩, eq_div_of_mul_eq hs (map_mk'_mul hΨ p.1 p.2), div_eq_iff hs, hpn,
    hpc, ← map_mul, C_mul_T_mul_C_mul_T]
  exact congrArg Λ (C_mul_T_congr (by ring) (by ring))

/-- **Fractions from a field.** Let `D` be graded and `Ψ : D_y → K` extend an injective map `Λ : F[t, t⁻¹] → K`. If `Ψ(x) = Λ(κ t^n)` for some `x ∈ D_y`, then `κ t^n` is a fraction of `D` with a homogeneous denominator outside `y`, and `x` is that fraction. -/
theorem isFrac_of_map_eq (hD : IsGraded D) (hΨ : ∀ d : D, Ψ (algebraMap D _ d) = Λ d)
    (hΛ : Function.Injective Λ) {x : Localization.AtPrime y} {κ : F} {n : ℤ}
    (hx : Ψ x = Λ (C κ * T n)) : IsFrac D y κ n ∧ x = frac D y κ n := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl x
  have ha : (a : F[T;T⁻¹]) = C κ * T n * ((s : D) : F[T;T⁻¹]) :=
    hΛ (by rw [map_mul, ← hx, map_mk'_mul hΨ])
  have hf : IsFrac D y κ n := isFrac_of_eq_mul hD s.2 ha
  exact ⟨hf, injective_of_map_eq hΨ hΛ (by rw [hx, map_frac hΨ hΛ hf])⟩

end WallQuotient

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField}

/-- **The translation of a new coordinate fixes the smaller function field.** If `X_T → X_S` restricts `A_T` to `A_S` and `v ∈ T` is not in `S`, then the translation `∂/∂t_v` of `A_T` fixes the image of `K_S`. -/
theorem Restricts.translation_map (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (x : C₀.frame.X.functionField) :
    C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))) (κ x) =
      PowerSeries.C (κ x) := by
  have hι := hq.comp_ι hκ
  have hιg (g : A.X.functionField) : κ (C₀.ι g) = C.ι g := DFunLike.congr_fun hι g
  have hcoord := hq.map_coord hκ
  obtain ⟨h, -, -, -⟩ := hq
  refine DFunLike.congr_fun (RingHom.eq_of_eqOn_of_field_closure_eq_top C₀.closure_eq_top
    (f := (C.frame.flow _).comp κ) (g := PowerSeries.C.comp κ) ?_) x
  rintro _ (⟨g, rfl⟩ | ⟨u, rfl⟩) <;> simp only [RingHom.comp_apply]
  · rw [hιg, C.translation_map]
  · rw [hcoord u (h u.2), C.translation_coord,
      ite_eq_right fun huv => hv (by rw [← huv]; exact u.2), add_zero]

/-- **The translation on Laurent monomials.** If `v ∉ S`, the translation `∂/∂t_v` of `A_T` maps `κ t_v^n` to `κ t_v^n (1 + t_v⁻¹ X)^n`. -/
theorem Restricts.translation_laurentMap (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (a : C₀.frame.X.functionField) (n : ℤ) :
    C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v)))
      (laurentMap κ v (LaurentPolynomial.C a * LaurentPolynomial.T n)) =
      PowerSeries.C (laurentMap κ v (LaurentPolynomial.C a * LaurentPolynomial.T n)) *
        PowerSeries.rescale (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial
          (C.coord v) : C.frame.X.functionField)⁻¹ (PowerSeries.binomialSeries _ n) := by
  rw [laurentMap_C_mul_T, map_mul, hq.translation_map hκ hv,
    map_zpow_of_eq_C_add_X _ (coordGerm_ne_zero C v), map_mul, mul_assoc]
  simp only [C.translation_coord, ↓reduceIte]

variable {Z : Scheme.{u}} [IsIntegral Z]

/-- **The wall model is compatible with the function fields.** Let `e : D_y ≅ 𝒪_{Z,z}` be compatible with the Laurent map as in `Restricts.exists_wallModel`, and `ι : K_T → K(Z)` compatible with the maps of local rings. Then the image of `e(d)` in `K(Z)` is `ι(d(t_v))` for every `d ∈ D`. -/
theorem algebraMap_wallModel (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    (ρ : Z ⟶ C.frame.X) (z : Z) (ι : C.frame.X.functionField →+* Z.functionField)
    (hι : ∀ f, ι (algebraMap (C.frame.X.presheaf.stalk (ρ z)) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f))
    {D : Subring C₀.frame.X.functionField[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
    (e : Localization.AtPrime y ≃+* Z.presheaf.stalk z)
    (he : ∀ (a : D) (s : y.primeCompl) (g : C.frame.X.presheaf.stalk (ρ z)),
      e (IsLocalization.mk' _ a s) = ρ.stalkMap z g →
        laurentMap κ v a = algebraMap _ C.frame.X.functionField g * laurentMap κ v (s : D))
    (d : D) :
    algebraMap _ Z.functionField (e (algebraMap D _ d)) = ι (laurentMap κ v d) := by
  set L := laurentMap κ v
  have hL : Function.Injective L := hq.injective_laurentMap hκ hv hT
  set φ : D →+* Z.functionField :=
    (algebraMap _ Z.functionField).comp (e.toRingHom.comp (algebraMap D (Localization.AtPrime y)))
  have hφ (x : D) : φ x = algebraMap _ Z.functionField (e (algebraMap D _ x)) := rfl
  have hφ0 (s : y.primeCompl) : φ (s : D) ≠ 0 := by
    rw [hφ, map_ne_zero_iff _ (IsFractionRing.injective _ _), map_ne_zero_iff _ e.injective,
      map_ne_zero_iff _ (IsLocalization.injective _ y.primeCompl_le_nonZeroDivisors)]
    exact fun h0 => s.2 (by rw [h0]; exact y.zero_mem)
  -- `φ(a) = ι(f) φ(s)` when `e(a / s)` is the image of `f`.
  have hmk (a : D) (s : y.primeCompl) (f : C.frame.X.presheaf.stalk (ρ z))
      (h : e (IsLocalization.mk' _ a s) = ρ.stalkMap z f) :
      φ a = ι (algebraMap _ _ f) * φ (s : D) := by
    rw [hφ, hφ, hι, ← IsLocalization.mk'_spec (Localization.AtPrime y) a s, map_mul, map_mul, h]
  obtain ⟨f, h, hh, hfh⟩ := IsFractionRing.div_surjective
    (A := C.frame.X.presheaf.stalk (ρ z)) (L d)
  have hh0 : algebraMap _ C.frame.X.functionField h ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hh)
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.mk'_surjective y.primeCompl (e.symm (ρ.stalkMap z f))
  obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.mk'_surjective y.primeCompl (e.symm (ρ.stalkMap z h))
  have has' : e (IsLocalization.mk' _ a s) = ρ.stalkMap z f :=
    (congrArg e has).trans (e.apply_symm_apply _)
  have hbt' : e (IsLocalization.mk' _ b t) = ρ.stalkMap z h :=
    (congrArg e hbt).trans (e.apply_symm_apply _)
  have hd : L d * algebraMap _ _ h = algebraMap _ _ f := by rw [← hfh, div_mul_cancel₀ _ hh0]
  have hdb : d * b * (s : D) = a * (t : D) := Subtype.ext (hL (by
    simp only [MulMemClass.coe_mul, map_mul]
    rw [he a s f has', he b t h hbt']
    linear_combination (L (t : D) * L (s : D)) * hd))
  have h1 := congrArg φ hdb
  rw [map_mul, map_mul, map_mul, hmk a s f has', hmk b t h hbt'] at h1
  have h2 : φ d * ι (algebraMap _ _ h) = ι (algebraMap _ _ f) :=
    mul_right_cancel₀ (mul_ne_zero (hφ0 s) (hφ0 t)) (by linear_combination h1)
  rw [← hφ, ← hfh, map_div₀, ← h2, mul_div_cancel_right₀ _ ((map_ne_zero_iff _ ι.injective).mpr hh0)]

/-- **The conjugated rescaled translation is a scaled translation** (item PC.4s.3c (A)). Let `X_T → X_S` restrict `A_T` to `A_S` with `T = S ∪ {v}`, let `e : D_y ≅ 𝒪_{Z,z}` be compatible with the Laurent map as in `Restricts.exists_wallModel`, with `D` graded, and let `θ^Z` extend the translation `∂/∂t_v` along `ι`. Let `c ∈ K_S` and let `Θ : D_y → D_y⟦X⟧` be the conjugate by `e` of the rescaled flow `∑ ι(c)^m θ^Z_m T^m`. Then `Θ` is a scaled translation with constant `c`. -/
theorem isScaledTranslation_of_map_eq (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    (ρ : Z ⟶ C.frame.X) (z : Z) (ι : C.frame.X.functionField →+* Z.functionField)
    (hι : ∀ f, ι (algebraMap (C.frame.X.presheaf.stalk (ρ z)) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f))
    {D : Subring C₀.frame.X.functionField[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
    (hD : WallQuotient.IsGraded D) (e : Localization.AtPrime y ≃+* Z.presheaf.stalk z)
    (he : ∀ (a : D) (s : y.primeCompl) (g : C.frame.X.presheaf.stalk (ρ z)),
      e (IsLocalization.mk' _ a s) = ρ.stalkMap z g →
        laurentMap κ v a = algebraMap _ C.frame.X.functionField g * laurentMap κ v (s : D))
    (θ : Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ x, θ (ι x) = PowerSeries.map ι
      (C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))) x))
    (c : C₀.frame.X.functionField)
    {Θ : Localization.AtPrime y →+* PowerSeries (Localization.AtPrime y)}
    (hΘ : ∀ x, PowerSeries.map ((algebraMap _ Z.functionField).comp e.toRingHom) (Θ x) =
      PowerSeries.rescale (ι (κ c)) (θ (algebraMap _ _ (e x)))) :
    WallQuotient.IsScaledTranslation c Θ := by
  set Ψ : Localization.AtPrime y →+* Z.functionField :=
    (algebraMap _ Z.functionField).comp e.toRingHom
  set Λ : C₀.frame.X.functionField[T;T⁻¹] →+* Z.functionField := ι.comp (laurentMap κ v)
  have hΛ : Function.Injective Λ := ι.injective.comp (hq.injective_laurentMap hκ hv hT)
  have hΨ (d : D) : Ψ (algebraMap D _ d) = Λ d :=
    algebraMap_wallModel hq hκ hv hT ρ z ι hι e he d
  set t : C.frame.X.functionField :=
    C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v)
  have ht : t ≠ 0 := coordGerm_ne_zero C v
  intro a n ha j
  have hx : Ψ (PowerSeries.coeff j (Θ (WallQuotient.frac D y a n))) =
      Λ (LaurentPolynomial.C ((Ring.choose n j : ℤ) * c ^ j * a) * LaurentPolynomial.T (n - j)) := by
    have h := congrArg (PowerSeries.coeff j) (hΘ (WallQuotient.frac D y a n))
    rw [PowerSeries.coeff_map] at h
    change Ψ _ = _ at h
    rw [h]
    change PowerSeries.coeff j (PowerSeries.rescale (ι (κ c)) (θ (Ψ _))) = _
    rw [WallQuotient.map_frac hΨ hΛ ha, RingHom.comp_apply, hθ,
      hq.translation_laurentMap hκ hv, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
      zsmul_eq_mul, mul_one, RingHom.comp_apply, laurentMap_C_mul_T, laurentMap_C_mul_T]
    simp only [map_mul, map_pow, map_intCast, map_zpow₀, map_inv₀]
    rw [zpow_sub₀ ((map_ne_zero_iff _ ι.injective).mpr ht), zpow_natCast, div_eq_mul_inv, inv_pow]
    ring
  exact WallQuotient.isFrac_of_map_eq hD hΨ hΛ hx

/-- **The conjugated rescaled translation exists** (item PC.4s.3c (A)). Under the hypotheses of `isScaledTranslation_of_map_eq`, if the rescaled flow `∑ ι(c)^m θ^Z_m(F) T^m` has coefficients in `𝒪_{Z,z}` for every germ `F` at `z`, then its conjugate by `e` is a ring map `Θ : D_y → D_y⟦X⟧`, and `Θ` is a scaled translation with constant `c`. -/
theorem exists_isScaledTranslation (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    (ρ : Z ⟶ C.frame.X) (z : Z) (ι : C.frame.X.functionField →+* Z.functionField)
    (hι : ∀ f, ι (algebraMap (C.frame.X.presheaf.stalk (ρ z)) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f))
    {D : Subring C₀.frame.X.functionField[T;T⁻¹]} {y : Ideal D} [y.IsPrime]
    (hD : WallQuotient.IsGraded D) (e : Localization.AtPrime y ≃+* Z.presheaf.stalk z)
    (he : ∀ (a : D) (s : y.primeCompl) (g : C.frame.X.presheaf.stalk (ρ z)),
      e (IsLocalization.mk' _ a s) = ρ.stalkMap z g →
        laurentMap κ v a = algebraMap _ C.frame.X.functionField g * laurentMap κ v (s : D))
    (θ : Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ x, θ (ι x) = PowerSeries.map ι
      (C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))) x))
    (c : C₀.frame.X.functionField)
    (hint : ∀ F : Z.presheaf.stalk z, CoeffsIn (⊤ : Ideal (Z.presheaf.stalk z))
      (PowerSeries.rescale (ι (κ c)) (θ (algebraMap _ Z.functionField F)))) :
    ∃ Θ : Localization.AtPrime y →+* PowerSeries (Localization.AtPrime y),
      WallQuotient.IsScaledTranslation c Θ ∧
      ∀ x, PowerSeries.map ((algebraMap _ Z.functionField).comp e.toRingHom) (Θ x) =
        PowerSeries.rescale (ι (κ c)) (θ (algebraMap _ _ (e x))) := by
  have hinj : Function.Injective
      (PowerSeries.map (algebraMap (Z.presheaf.stalk z) Z.functionField)) := fun a b h =>
    PowerSeries.ext fun m => IsFractionRing.injective (Z.presheaf.stalk z) Z.functionField (by
      rw [← PowerSeries.coeff_map, ← PowerSeries.coeff_map, h])
  set ΘZ : Z.presheaf.stalk z →+* PowerSeries (Z.presheaf.stalk z) :=
    WallQuotient.liftOfMemRange _ hinj
      ((PowerSeries.rescale (ι (κ c))).comp (θ.comp (algebraMap _ Z.functionField)))
      fun F => coeffsIn_top_iff.1 (hint F)
  have hΘZ (F : Z.presheaf.stalk z) : PowerSeries.map (algebraMap _ Z.functionField) (ΘZ F) =
      PowerSeries.rescale (ι (κ c)) (θ (algebraMap _ Z.functionField F)) :=
    WallQuotient.liftOfMemRange_spec _ hinj _ _ F
  set Θ : Localization.AtPrime y →+* PowerSeries (Localization.AtPrime y) :=
    (PowerSeries.map e.symm.toRingHom).comp (ΘZ.comp e.toRingHom)
  have hΘ (x : Localization.AtPrime y) :
      PowerSeries.map ((algebraMap _ Z.functionField).comp e.toRingHom) (Θ x) =
        PowerSeries.rescale (ι (κ c)) (θ (algebraMap _ _ (e x))) := by
    rw [← hΘZ, RingHom.comp_apply, PowerSeries.map_comp, RingHom.comp_apply, RingHom.comp_apply,
      ← RingHom.comp_apply (PowerSeries.map e.toRingHom), ← PowerSeries.map_comp,
      show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
        RingHom.ext fun w => e.apply_symm_apply w, PowerSeries.map_id]
    rfl
  exact ⟨Θ, isScaledTranslation_of_map_eq hq hκ hv hT ρ z ι hι hD e he θ hθ c hΘ, hΘ⟩

end LinkFrame.CubeFrame

end Singularity
