/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Etale.Kaehler
import Singularity.Algebra.CotangentHeight
import Singularity.Frames.RegularParameters
import Singularity.Invariant.MaximalContactDerivative
import Singularity.Link.StratumBlowupRegular
import Singularity.Scheme.RegularSystemExtension
import Singularity.Scheme.SncLogRegular

/-!
# Giraud's lemma for the hypersurface of maximal contact

This file proves the commutative algebra in the proof of Proposition 1.3.3(4) of Volume 10 of the handbook: the hypersurface `g = ∂^(d-1) f/∂z^(d-1) = 0` keeps maximal contact with `f` after blowups with regular centres in the locus of order `d` of the transform of `f`. This is Giraud's lemma ([Kol07, Chapter 3]).

## The invariant

At a point `y` of the blown up scheme with local ring `R`, a domain with fraction field `K`, we keep a derivation `D` of `R`, a local equation `e` of the exceptional divisor and an equation `G` of the strict transform of the hypersurface. The transform of `F` is `f' = F/e^d ∈ K`, and the invariant is that `G` lies in the `R`-span of `f', D f', ..., D^(d-1) f'` in `K` (`IsGiraudSpan`). The derivation extends to `K` since `K` is a localization of `R` (`extendDerivation`). On `U` itself `e = 1`, `D = ∂/∂z` and `G = D^(d-1) f`.

## Main results

* `Singularity.Giraud.chartDerivation`: the derivation `t D` of the chart `R[I/t]` of the blowup of `I`. It maps `a/t` to `D a - (a/t) D t`.
* `Singularity.Giraud.IsGiraudSpan.transfer`: the invariant passes to a ring `S` along an injective map `φ : R → S` with a derivation `D'` of `S` such that `D' (φ r) = φ(t) φ(D r)`, and `φ(G) = φ(t) G'`. The new local equation is `φ(e) φ(t)`. For a chart of a blowup with exceptional divisor `t`, this is Giraud's lemma: by induction `φ(D^i f') = φ(t)^(d-i) b_i` with `b_i` in the span of `D'^k f''`, `k ≤ i`, for `f'' = φ(f')/φ(t)^d`. For `t = 1` and a localization it says that the invariant localizes.
* `Singularity.Giraud.IsGiraudSpan.mem_maximalIdeal`: at a point of the locus of order `d`, `F = e^d f'` with `f' ∈ 𝔪^d`, so `D^i f' ∈ 𝔪` for `i < d` and `G ∈ 𝔪`.
* `Singularity.Giraud.exists_isRegularSystemOfParameters_span_eq`: let `R` be a regular local ring and `I ⊆ 𝔪` an ideal with `R/I` regular. An element `G ∈ I` not in `𝔪²` is one of a family of distinct members of a regular system of parameters that generates `I`.
* `Singularity.Giraud.exists_chart_parameter`: on a chart `R[(z)/z_j]` of the blowup along distinct parameters `z_i`, at a point over the closed point, `z_i = z_j g` with `g` a unit or a parameter such that `(g)` is prime and does not contain `z_j`.

## References

* [Kol07] J. Kollár, *Lectures on resolution of singularities*, 2007.
-/

open IsLocalRing

namespace Singularity.Giraud

/-! ### Derivations of a commutative ring -/

/-- The derivations of a commutative ring `A`, over `ℤ` with its canonical `ℤ`-algebra structure. Localizations and subalgebras carry other `ℤ`-algebra structures, equal to the canonical one but not by definition, so the derivations in this file are of this type and the Leibniz rule is used through `der_mul`. -/
abbrev Der (A : Type*) [CommRing A] : Type _ := Derivation ℤ A A

section Der

variable {A : Type*} [CommRing A]

/-- A derivation from an additive map that satisfies the Leibniz rule. -/
noncomputable def Der.mk (f : A →+ A) (h : ∀ a b, f (a * b) = a * f b + b * f a) : Der A :=
  Derivation.mk' f.toIntLinearMap fun a b => by
    rw [smul_eq_mul, smul_eq_mul]
    exact h a b

theorem Der.mk_apply (f : A →+ A) (h : ∀ a b, f (a * b) = a * f b + b * f a) (a : A) :
    Der.mk f h a = f a :=
  rfl

/-- The Leibniz rule. -/
theorem der_mul (D : Der A) (a b : A) : D (a * b) = a * D b + b * D a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem der_one (D : Der A) : D 1 = 0 :=
  Derivation.map_one_eq_zero D

theorem der_pow (D : Der A) (a : A) (n : ℕ) : D (a ^ n) = n * a ^ (n - 1) * D a := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_assoc]

end Der

/-! ### Derivations of localizations -/

section Localization

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (M : Submonoid R)
  [IsLocalization M A]

/-- **The extension of a derivation to a localization.** A derivation `D` of `R` extends to a derivation of the localization `A = M⁻¹ R`, since `A` is formally étale over `R` and `Ω[A/ℤ] = A ⊗_R Ω[R/ℤ]`. This is `Singularity.localizationDerivation` of `Singularity/Valuation/T7Coordinates.lean` for derivations over `ℤ`, so that this file does not import the files of Target T7. -/
noncomputable def extendDerivation (D : Der R) : Der A :=
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := A) M
  ((((Algebra.linearMap R A).compDer D).liftKaehlerDifferential.liftBaseChange A) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R A).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℤ A)

/-- The extension of `D` to the localization agrees with `D` on `R`. -/
theorem extendDerivation_algebraMap (D : Der R) (r : R) :
    extendDerivation M D (algebraMap R A r) = algebraMap R A (D r) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := A) M
  change (((Algebra.linearMap R A).compDer D).liftKaehlerDifferential.liftBaseChange A)
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R A).symm
        (KaehlerDifferential.D ℤ A (algebraMap R A r))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

/-- The iterates of the extension of `D` agree with those of `D` on `R`. -/
theorem iterate_extendDerivation_algebraMap (D : Der R) (n : ℕ) (r : R) :
    (⇑(extendDerivation (A := A) M D))^[n] (algebraMap R A r) = algebraMap R A ((⇑D)^[n] r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, extendDerivation_algebraMap, ih]

include M in
/-- **Derivations of a localization are determined on `R`.** Let `f : A → L` be a ring map and let `δ₁, δ₂ : A → L` satisfy the Leibniz rule over `f`. If they agree on `R`, they agree on `A`: from `a = (a/s) s` we get `f(s) δ(a/s) = δ(a) - f(a/s) δ(s)`, and `f(s)` is a unit. -/
theorem eq_of_leibniz {L : Type*} [CommRing L] (f : A →+* L) {δ₁ δ₂ : A → L}
    (h₁ : ∀ x y, δ₁ (x * y) = f x * δ₁ y + f y * δ₁ x)
    (h₂ : ∀ x y, δ₂ (x * y) = f x * δ₂ y + f y * δ₂ x)
    (h : ∀ r, δ₁ (algebraMap R A r) = δ₂ (algebraMap R A r)) (x : A) : δ₁ x = δ₂ x := by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M x
  set y := IsLocalization.mk' A a s
  have hs : IsUnit (f (algebraMap R A s)) := (IsLocalization.map_units A s).map f
  have e : y * algebraMap R A s = algebraMap R A a := IsLocalization.mk'_spec A a s
  have k₁ := h₁ y (algebraMap R A s)
  have k₂ := h₂ y (algebraMap R A s)
  rw [e] at k₁ k₂
  refine hs.mul_left_cancel ?_
  linear_combination -k₁ + k₂ + h a - f y * h s

end Localization

/-! ### The derivation `t D` of a chart -/

section Chart

variable {R : Type*} [CommRing R] (I : Ideal R) (t : R)

/-- The derivation `t D` of `R_t` maps the chart `R[I/t]` into itself: it maps `a/t` to `D a - (a/t) D t`. -/
theorem mul_extendDerivation_mem_idealChart (D : Der R) {x : Localization.Away t}
    (hx : x ∈ idealChart I t) :
    algebraMap R _ t * extendDerivation (Submonoid.powers t) D x ∈ idealChart I t := by
  obtain ⟨Dt, hDt⟩ : ∃ Dt, Dt = extendDerivation (A := Localization.Away t) (Submonoid.powers t) D :=
    ⟨_, rfl⟩
  rw [← hDt]
  have hDa : ∀ r, Dt (algebraMap R _ r) = algebraMap R _ (D r) := by
    rw [hDt]
    exact extendDerivation_algebraMap _ D
  set u := IsLocalization.Away.invSelf (S := Localization.Away t) t
  have hu : algebraMap R (Localization.Away t) t * u = 1 := IsLocalization.Away.mul_invSelf t
  have hDu : algebraMap R _ t * Dt u = -(u * algebraMap R _ (D t)) := by
    have h := congrArg Dt hu
    rw [der_mul, der_one, hDa] at h
    linear_combination h
  unfold idealChart at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have e : algebraMap R _ t * Dt (algebraMap R _ a * u) =
        algebraMap R _ (D a) - (algebraMap R _ a * u) * algebraMap R _ (D t) := by
      rw [der_mul, hDa]
      linear_combination algebraMap R (Localization.Away t) a * hDu +
        algebraMap R (Localization.Away t) (D a) * hu
    change algebraMap R _ t * Dt (algebraMap R _ a * u) ∈ _
    rw [e]
    exact sub_mem (Subalgebra.algebraMap_mem _ _)
      (mul_mem (div_mem_idealChart ha) (Subalgebra.algebraMap_mem _ _))
  | algebraMap r =>
    rw [hDa, ← map_mul]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add, mul_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    have e : algebraMap R _ t * Dt (x * y) =
        x * (algebraMap R _ t * Dt y) + y * (algebraMap R _ t * Dt x) := by
      rw [der_mul]
      ring
    rw [e]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

/-- **The derivation `t D` of the chart `R[I/t]`.** It is the restriction of `t` times the extension of `D` to `R_t` (`mul_extendDerivation_mem_idealChart`). -/
noncomputable def chartDerivation (D : Der R) : Der (idealChart I t) :=
  Der.mk
    { toFun := fun x : idealChart I t => (⟨algebraMap R _ t *
          extendDerivation (A := Localization.Away t) (Submonoid.powers t) D x,
        mul_extendDerivation_mem_idealChart I t D x.2⟩ : idealChart I t)
      map_zero' := Subtype.ext (by
        change algebraMap R _ t *
          extendDerivation (A := Localization.Away t) (Submonoid.powers t) D 0 = 0
        rw [map_zero, mul_zero])
      map_add' := fun x y => Subtype.ext (by
        change algebraMap R _ t * extendDerivation (A := Localization.Away t) (Submonoid.powers t) D
            ((x : Localization.Away t) + y) =
          algebraMap R _ t * extendDerivation (A := Localization.Away t) (Submonoid.powers t) D x +
            algebraMap R _ t * extendDerivation (A := Localization.Away t) (Submonoid.powers t) D y
        rw [map_add, mul_add]) }
    fun x y => Subtype.ext (by
      change algebraMap R _ t * extendDerivation (A := Localization.Away t) (Submonoid.powers t) D
          ((x : Localization.Away t) * y) =
        (x : Localization.Away t) * (algebraMap R _ t *
          extendDerivation (A := Localization.Away t) (Submonoid.powers t) D y) +
          (y : Localization.Away t) * (algebraMap R _ t *
            extendDerivation (A := Localization.Away t) (Submonoid.powers t) D x)
      rw [der_mul]
      ring)

/-- The derivation `t D` of the chart is `t D` on `R`. -/
theorem chartDerivation_algebraMap (D : Der R) (r : R) :
    chartDerivation I t D (algebraMap R _ r) = algebraMap R _ t * algebraMap R _ (D r) :=
  Subtype.ext (by
    change algebraMap R _ t * extendDerivation (A := Localization.Away t) (Submonoid.powers t) D
        (algebraMap R _ r) = algebraMap R _ t * algebraMap R _ (D r)
    rw [extendDerivation_algebraMap])

/-- The extension of `t D` to a localization `B` of the chart `R[I/t]` is `t D` on `R`. -/
theorem extendDerivation_chartDerivation_algebraMap (D : Der R) {M : Submonoid (idealChart I t)}
    (B : Type*) [CommRing B] [Algebra (idealChart I t) B] [IsLocalization M B] (r : R) :
    extendDerivation M (chartDerivation I t D) (algebraMap _ B (algebraMap R (idealChart I t) r)) =
      algebraMap _ B (algebraMap R (idealChart I t) t) *
        algebraMap _ B (algebraMap R (idealChart I t) (D r)) := by
  rw [extendDerivation_algebraMap, chartDerivation_algebraMap, map_mul]

/-- Let `R` be a domain and `t ≠ 0`. The map from `R` to a localization of the chart `R[I/t]` at a prime is injective: `R[I/t]` is a subring of the domain `R_t`. -/
theorem injective_algebraMap_comp_idealChart [IsDomain R] {t : R} (ht : t ≠ 0)
    (Q : Ideal (idealChart I t)) [Q.IsPrime] (B : Type*) [CommRing B] [Algebra (idealChart I t) B]
    [IsLocalization.AtPrime B Q] :
    Function.Injective ((algebraMap (idealChart I t) B).comp (algebraMap R _)) := by
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors ht
  have : IsDomain (Localization.Away t) := IsLocalization.isDomain_localization hle
  have h : Function.Injective (algebraMap R (Localization.Away t)) :=
    IsLocalization.injective (M := Submonoid.powers t) _ hle
  have h' : Function.Injective (algebraMap R (idealChart I t)) :=
    fun a b hab => h (congrArg Subtype.val hab)
  exact (IsLocalization.injective B Q.primeCompl_le_nonZeroDivisors).comp h'

end Chart

/-! ### The invariant and its transfer -/

section Transfer

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

/-- The extension of a derivation of a domain `R` to its fraction field. -/
noncomputable abbrev fracDerivation (D : Der R) :
    Der (FractionRing R) :=
  extendDerivation (nonZeroDivisors R) D

/-- **The invariant of Giraud's lemma.** Let `f' = F/e^d` in the fraction field `K` of `R`. Then `G` lies in the `R`-span of `f', D f', ..., D^(d-1) f'` in `K`. -/
def IsGiraudSpan (D : Der R) (d : ℕ) (F e G : R) : Prop :=
  algebraMap R (FractionRing R) G ∈ Submodule.span R (Set.range fun i : Fin d =>
    (⇑(fracDerivation D))^[i]
      (algebraMap R (FractionRing R) F / algebraMap R (FractionRing R) e ^ d))

/-- **Giraud's lemma, the algebra.** Let `φ : R → S` be an injective map of domains, `t ∈ R` with `φ(t) ≠ 0`, and `D'` a derivation of `S` with `D'(φ r) = φ(t) φ(D r)`. If `G` lies in the span of the `D^i (F/e^d)`, `i < d`, and `φ(G) = φ(t) G'`, then `G'` lies in the span of the `D'^i (φ(F)/(φ(e) φ(t))^d)`. Let `u` be the map of fraction fields, `T = φ(t)` and `f'' = u(f')/T^d`. Then `D'(u x) = T u(D x)` on the fraction field, and by induction `u(D^i f') = T^(d-i) b_i` with `b_i` in the span of the `D'^k f''`, `k ≤ i`: the step is `T u(D^(i+1) f') = D'(T^(d-i) b_i) = T^(d-i) (D' b_i + (d-i) φ(D t) b_i)`. Dividing `u(G) = T G'` by `T` gives the claim. -/
theorem IsGiraudSpan.transfer {D : Der R} {d : ℕ} {F e G : R}
    (h : IsGiraudSpan D d F e G) (φ : R →+* S) (hφ : Function.Injective φ) {t : R}
    (ht : φ t ≠ 0) (D' : Der S) (hD : ∀ r, D' (φ r) = φ t * φ (D r)) {G' : S}
    (hG : φ G = φ t * G') : IsGiraudSpan D' d (φ F) (φ e * φ t) G' := by
  unfold IsGiraudSpan at h ⊢
  let u : FractionRing R →+* FractionRing S := IsLocalization.map (FractionRing S) φ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ hφ)
  have hu : ∀ r, u (algebraMap R (FractionRing R) r) = algebraMap S (FractionRing S) (φ r) :=
    fun r => IsLocalization.map_eq _ r
  obtain ⟨T, hTdef⟩ : ∃ T, T = algebraMap S (FractionRing S) (φ t) := ⟨_, rfl⟩
  have hT : T ≠ 0 := by
    rw [hTdef]
    exact (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).2 ht
  have hDL : ∀ r, fracDerivation D' (algebraMap S (FractionRing S) r) =
      algebraMap S (FractionRing S) (D' r) := extendDerivation_algebraMap _ D'
  have hDK : ∀ r, fracDerivation D (algebraMap R (FractionRing R) r) =
      algebraMap R (FractionRing R) (D r) := extendDerivation_algebraMap _ D
  -- the derivations of the fraction fields
  have key : ∀ x, fracDerivation D' (u x) = T * u (fracDerivation D x) := by
    intro x
    refine eq_of_leibniz (nonZeroDivisors R) u (δ₁ := fun x => fracDerivation D' (u x))
      (δ₂ := fun x => T * u (fracDerivation D x)) ?_ ?_ ?_ x
    · intro x y
      rw [map_mul, der_mul]
    · intro x y
      rw [der_mul, map_add, map_mul, map_mul]
      ring
    · intro r
      rw [hu, hDL, hD, hDK, hu, map_mul, hTdef]
  have hTD : fracDerivation D' T = T * algebraMap S (FractionRing S) (φ (D t)) := by
    have := key (algebraMap R (FractionRing R) t)
    rwa [hu, hDK, hu, ← hTdef] at this
  set f := algebraMap R (FractionRing R) F / algebraMap R (FractionRing R) e ^ d with hfdef
  set f' := algebraMap S (FractionRing S) (φ F) / algebraMap S (FractionRing S) (φ e * φ t) ^ d
    with hf'def
  have hf : u f = T ^ d * f' := by
    rw [hfdef, hf'def, map_div₀, map_pow, hu, hu, map_mul, mul_pow, ← hTdef,
      mul_comm (_ ^ d) (T ^ d), mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero d hT)]
  -- the spans of the first derivatives of `f'`
  let N : ℕ → Submodule S (FractionRing S) := fun i =>
    Submodule.span S ((fun k => (⇑(fracDerivation D'))^[k] f') '' Set.Iic i)
  have hmono : ∀ {i j : ℕ}, i ≤ j → N i ≤ N j := fun hij =>
    Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 hij))
  have hDN : ∀ i, ∀ x ∈ N i, fracDerivation D' x ∈ N (i + 1) := by
    intro i x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact Submodule.subset_span ⟨k + 1, Set.mem_Iic.2 (Nat.succ_le_succ (Set.mem_Iic.1 hk)),
        Function.iterate_succ_apply' _ _ _⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x hx' hx =>
      have e : fracDerivation D' (c • x) = c • fracDerivation D' x + D' c • x := by
        simp only [Algebra.smul_def]
        rw [der_mul, hDL]
        ring
      rw [e]
      exact add_mem (Submodule.smul_mem _ _ hx)
        (hmono (Nat.le_succ i) (Submodule.smul_mem _ _ hx'))
  -- Giraud's iteration
  have hiter : ∀ i ≤ d, ∃ b ∈ N i, u ((⇑(fracDerivation D))^[i] f) = T ^ (d - i) * b := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨f', Submodule.subset_span ⟨0, Set.mem_Iic.2 le_rfl, rfl⟩, by rw [Nat.sub_zero]; exact hf⟩
    | succ i ih =>
      intro hi
      obtain ⟨b, hb, hub⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨m, hm⟩ : ∃ m, d - i = m + 1 := ⟨d - (i + 1), by omega⟩
      refine ⟨fracDerivation D' b + (((m + 1 : ℕ) : S) * φ (D t)) • b,
        add_mem (hDN i b hb) (hmono (Nat.le_succ i) (Submodule.smul_mem _ _ hb)), ?_⟩
      rw [show d - (i + 1) = m by omega]
      refine mul_left_cancel₀ hT ?_
      rw [Function.iterate_succ_apply', ← key, hub, hm, der_mul, der_pow, hTD, Nat.add_sub_cancel,
        Algebra.smul_def, map_mul, map_natCast]
      ring
  -- the generators, divided by `T`
  let N' := Submodule.span S (Set.range fun k : Fin d => (⇑(fracDerivation D'))^[k] f')
  have hNN : ∀ i < d, N i ≤ N' := fun i hi => Submodule.span_mono (by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨⟨k, lt_of_le_of_lt (Set.mem_Iic.1 hk) hi⟩, rfl⟩)
  have hgen : ∀ i : Fin d, T⁻¹ * u ((⇑(fracDerivation D))^[i] f) ∈ N' := by
    intro i
    obtain ⟨b, hb, hub⟩ := hiter i i.2.le
    obtain ⟨m, hm⟩ : ∃ m, d - i = m + 1 := ⟨d - i - 1, by omega⟩
    rw [hub, hm, pow_succ', mul_assoc, ← mul_assoc T⁻¹, inv_mul_cancel₀ hT, one_mul, hTdef,
      ← map_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hNN i i.2 hb)
  have hall : ∀ x ∈ Submodule.span R
      (Set.range fun i : Fin d => (⇑(fracDerivation D))^[i] f), T⁻¹ * u x ∈ N' := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hgen i
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [Algebra.smul_def, map_mul, hu, mul_left_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  have := hall _ h
  rwa [hu, hG, map_mul, ← hTdef, ← mul_assoc, inv_mul_cancel₀ hT, one_mul] at this

/-- **The points of order `d` lie on the hypersurface.** Let `R` be a local domain with the invariant `IsGiraudSpan D d F e G`, `e ≠ 0`, and `F ∈ (e)^d 𝔪^d`. Then `G ∈ 𝔪`: here `F = e^d x` with `x ∈ 𝔪^d`, so `f' = x` and `D^i x ∈ 𝔪^(d-i) ⊆ 𝔪` for `i < d`. -/
theorem IsGiraudSpan.mem_maximalIdeal [IsLocalRing R] {D : Der R} {d : ℕ} {F e G : R}
    (h : IsGiraudSpan D d F e G) (he : e ≠ 0)
    (hF : F ∈ Ideal.span {e} ^ d * maximalIdeal R ^ d) : G ∈ maximalIdeal R := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton_mul] at hF
  obtain ⟨x, hx, rfl⟩ := hF
  have hf : algebraMap R (FractionRing R) (e ^ d * x) / algebraMap R (FractionRing R) e ^ d =
      algebraMap R (FractionRing R) x := by
    rw [map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero d
      ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 he))]
  have hgen : ∀ i : Fin d, (⇑D)^[i] x ∈ maximalIdeal R := fun i =>
    Ideal.pow_le_self (by omega : d - i ≠ 0)
      (iterate_derivation_mem_pow D _ (d - i) i x (by rwa [Nat.sub_add_cancel i.2.le]))
  have hall : ∀ y ∈ Submodule.span R (Set.range fun i : Fin d =>
      (⇑(fracDerivation D))^[i] (algebraMap R (FractionRing R) x)),
      ∃ z ∈ maximalIdeal R, algebraMap R (FractionRing R) z = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨_, hgen i, (iterate_extendDerivation_algebraMap _ D i x).symm⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨z', hz', rfl⟩ := hy'
      exact ⟨z + z', add_mem hz hz', map_add _ _ _⟩
    | smul r y _ hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨r * z, Ideal.mul_mem_left _ _ hz, by rw [map_mul, Algebra.smul_def]⟩
  unfold IsGiraudSpan at h
  rw [hf] at h
  obtain ⟨z, hz, hzG⟩ := hall _ h
  rwa [IsFractionRing.injective R (FractionRing R) hzG] at hz

end Transfer

/-! ### Regular systems of parameters -/

section Parameters

variable {R : Type*} [CommRing R]

/-- **The exchange.** Let `x_1, ..., x_n ∈ 𝔪` and let `G ∈ (x)` with `G ∉ 𝔪²`. Then `G` can replace some `x_j`: writing `G = Σ c_i x_i`, some `c_j` is a unit, and `c_j x_j = (1 + c_j) G - Σ c_i x'_i` for the new family `x'`. -/
theorem exists_span_update_eq [IsLocalRing R] {n : ℕ} (x : Fin n → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) {G : R} (hG : G ∈ Ideal.span (Set.range x))
    (hG2 : G ∉ maximalIdeal R ^ 2) :
    ∃ j, ∀ T : Set R, Ideal.span (Set.range (Function.update x j G) ∪ T) =
      Ideal.span (Set.range x ∪ T) := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hG
  simp only [smul_eq_mul] at hc
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ maximalIdeal R := by
    by_contra hcon
    replace hcon := not_exists_not.1 hcon
    refine hG2 (hc ▸ Ideal.sum_mem _ fun i _ => ?_)
    rw [pow_two]
    exact Ideal.mul_mem_mul (hcon i) (hx i)
  have hu : IsUnit (c j) := IsLocalRing.notMem_maximalIdeal.1 hj
  have hsum : ∑ i, c i * Function.update x j G i = ∑ i, c i * x i - c j * x j + c j * G := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add Finset.univ (fun i => c i * x i) (Finset.mem_univ j),
      Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)],
      Function.update_self]
    ring
  refine ⟨j, fun T => le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)⟩
  · rintro _ (⟨i, rfl⟩ | hT)
    · by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        exact Ideal.span_mono Set.subset_union_left hG
      · rw [Function.update_of_ne hij]
        exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    · exact Ideal.subset_span (Or.inr hT)
  · rintro _ (⟨i, rfl⟩ | hT)
    · by_cases hij : i = j
      · subst hij
        have hmem : ∀ k, Function.update x i G k ∈
            Ideal.span (Set.range (Function.update x i G) ∪ T) :=
          fun k => Ideal.subset_span (Or.inl ⟨k, rfl⟩)
        have hGm : G ∈ Ideal.span (Set.range (Function.update x i G) ∪ T) := by
          have := hmem i
          rwa [Function.update_self] at this
        refine (Ideal.unit_mul_mem_iff_mem _ hu).1 ?_
        have e : c i * x i = (1 + c i) * G - ∑ k, c k * Function.update x i G k := by
          rw [hsum, hc]
          ring
        rw [e]
        exact sub_mem (Ideal.mul_mem_left _ _ hGm)
          (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hmem k))
      · have := Ideal.subset_span (s := Set.range (Function.update x j G) ∪ T) (Or.inl ⟨i, rfl⟩)
        rwa [Function.update_of_ne hij] at this
    · exact Ideal.subset_span (Or.inr hT)

variable [IsRegularLocalRing R]

/-- **A parameter of a regular centre.** Let `R` be a regular local ring and `I ⊆ 𝔪` an ideal with `R/I` regular, and let `G ∈ I` with `G ∉ 𝔪²`. Then `I` is generated by distinct members `z_1, ..., z_n` of a regular system of parameters of `R`, one of which is `G`. The ideal `I` is generated by members of a regular system of parameters by the proof of `Singularity.Algebra.isRegularLocalRing_quotient_iff_finrank_cotangentImage_eq_height`, and `G` replaces one of them (`exists_span_update_eq`). -/
theorem exists_isRegularSystemOfParameters_span_eq {I : Ideal R} (hI : I ≤ maximalIdeal R)
    (hreg : IsRegularLocalRing (R ⧸ I)) {G : R} (hG : G ∈ I) (hG2 : G ∉ maximalIdeal R ^ 2) :
    ∃ (n : ℕ) (z : Fin n → R) (s : Finset R) (j : Fin n), IsRegularSystemOfParameters s ∧
      Function.Injective z ∧ (∀ i, z i ∈ s) ∧ I = Ideal.span (Set.range z) ∧ z j = G := by
  obtain ⟨m, x, s', hxI, hcot, hxs, hN⟩ := Algebra.exists_regularSystem_cotangentImage I
  generalize Module.finrank (ResidueField R) (Algebra.cotangentImage I) = t at x hxI hcot hxs hN
  set P := Ideal.span (Set.range x)
  have hPI : P ≤ I := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hxI j)
  have hrange : ∀ y : Fin t → R, (Set.range fun j : Fin t => Fin.append y s' ⟨j, by omega⟩) =
      Set.range y := fun y => by
    congr 1
    funext j
    exact Fin.append_left y s' j
  have hPreg := (Algebra.isRegularLocalRing_quotient_span_range (Fin.append x s') hxs hN (i := t)
    (by omega)).1
  rw [hrange] at hPreg
  -- `I = P`, as in the proof of `isRegularLocalRing_quotient_iff_finrank_cotangentImage_eq_height`
  have hIP : I = P := by
    have : IsLocalRing (R ⧸ P) := hPreg.toIsLocalRing
    have hsq : I.map (Ideal.Quotient.mk P) ≤ maximalIdeal (R ⧸ P) ^ 2 := by
      rw [Algebra.maximalIdeal_quotient_eq_map, ← Ideal.map_pow]
      refine (Ideal.map_mono (Algebra.le_sup_sq_of_cotangentImage_le hI hcot)).trans (le_of_eq ?_)
      rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).mpr Ideal.mk_ker.ge, bot_sup_eq]
    have hq : IsRegularLocalRing ((R ⧸ P) ⧸ I.map (Ideal.Quotient.mk P)) :=
      IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPI).symm
    have h0 := Algebra.eq_bot_of_le_maximalIdeal_sq hsq hq
    exact le_antisymm (by simpa [Ideal.mk_ker] using (Ideal.map_eq_bot_iff_le_ker _).mp h0) hPI
  -- `G` replaces one of the `x_j`
  obtain ⟨j, hj⟩ := exists_span_update_eq x (fun i => hI (hxI i)) (hIP.le hG) hG2
  set z := Function.update x j G
  have hzP : Ideal.span (Set.range z) = P := by
    simpa only [Set.union_empty] using hj ∅
  have hzs : Ideal.span (Set.range (Fin.append z s')) = maximalIdeal R := by
    rw [Algebra.range_finAppend, hj, ← Algebra.range_finAppend, hxs]
  obtain ⟨hzreg, hzdim⟩ := Algebra.isRegularLocalRing_quotient_span_range (Fin.append z s') hzs hN
    (i := t) (by omega)
  rw [hrange] at hzreg hzdim
  obtain ⟨s, hs, hzsub, hzinj⟩ := exists_isRegularSystemOfParameters_range_subset z (by
    rw [hzdim, Fintype.card_fin, hN, ← Nat.cast_add]
    congr 1
    omega)
  exact ⟨t, z, s, j, hs, hzinj, fun i => hzsub ⟨i, rfl⟩, hIP.trans hzP.symm,
    Function.update_self _ _ _⟩

omit [IsRegularLocalRing R] in
/-- Two distinct members `a, b` of a regular system of parameters of a regular local ring: `(a)` is prime, `b ∉ (a)` and `a ∉ 𝔪²`. -/
theorem isPrime_span_singleton_of_isRegularSystemOfParameters {B : Type*} [CommRing B]
    [IsRegularLocalRing B] {r : Finset B} (hr : IsRegularSystemOfParameters r) {a b : B}
    (ha : a ∈ r) (hb : b ∈ r) (hab : a ≠ b) :
    (Ideal.span {a}).IsPrime ∧ b ∉ Ideal.span {a} ∧ a ∉ maximalIdeal B ^ 2 := by
  have hy : Ideal.span (Set.range ((↑) : r → B)) = maximalIdeal B := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
    exact hr.1
  have hN : ringKrullDim B = Fintype.card r := by
    rw [Fintype.card_coe]
    exact hr.2.symm
  refine ⟨?_, fun hmem => ?_, hr.notMem_sq ha⟩
  · have := (Algebra.isPrime_and_height_span_image ((↑) : r → B) hy hN {⟨a, ha⟩}).1
    rwa [Set.image_singleton] at this
  · refine notMem_span_ne_of_span_eq_maximalIdeal hy hN ⟨b, hb⟩ (Ideal.span_mono ?_ hmem)
    rw [Set.singleton_subset_iff]
    exact ⟨⟨⟨a, ha⟩, fun h => hab (congrArg Subtype.val h)⟩, rfl⟩

/-- **The parameter on a chart.** Let `R` be a regular local ring, `z_i`, `i ∈ ι`, distinct members of a regular system of parameters, and `B` the localization of the chart `R[(z)/z_j]` at a prime over `𝔪`. For each `i₀` there is `g ∈ B` with `z_{i₀} = z_j g` in `B`, and if `g` is not a unit then `(g)` is prime, does not contain `z_j`, and `g ∉ 𝔪_B²`. For `i₀ = j`, `g = 1`. Otherwise `g = z_{i₀}/z_j` is one of the coordinates of Proposition 7.6.5, and the coordinates in the maximal ideal are distinct members of a regular system of parameters of `B` (`exists_isRegularSystemOfParameters_stratumChartCoord`). -/
theorem exists_chart_parameter {s : Finset R} (hs : IsRegularSystemOfParameters s) {ι : Type*}
    [Fintype ι] (z : ι → R) (hz : Function.Injective z) (hzs : ∀ i, z i ∈ s) (j i₀ : ι)
    (Q : Ideal (idealChart (Ideal.span (Set.range z)) (z j))) [Q.IsPrime]
    (hQ : maximalIdeal R ≤ Q.comap (algebraMap R _)) (B : Type*) [CommRing B] [IsLocalRing B]
    [Algebra (idealChart (Ideal.span (Set.range z)) (z j)) B] [IsLocalization.AtPrime B Q] :
    ∃ g : B, algebraMap _ B (algebraMap R (idealChart (Ideal.span (Set.range z)) (z j)) (z i₀)) =
        algebraMap _ B (algebraMap R (idealChart (Ideal.span (Set.range z)) (z j)) (z j)) * g ∧
      (g ∈ maximalIdeal B → (Ideal.span {g}).IsPrime ∧
        algebraMap _ B (algebraMap R (idealChart (Ideal.span (Set.range z)) (z j)) (z j)) ∉
          Ideal.span {g} ∧ g ∉ maximalIdeal B ^ 2) := by
  by_cases hij : i₀ = j
  · subst hij
    exact ⟨1, (mul_one _).symm, fun h => absurd h (IsLocalRing.notMem_maximalIdeal.2 isUnit_one)⟩
  obtain ⟨d, k, x, hks, -, hrange, hd, hI, hf⟩ := exists_stratumChart_eq hs z hz hzs j
  have hx : Ideal.span (Set.range x) = maximalIdeal R := by rw [hrange]; exact hs.1
  have hd' : ringKrullDim R = Fintype.card (Fin d) := by rw [hd, Fintype.card_fin]
  obtain ⟨i, hi⟩ : z i₀ ∈ Set.range x := hrange ▸ hzs i₀
  have hi0 : (i : ℕ) ≠ 0 := fun h0 => hij (hz (by
    rw [← hi, hf]
    exact congrArg x (Fin.ext h0)))
  have hik : (i : ℕ) ≤ k := by
    by_contra hk
    have hxi : x i ∈ Ideal.span (Set.range fun l : Fin (k + 1) => x ⟨l, by omega⟩) := by
      rw [← hI, hi]
      exact Ideal.subset_span ⟨i₀, rfl⟩
    refine notMem_span_ne_of_span_eq_maximalIdeal hx hd' i (Ideal.span_mono ?_ hxi)
    rintro _ ⟨l, rfl⟩
    exact ⟨⟨⟨l, by omega⟩, fun h => hk (by rw [← h]; exact Nat.le_of_lt_succ l.2)⟩, rfl⟩
  have hmem : z i₀ ∈ Ideal.span (Set.range z) := Ideal.subset_span ⟨i₀, rfl⟩
  refine ⟨algebraMap _ B (⟨algebraMap R _ (z i₀) * IsLocalization.Away.invSelf (z j),
    div_mem_idealChart hmem⟩ : idealChart (Ideal.span (Set.range z)) (z j)), ?_, ?_⟩
  · rw [← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]
  -- the chart is that of the stratum `(x_0, ..., x_k)`
  have key : ∀ (I : Ideal R) (f a : R),
      I = Ideal.span (Set.range fun l : Fin (k + 1) => x ⟨l, by omega⟩) →
      f = x ⟨0, by omega⟩ → a = x i → ∀ (ha : a ∈ I) (Q : Ideal (idealChart I f)) [Q.IsPrime],
      maximalIdeal R ≤ Q.comap (algebraMap R _) →
      ∀ [Algebra (idealChart I f) B] [IsLocalization.AtPrime B Q] (g : B),
      g = algebraMap _ B (⟨algebraMap R _ a * IsLocalization.Away.invSelf f,
        div_mem_idealChart ha⟩ : idealChart I f) → g ∈ maximalIdeal B →
      (Ideal.span {g}).IsPrime ∧ algebraMap _ B (algebraMap R (idealChart I f) f) ∉ Ideal.span {g} ∧
        g ∉ maximalIdeal B ^ 2 := by
    rintro I f a rfl rfl rfl ha Q _ hQ _ _ g rfl hg
    obtain ⟨hreg, r, hr, hmemr, hinj⟩ :=
      exists_isRegularSystemOfParameters_stratumChartCoord x hks hx hd Q hQ B
    have hgc : (⟨algebraMap R _ (x i) * IsLocalization.Away.invSelf _,
        div_mem_idealChart ha⟩ : StratumChart x hks) = stratumChartCoord x hks i := by
      rw [stratumChartCoord, dite_eq_left ⟨hi0, hik⟩]
    have h0c : algebraMap R (StratumChart x hks) (x ⟨0, by omega⟩) =
        stratumChartCoord x hks ⟨0, by omega⟩ :=
      (stratumChartCoord_eq_algebraMap x hks (Or.inl rfl)).symm
    rw [hgc] at hg ⊢
    rw [h0c]
    have hiP : stratumChartCoord x hks i ∈ Q :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff B Q _).1 hg
    have h0P : stratumChartCoord x hks ⟨0, by omega⟩ ∈ Q := by
      rw [← h0c]
      exact hQ (hx ▸ Ideal.subset_span ⟨_, rfl⟩)
    exact isPrime_span_singleton_of_isRegularSystemOfParameters hr (hmemr i hiP) (hmemr _ h0P) fun h =>
      hi0 (congrArg Fin.val (hinj hiP h0P h))
  exact key _ _ _ hI hf hi.symm hmem Q hQ _ rfl

end Parameters

end Singularity.Giraud
