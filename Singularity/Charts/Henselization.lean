/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SeparableDegree
import Singularity.Charts.HensClosure

/-!
# The henselization in the model

This file proves Lemma 20.2.6(d) and (e) of Volume 10, about the henselization `F^h` of a subfield `F` of `Ω = κ((t^ℝ))` (Definition 20.2.5, `Charts.henselization`): the elements of `Ω` that are separable algebraic over `F` and are limits of elements of `F`.

(d) `F^h` is a field containing `F`, its non-zero elements have their absolute values in `|F^×|`, and `g(F^h) = g(F)^h` for an isometric automorphism `g` of `Ω`. If `F ⊆ F' ⊆ F^h`, then `F'^h = F^h`.

(e) If `F` is the field of fractions of a subring `D ⊆ 𝒪`, then `Hens(D) ⊆ F^h ∩ 𝒪`.

## Main definitions and results

* `Charts.limitClosure`: the closure `F̄` of `F`, the field of limits of elements of `F`.
* `Charts.henselizationField`: `F^h` as a field, with `Charts.coe_henselizationField` and `Charts.le_henselizationField`.
* `Charts.exists_absVal_eq_of_mem_henselization`: the absolute values of `F^h` are those of `F`.
* `Charts.image_henselization`: `g(F^h) = g(F)^h`.
* `Charts.henselization_eq_of_le`: `F ⊆ F' ⊆ F^h` gives `F'^h = F^h`.
* `Charts.isHenselClosed_henselization_integer`, `Charts.hensClosure_le_henselization`: Lemma 20.2.6(e).

## The choices

The book writes `g(F)` for the image of `F`, which is a subfield containing `k` when `g` fixes `k`. Here `g` is any isometric ring automorphism of `Ω`, and `g(F)` is any subfield `F'` with `g(F) = F'` as sets, so `g` need not fix `k`.

In (e) the book shows that a Hensel root `ϑ` over `F^h ∩ 𝒪` is a limit of elements of `F` by building a Newton sequence that converges, by the completeness of `Ω`, to a root `ϑ^*`, and then showing `ϑ = ϑ^*`. This file runs Newton's method from `ϑ_0` and compares the iterates with `ϑ` itself: Taylor expansion over `𝒪` gives `|ϑ_{m+1} - ϑ| ≤ |ϑ_m - ϑ|^2`, so the iterates, which lie in `F^h`, tend to `ϑ`, and completeness is not needed. Only `D ⊆ F` is used, not that `F` is the field of fractions of `D`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.

-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The closure `F̄` of a subfield `F` of `Ω`: the field of limits of elements of `F` (proof of Lemma 20.2.6(d)). Limits of sums and products are sums and products of limits, and if `f_m → f ≠ 0`, then `|f_m| = |f|` for large `m` and `f_m^{-1} → f^{-1}`. -/
noncomputable def limitClosure (F : IntermediateField k (HahnSeries ℝ κ)) : IntermediateField k (HahnSeries ℝ κ) :=
  Subfield.toIntermediateField
    { carrier := {f | ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, absVal (f - c) < ε}
      zero_mem' := fun ε hε => ⟨0, F.zero_mem, by rwa [sub_zero, map_zero]⟩
      one_mem' := fun ε hε => ⟨1, F.one_mem, by rwa [sub_self, map_zero]⟩
      add_mem' := fun {f g} hf hg ε hε => by
        obtain ⟨c, hc, h1⟩ := hf ε hε
        obtain ⟨d, hd, h2⟩ := hg ε hε
        refine ⟨c + d, F.add_mem hc hd, ?_⟩
        rw [add_sub_add_comm]
        exact (absVal.map_add _ _).trans_lt (max_lt h1 h2)
      neg_mem' := fun {f} hf ε hε => by
        obtain ⟨c, hc, h1⟩ := hf ε hε
        refine ⟨-c, F.neg_mem hc, ?_⟩
        rwa [neg_sub_neg, Valuation.map_sub_swap]
      mul_mem' := fun {f g} hf hg ε hε => by
        set M : ℝ≥0 := max (max (absVal f) (absVal g)) 1
        have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
        obtain ⟨c, hc, h1⟩ := hf _ (lt_min one_pos (div_pos hε hM))
        obtain ⟨d, hd, h2⟩ := hg _ (lt_min one_pos (div_pos hε hM))
        refine ⟨c * d, F.mul_mem hc hd, ?_⟩
        have hd' : absVal d ≤ M := by
          have : absVal d ≤ max (absVal g) (absVal (g - d)) := by
            simpa using absVal.map_sub g (g - d)
          exact this.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
            ((lt_min_iff.1 h2).1.le.trans (le_max_right _ _)))
        have hεM : ε / M * M = ε := div_mul_cancel₀ ε hM.ne'
        have hfg : f * g - c * d = f * (g - d) + (f - c) * d := by ring
        rw [hfg]
        refine (absVal.map_add _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
        · calc absVal f * absVal (g - d) ≤ M * absVal (g - d) :=
                mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) zero_le
            _ < M * (ε / M) := mul_lt_mul_of_pos_left (lt_min_iff.1 h2).2 hM
            _ = ε := by rw [mul_comm, hεM]
        · calc absVal (f - c) * absVal d ≤ absVal (f - c) * M := mul_le_mul_of_nonneg_left hd' zero_le
            _ < ε / M * M := mul_lt_mul_of_pos_right (lt_min_iff.1 h1).2 hM
            _ = ε := hεM
      inv_mem' := fun f hf ε hε => by
        rcases eq_or_ne f 0 with rfl | hf0
        · exact ⟨0, F.zero_mem, by rwa [inv_zero, sub_zero, map_zero]⟩
        have hpos : 0 < absVal f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 hf0)
        obtain ⟨c, hc, h1⟩ := hf _ (lt_min hpos (mul_pos hε (mul_pos hpos hpos)))
        have hcf : absVal c = absVal f :=
          Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact (lt_min_iff.1 h1).1)
        have hc0 : c ≠ 0 := fun h => hpos.ne' (by rw [← hcf, h, map_zero])
        refine ⟨c⁻¹, F.inv_mem hc, ?_⟩
        rw [inv_sub_inv hf0 hc0, map_div₀, map_mul, hcf, Valuation.map_sub_swap,
          div_lt_iff₀ (mul_pos hpos hpos)]
        exact (lt_min_iff.1 h1).2 }
    fun x ε hε => ⟨algebraMap k _ x, F.algebraMap_mem x, by rwa [sub_self, map_zero]⟩

theorem mem_limitClosure {F : IntermediateField k (HahnSeries ℝ κ)} {f : HahnSeries ℝ κ} :
    f ∈ limitClosure F ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ F, absVal (f - c) < ε :=
  Iff.rfl

theorem le_limitClosure (F : IntermediateField k (HahnSeries ℝ κ)) : F ≤ limitClosure F :=
  fun f hf ε hε => ⟨f, hf, by rwa [sub_self, map_zero]⟩

theorem limitClosure_mono {F F' : IntermediateField k (HahnSeries ℝ κ)} (h : F ≤ F') :
    limitClosure F ≤ limitClosure F' := fun f hf ε hε => by
  obtain ⟨c, hc, h1⟩ := hf ε hε
  exact ⟨c, h hc, h1⟩

/-- The closure is closed: if every element of `F'` is a limit of elements of `F`, then so is every limit of elements of `F'`. -/
theorem limitClosure_le {F F' : IntermediateField k (HahnSeries ℝ κ)} (h : F' ≤ limitClosure F) :
    limitClosure F' ≤ limitClosure F := fun f hf ε hε => by
  obtain ⟨c, hc, h1⟩ := hf ε hε
  obtain ⟨d, hd, h2⟩ := h hc ε hε
  refine ⟨d, hd, ?_⟩
  rw [← sub_add_sub_cancel f c d]
  exact (absVal.map_add _ _).trans_lt (max_lt h1 h2)

/-- A non-zero limit `f` of elements of `F` has its absolute value in `|F^×|`: an element `c ∈ F` with `|f - c| < |f|` has `|c| = |f|`. -/
theorem exists_absVal_eq_of_mem_limitClosure {F : IntermediateField k (HahnSeries ℝ κ)}
    {f : HahnSeries ℝ κ} (hf : f ∈ limitClosure F) (hf0 : f ≠ 0) : ∃ c ∈ F, absVal c = absVal f := by
  obtain ⟨c, hc, h1⟩ := hf _ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 hf0))
  exact ⟨c, hc, Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])⟩

/-- **Lemma 20.2.6(d), the field.** The henselization `F^h`, as a field: the elements separable algebraic over `F` form a field, and so do the limits of elements of `F`. -/
noncomputable def henselizationField (F : IntermediateField k (HahnSeries ℝ κ)) : IntermediateField k (HahnSeries ℝ κ) :=
  (separableClosure F (HahnSeries ℝ κ)).restrictScalars k ⊓ limitClosure F

theorem mem_henselizationField {F : IntermediateField k (HahnSeries ℝ κ)} {f : HahnSeries ℝ κ} :
    f ∈ henselizationField F ↔ IsSeparable F f ∧ f ∈ limitClosure F := by
  rw [henselizationField, IntermediateField.mem_inf, IntermediateField.mem_restrictScalars,
    mem_separableClosure_iff]

theorem coe_henselizationField (F : IntermediateField k (HahnSeries ℝ κ)) :
    (henselizationField F : Set (HahnSeries ℝ κ)) = henselization F :=
  Set.ext fun _ => mem_henselizationField

/-- **Lemma 20.2.6(d).** The henselization `F^h` contains `F`. -/
theorem le_henselizationField (F : IntermediateField k (HahnSeries ℝ κ)) : F ≤ henselizationField F :=
  fun f hf => mem_henselizationField.2
    ⟨isSeparable_algebraMap (F := F) (K := HahnSeries ℝ κ) ⟨f, hf⟩, le_limitClosure F hf⟩

/-- **Lemma 20.2.6(d), the absolute values.** A non-zero element of `F^h` has its absolute value in `|F^×|`. -/
theorem exists_absVal_eq_of_mem_henselization {F : IntermediateField k (HahnSeries ℝ κ)}
    {f : HahnSeries ℝ κ} (hf : f ∈ henselization F) (hf0 : f ≠ 0) : ∃ c ∈ F, absVal c = absVal f :=
  exists_absVal_eq_of_mem_limitClosure hf.2 hf0

/-- If `F ⊆ F'`, then an element separable over `F` is separable over `F'`, and an element separable over `F'` is separable over `F` when every element of `F'` is. -/
theorem isSeparable_iff_of_le {F F' : IntermediateField k (HahnSeries ℝ κ)} (h : F ≤ F')
    (hsep : ∀ x ∈ F', IsSeparable F x) {f : HahnSeries ℝ κ} : IsSeparable F' f ↔ IsSeparable F f := by
  let _ : Algebra F F' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F F' (HahnSeries ℝ κ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsSeparable F F' := ⟨fun x => IsSeparable.tower_bot (E := HahnSeries ℝ κ) (hsep x x.2)⟩
  exact ⟨IsSeparable.of_algebra_isSeparable_of_isSeparable F, IsSeparable.tower_top F'⟩

/-- **Lemma 20.2.6(d).** If `F ⊆ F' ⊆ F^h`, then `F'^h = F^h`. -/
theorem henselization_eq_of_le {F F' : IntermediateField k (HahnSeries ℝ κ)} (h : F ≤ F')
    (h' : F' ≤ henselizationField F) : henselization F' = henselization F := by
  have hsep : ∀ x ∈ F', IsSeparable F x := fun x hx => (mem_henselizationField.1 (h' hx)).1
  have hcl : limitClosure F' = limitClosure F :=
    le_antisymm (limitClosure_le fun x hx => (mem_henselizationField.1 (h' hx)).2) (limitClosure_mono h)
  ext f
  rw [← coe_henselizationField, ← coe_henselizationField, SetLike.mem_coe, SetLike.mem_coe,
    mem_henselizationField, mem_henselizationField, isSeparable_iff_of_le h hsep, hcl]

/-- An element separable over `F` is mapped by a ring automorphism `g` of `Ω` with `g(F) = F'` to an element separable over `F'`. -/
theorem isSeparable_image_of_image_eq {F F' : IntermediateField k (HahnSeries ℝ κ)}
    (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (hgF : g '' (F : Set (HahnSeries ℝ κ)) = F')
    {f : HahnSeries ℝ κ} (hf : IsSeparable F f) : IsSeparable F' (g f) := by
  have hmem : ∀ x : F, g x ∈ F' := fun x => by
    rw [← SetLike.mem_coe, ← hgF]
    exact ⟨x, x.2, rfl⟩
  let φ : F →+* F' :=
    { toFun := fun x => ⟨g x, hmem x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hφ : (algebraMap F' (HahnSeries ℝ κ)).comp φ = (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp
      (algebraMap F (HahnSeries ℝ κ)) := RingHom.ext fun _ => rfl
  have hroot : Polynomial.aeval (g f) ((minpoly F f).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ]
    have h := Polynomial.hom_eval₂ (p := minpoly F f) (f := algebraMap F (HahnSeries ℝ κ))
      (g := (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)) f
    rw [← Polynomial.aeval_def, minpoly.aeval, map_zero] at h
    exact h.symm
  have hs : (minpoly F f).Separable := hf
  exact (hs.map (f := φ)).of_dvd (minpoly.dvd F' (g f) hroot)

/-- An isometric ring automorphism `g` of `Ω` with `g(F) = F'` maps `F^h` into `F'^h`. -/
theorem image_henselization_subset {F F' : IntermediateField k (HahnSeries ℝ κ)}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g)
    (hgF : g '' (F : Set (HahnSeries ℝ κ)) = F') : g '' henselization F ⊆ henselization F' := by
  rintro _ ⟨f, ⟨hsep, hlim⟩, rfl⟩
  refine ⟨isSeparable_image_of_image_eq g hgF hsep, fun ε hε => ?_⟩
  obtain ⟨c, hc, h1⟩ := hlim ε hε
  refine ⟨g c, ?_, ?_⟩
  · rw [← SetLike.mem_coe, ← hgF]
    exact ⟨c, hc, rfl⟩
  · rwa [← map_sub, hg]

/-- **Lemma 20.2.6(d), the image.** An isometric ring automorphism `g` of `Ω` with `g(F) = F'` has `g(F^h) = F'^h`. -/
theorem image_henselization {F F' : IntermediateField k (HahnSeries ℝ κ)}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g)
    (hgF : g '' (F : Set (HahnSeries ℝ κ)) = F') : g '' henselization F = henselization F' := by
  refine (image_henselization_subset hg hgF).antisymm fun f hf => ?_
  have hgF' : g.symm '' (F' : Set (HahnSeries ℝ κ)) = F := by
    rw [← hgF, Set.image_image]
    simp
  exact ⟨g.symm f, image_henselization_subset hg.symm hgF' ⟨f, hf, rfl⟩, g.apply_symm_apply f⟩

/-- Taylor expansion over the valuation ring `𝒪` of `Ω`: if `G` has coefficients in `𝒪` and `x, y ∈ 𝒪`, then `G(x + y) = G(x) + G'(x) y + q y^2` and `G'(x + y) = G'(x) + r y` with `q, r ∈ 𝒪`. -/
theorem exists_taylor_integer {G : Polynomial (HahnSeries ℝ κ)} (hG : ∀ i, absVal (G.coeff i) ≤ 1)
    {x y : HahnSeries ℝ κ} (hx : absVal x ≤ 1) (hy : absVal y ≤ 1) :
    ∃ q r : HahnSeries ℝ κ, absVal q ≤ 1 ∧ absVal r ≤ 1 ∧
      G.eval (x + y) = G.eval x + G.derivative.eval x * y + q * y ^ 2 ∧
      G.derivative.eval (x + y) = G.derivative.eval x + r * y := by
  set O := (absVal (κ := κ)).integer
  have hc : (G.coeffs : Set (HahnSeries ℝ κ)) ⊆ O := fun c hc => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact hG n
  set G₀ := G.toSubring O hc
  have hmap : G₀.map O.subtype = G := Polynomial.map_toSubring _ _ _
  have key : ∀ a : O, G.eval (a : HahnSeries ℝ κ) = ((G₀.eval a : O) : HahnSeries ℝ κ) := fun a => by
    rw [← hmap]
    exact Polynomial.eval_map_apply (f := O.subtype) a
  have key' : ∀ a : O, G.derivative.eval (a : HahnSeries ℝ κ) =
      ((G₀.derivative.eval a : O) : HahnSeries ℝ κ) :=
    fun a => by
      rw [← hmap, Polynomial.derivative_map]
      exact Polynomial.eval_map_apply (f := O.subtype) a
  obtain ⟨q, hq⟩ := G₀.binomExpansion ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨r, hr⟩ := G₀.derivative.evalSubFactor (⟨x, hx⟩ + ⟨y, hy⟩) ⟨x, hx⟩
  refine ⟨q, r, q.2, r.2, ?_, ?_⟩
  · have h := key (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [hq] at h
    rw [show x + y = ((⟨x, hx⟩ + ⟨y, hy⟩ : O) : HahnSeries ℝ κ) from rfl, h,
      show G.eval x = G.eval ((⟨x, hx⟩ : O) : HahnSeries ℝ κ) from rfl, key,
      show G.derivative.eval x = G.derivative.eval ((⟨x, hx⟩ : O) : HahnSeries ℝ κ) from rfl, key']
    rfl
  · have hr' := sub_eq_iff_eq_add'.1 (hr.trans (by rw [add_sub_cancel_left]))
    rw [show x + y = ((⟨x, hx⟩ + ⟨y, hy⟩ : O) : HahnSeries ℝ κ) from rfl, key', hr',
      show G.derivative.eval x = G.derivative.eval ((⟨x, hx⟩ : O) : HahnSeries ℝ κ) from rfl, key']
    rfl

/-- A root `ϑ` of a polynomial over `F` at which the derivative does not vanish is separable over `F`. -/
theorem isSeparable_of_eval_derivative_ne_zero {E : IntermediateField k (HahnSeries ℝ κ)}
    {G : Polynomial (HahnSeries ℝ κ)} (hmonic : G.Monic) (hcoeff : ∀ i, G.coeff i ∈ E) {ϑ : HahnSeries ℝ κ}
    (h0 : G.eval ϑ = 0) (hd : G.derivative.eval ϑ ≠ 0) : IsSeparable E ϑ := by
  obtain ⟨Q, hQ₀⟩ := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap E (HahnSeries ℝ κ)) G).2
    fun n => ⟨⟨_, hcoeff n⟩, rfl⟩
  have hQ : Q.map (algebraMap E (HahnSeries ℝ κ)) = G := hQ₀
  have hQθ : Polynomial.aeval ϑ Q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ, h0]
  have hQ'θ : Polynomial.aeval ϑ (Polynomial.derivative Q) ≠ 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hQ]
    exact hd
  have hint : IsIntegral E ϑ :=
    ⟨Q, Polynomial.monic_of_injective (algebraMap E (HahnSeries ℝ κ)).injective (hQ ▸ hmonic), hQθ⟩
  obtain ⟨R, hR⟩ := minpoly.dvd E ϑ hQθ
  have hd' : Polynomial.derivative (minpoly E ϑ) ≠ 0 := fun h => hQ'θ (by
    rw [hR, Polynomial.derivative_mul, h, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul])
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 hd'

/-- **Lemma 20.2.6(e).** The ring `F^h ∩ 𝒪` is Hensel closed. A Hensel root `ϑ` over it is separable over `F^h`, hence over `F`, because the derivative does not vanish at `ϑ`. It is a limit of elements of `F^h` by Newton's method: with `ϑ_{m+1} = ϑ_m - G(ϑ_m)/G'(ϑ_m)`, Taylor expansion over `𝒪` gives `|ϑ_{m+1} - ϑ| ≤ |ϑ_m - ϑ|^2`. -/
theorem isHenselClosed_henselization_integer (F : IntermediateField k (HahnSeries ℝ κ)) :
    IsHenselClosed ((henselizationField F).toSubalgebra.toSubring ⊓ (absVal (κ := κ)).integer) := by
  set E := henselizationField F
  refine ⟨fun s hs h1 => ?_, fun G hG hc ϑ h0 hd ⟨ϑ₀, hϑ₀, hlt⟩ => ?_⟩
  · rw [Subring.mem_inf] at hs ⊢
    have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
    exact ⟨E.inv_mem hs.1, by rw [Valuation.mem_integer_iff, map_inv₀, h1, inv_one]⟩
  have hcE : ∀ i, G.coeff i ∈ E := fun i => (Subring.mem_inf.1 (hc i)).1
  have hc1 : ∀ i, absVal (G.coeff i) ≤ 1 := fun i => (Subring.mem_inf.1 (hc i)).2
  obtain ⟨hϑ₀E, hϑ₀1⟩ := Subring.mem_inf.1 hϑ₀
  have hϑ₀1 : absVal ϑ₀ ≤ 1 := hϑ₀1
  have hϑ1 : absVal ϑ ≤ 1 := by
    calc absVal ϑ = absVal (ϑ₀ + (ϑ - ϑ₀)) := by rw [add_sub_cancel]
      _ ≤ max (absVal ϑ₀) (absVal (ϑ - ϑ₀)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hϑ₀1 hlt.le
  have hd0 : G.derivative.eval ϑ ≠ 0 := fun h => by rw [h, map_zero] at hd; exact zero_ne_one hd
  refine Subring.mem_inf.2 ⟨mem_henselizationField.2 ⟨?_, ?_⟩, hϑ1⟩
  · exact (isSeparable_iff_of_le (le_henselizationField F)
      (fun x hx => (mem_henselizationField.1 hx).1)).1
      (isSeparable_of_eval_derivative_ne_zero hG hcE h0 hd0)
  -- Newton's method: one step squares the distance to `ϑ`.
  have hstep : ∀ z ∈ E, absVal (z - ϑ) < 1 →
      z - G.eval z / G.derivative.eval z ∈ E ∧
        absVal (z - G.eval z / G.derivative.eval z - ϑ) ≤ absVal (z - ϑ) ^ 2 := by
    intro z hz hzlt
    obtain ⟨q, r, hq, hr, hG1, hG2⟩ := exists_taylor_integer hc1 hϑ1 hzlt.le
    rw [add_sub_cancel] at hG1 hG2
    set u := z - ϑ
    have hrU : absVal (r * u) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hr) hzlt
    have hdz : absVal (G.derivative.eval z) = 1 := by
      rw [hG2, Valuation.map_add_eq_of_lt_left _ (by rw [hd]; exact hrU), hd]
    have hdz0 : G.derivative.eval z ≠ 0 := fun h => by rw [h, map_zero] at hdz; exact zero_ne_one hdz
    have hevalE : ∀ P : Polynomial (HahnSeries ℝ κ), (∀ i, P.coeff i ∈ E) → P.eval z ∈ E := by
      intro P hP
      rw [Polynomial.eval_eq_sum_range]
      exact E.sum_mem fun i _ => E.mul_mem (hP i) (pow_mem hz i)
    refine ⟨E.sub_mem hz (E.div_mem (hevalE G hcE) (hevalE _ fun i => ?_)), ?_⟩
    · rw [Polynomial.coeff_derivative]
      exact E.mul_mem (hcE _) (E.add_mem (E.natCast_mem _) E.one_mem)
    have hid : z - G.eval z / G.derivative.eval z - ϑ =
        u ^ 2 * (r - q) / G.derivative.eval z := by
      rw [eq_div_iff hdz0, sub_right_comm, sub_mul, div_mul_cancel₀ _ hdz0, hG1, hG2, h0,
        show z - ϑ = u from rfl]
      ring
    rw [hid, map_div₀, hdz, div_one, map_mul, map_pow]
    refine mul_le_of_le_one_right zero_le ?_
    calc absVal (r - q) ≤ max (absVal r) (absVal q) := Valuation.map_sub _ _ _
      _ ≤ 1 := max_le hr hq
  -- The iterates.
  have hiter : ∀ m : ℕ, ∃ z ∈ E, absVal (z - ϑ) ≤ absVal (ϑ₀ - ϑ) ^ (2 ^ m) := by
    intro m
    induction m with
    | zero => exact ⟨ϑ₀, hϑ₀E, by rw [pow_zero, pow_one]⟩
    | succ m ih =>
      obtain ⟨z, hz, hzle⟩ := ih
      have hlt' : absVal (ϑ₀ - ϑ) < 1 := by rwa [Valuation.map_sub_swap]
      have hzlt : absVal (z - ϑ) < 1 :=
        lt_of_le_of_lt hzle (pow_lt_one₀ zero_le hlt' (pow_ne_zero _ two_ne_zero))
      obtain ⟨hzE, hzle'⟩ := hstep z hz hzlt
      refine ⟨_, hzE, hzle'.trans ?_⟩
      rw [pow_succ 2 m, pow_mul]
      exact pow_le_pow_left₀ zero_le hzle 2
  -- So `ϑ` is a limit of elements of `F^h`, hence of `F`.
  refine limitClosure_le (fun x hx => (mem_henselizationField.1 hx).2) fun ε hε => ?_
  have hlt' : absVal (ϑ₀ - ϑ) < 1 := by rwa [Valuation.map_sub_swap]
  obtain ⟨m, hm⟩ := NNReal.exists_pow_lt_of_lt_one hε hlt'
  obtain ⟨z, hz, hzle⟩ := hiter m
  refine ⟨z, hz, ?_⟩
  rw [Valuation.map_sub_swap]
  exact lt_of_le_of_lt (hzle.trans (pow_le_pow_of_le_one zero_le hlt'.le (Nat.lt_two_pow_self).le)) hm

/-- **Lemma 20.2.6(e).** If `D ⊆ 𝒪` is a subring contained in a subfield `F`, for instance with `F` its field of fractions, then `Hens(D) ⊆ F^h ∩ 𝒪`. -/
theorem hensClosure_le_henselization {F : IntermediateField k (HahnSeries ℝ κ)}
    {D : Subring (HahnSeries ℝ κ)} (hDF : (D : Set (HahnSeries ℝ κ)) ⊆ F)
    (hD : D ≤ (absVal (κ := κ)).integer) :
    hensClosure D ≤ (henselizationField F).toSubalgebra.toSubring ⊓ (absVal (κ := κ)).integer :=
  hensClosure_le (fun _ hx => Subring.mem_inf.2 ⟨le_henselizationField F (hDF hx), hD hx⟩)
    (isHenselClosed_henselization_integer F)

end Singularity.Charts
