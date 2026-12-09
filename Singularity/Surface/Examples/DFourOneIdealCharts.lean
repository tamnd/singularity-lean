/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Examples.DFourOneIdealBlowup
import Singularity.Surface.Blowup.IdealChartUniversal
import Singularity.Algebra.GenericRegularPerfect
import Singularity.Algebra.Jacobian
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# The charts of the blowup of `X_1` along `I_Q` are regular

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2.

Let `k` be a field and let `A` be a `k`-algebra with elements `x, y, z` such that `A` is the ring
`k[x, y, z]/(z^2 + x^3 + y^3)` (`Singularity.DFourOneIdeal.IsCubicPresentation`). Let `X_1` be the
blowup of `X = Spec A` along `𝔪 = (x, y, z)`. This file computes the rings of the charts of the
blowup of `X_1` along `I_Q` of `Singularity.DFourOneIdeal.idealQ`, and proves that they are regular
when `k` has characteristic 2. This is the chart computation behind the claim of Proposition 2.5.2
that `W` is regular.

On the chart `B = A[𝔪/x]` of `X_1` write `y_1 = y/x`, `z_1 = z/x` and `s = 1 + y_1^3`, so that
`z_1^2 + x s = 0`. The ideal `I_Q` is `Q = (x, z_1, s)` there. The three charts of the blowup of
`Spec B` along `Q` are:

* `B[Q/x] ≅ k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)`, with `x, y_1, z_1/x` going to
  `X_0, X_1, X_2`. In characteristic 2 this ring is regular by the Jacobian criterion, since
  `1 = F + X_0 ∂F/∂X_0 + X_1 ∂F/∂X_1` for `F = X_0 X_2^2 + 1 + X_1^3`.
* `B[Q/z_1] ≅ k[Y, W, W⁻¹]`, with `y_1, x/z_1` going to `Y, W`. Here `x = -s W^2` and
  `z_1 = -s W`.
* `B[Q/s] ≅ k[Y, R]`, with `y_1, z_1/s` going to `Y, R`. Here `x = -s R^2` and `z_1 = s R`.

The chart of `y` is the same with `x` and `y` exchanged. On the chart `A[𝔪/z]` the ideal `I_Q` is
the unit ideal, and `A[𝔪/z] ≅ k[X, Y, (X^3 + Y^3)⁻¹]`, with `x/z, y/z` going to `X, Y`. There `z`
is a unit, so this chart does not meet the exceptional divisor.

Each isomorphism is built in the same way (`Singularity.DFourOneIdeal.idealChartEquivOfInverse`):
a map from the chart to the polynomial ring comes from the universal property of the chart
(`Singularity.idealChartLift`), a map back is given on the variables, and the two composites are
the identity because a map out of a chart is determined by the image of the base ring.

## Main results

* `Singularity.DFourOneIdeal.IsCubicPresentation`: `A = k[x, y, z]/(z^2 + x^3 + y^3)`, stated by
  the universal property of the quotient, and `isCubicPresentation_quotient` for the quotient
  itself.
* `Singularity.DFourOneIdeal.isRegularRing_chartOne`: the ring
  `k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)` is regular in characteristic 2.
* `Singularity.DFourOneIdeal.isRegularRing_chartQ_x`, `isRegularRing_chartQ_z₁` and
  `isRegularRing_chartQ_s`: the three charts `B[Q/x]`, `B[Q/z_1]` and `B[Q/s]` are regular.
* `Singularity.DFourOneIdeal.isRegularRing_idealChart_z`: the chart `A[𝔪/z]` is regular.
* `Singularity.DFourOneIdeal.exists_ringEquiv_idealChart_X₁`, `exists_ringEquiv_idealChart_z₁`,
  `exists_ringEquiv_idealChart_s` and `exists_ringEquiv_idealChart_z`: the isomorphisms of the
  charts with the rings above, with the images of the generators, for computing ideals on the
  charts.
* `Singularity.DFourOneIdeal.isUnit_algebraMap_idealChart_z`: `z` is a unit on `A[𝔪/z]`.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989, Theorem 30.3.
-/

open Ideal MvPolynomial Singularity.Algebra

universe u

namespace Singularity.DFourOneIdeal

/-! ### Maps out of a chart -/

section Chart

variable {R : Type*} [CommRing R] {I : Ideal R} {f : R} {T : Type*} [CommRing T]

/-- If `b` is a nonzerodivisor of `R` and `S` is flat over `R`, then the image of `b` is a
nonzerodivisor of `S`. -/
theorem algebraMap_mem_nonZeroDivisors_of_flat {S : Type*} [CommRing S] [Algebra R S]
    [Module.Flat R S] {b : R} (hb : b ∈ nonZeroDivisors R) :
    algebraMap R S b ∈ nonZeroDivisors S := by
  have hreg : IsSMulRegular S b := Module.Flat.isSMulRegular_of_nonZeroDivisors hb
  rw [mem_nonZeroDivisors_iff_left]
  intro c hc
  apply hreg
  change b • c = b • 0
  rw [smul_zero, Algebra.smul_def]
  exact hc

/-- A nonzerodivisor of `R` stays a nonzerodivisor in the chart `R[I/f]`. -/
theorem algebraMap_mem_nonZeroDivisors_idealChart_of_mem {b : R} (hb : b ∈ nonZeroDivisors R) :
    algebraMap R (idealChart I f) b ∈ nonZeroDivisors (idealChart I f) := by
  have h := algebraMap_mem_nonZeroDivisors_of_flat (S := Localization.Away f) hb
  rw [mem_nonZeroDivisors_iff_left] at h ⊢
  intro c hc
  apply Subtype.val_injective
  exact h _ (congrArg Subtype.val hc)

/-- Two ring maps out of the chart `R[I/f]` are equal if they agree on `R` and send `f` to a
nonzerodivisor. -/
theorem ringHom_idealChart_ext {g₁ g₂ : idealChart I f →+* T}
    (h : g₁.comp (algebraMap R (idealChart I f)) = g₂.comp (algebraMap R (idealChart I f)))
    (hf : g₁ (algebraMap R (idealChart I f) f) ∈ nonZeroDivisors T) : g₁ = g₂ := by
  let := (g₁.comp (algebraMap R (idealChart I f))).toAlgebra
  have e := algHom_idealChart_ext (T := T) (I := I) hf
    { toRingHom := g₁, commutes' := fun _ => rfl }
    { toRingHom := g₂, commutes' := fun r => (RingHom.congr_fun h r).symm }
  exact RingHom.ext fun a => AlgHom.congr_fun e a

/-- Let `g` be a ring map out of `R[I/f]` that restricts to `α` on `R`, with `α f` a
nonzerodivisor. If `t α(f) = α(b)` for some `b ∈ I`, then `g (b/f) = t`. -/
theorem map_idealChartDiv_eq {g : idealChart I f →+* T} {α : R →+* T}
    (hg : g.comp (algebraMap R (idealChart I f)) = α) (hf : α f ∈ nonZeroDivisors T) {b : R}
    (hb : b ∈ I) {t : T} (ht : t * α f = α b) : g (idealChartDiv hb f) = t := by
  refine (mul_cancel_right_mem_nonZeroDivisors hf).1 ?_
  have h := congrArg g (algebraMap_eq_mul_idealChartDiv hb : algebraMap R (idealChart I f) b = _)
  rw [map_mul] at h
  rw [ht, ← hg, RingHom.comp_apply, RingHom.comp_apply, h, mul_comm]

/-- The ring map `R[I/f] → T` given by a ring map `α : R → T` with `I T ⊆ f T`, where `α f` is a
nonzerodivisor (`Singularity.idealChartLift`). -/
noncomputable def chartLift (α : R →+* T) (hI : I.map α ≤ span {α f})
    (hf : α f ∈ nonZeroDivisors T) : idealChart I f →+* T :=
  letI := α.toAlgebra
  (idealChartLift (T := T) hI hf).toRingHom

theorem chartLift_comp (α : R →+* T) (hI : I.map α ≤ span {α f})
    (hf : α f ∈ nonZeroDivisors T) :
    (chartLift α hI hf).comp (algebraMap R (idealChart I f)) = α := by
  let := α.toAlgebra
  exact RingHom.ext fun r => (idealChartLift (T := T) hI hf).commutes r

/-- **A chart as a ring given by generators.** Let `β : R → S` be a ring map with `I S ⊆ f S` and
`β f` a nonzerodivisor, and let `φ : S → R[I/f]` be a ring map over `R`. If each map
`ψ : R[I/f] → S` over `R` is a left inverse of `φ`, then `R[I/f] ≅ S`. -/
noncomputable def idealChartEquivOfInverse {S : Type*} [CommRing S] (β : R →+* S)
    (hf : β f ∈ nonZeroDivisors S) (hI : I.map β ≤ span {β f}) (φ : S →+* idealChart I f)
    (hφ : φ.comp β = algebraMap R (idealChart I f))
    (hinv : ∀ ψ : idealChart I f →+* S, ψ.comp (algebraMap R (idealChart I f)) = β →
      ψ.comp φ = RingHom.id S) :
    idealChart I f ≃+* S :=
  RingEquiv.ofRingHom (chartLift β hI hf) φ (hinv _ (chartLift_comp β hI hf)) (by
    have h1 : (φ.comp (chartLift β hI hf)).comp (algebraMap R (idealChart I f)) =
        algebraMap R (idealChart I f) := by
      rw [RingHom.comp_assoc, chartLift_comp, hφ]
    refine ringHom_idealChart_ext (h1.trans (RingHom.id_comp _).symm) ?_
    rw [show (φ.comp (chartLift β hI hf)) (algebraMap R (idealChart I f) f) =
      algebraMap R (idealChart I f) f from RingHom.congr_fun h1 f]
    exact algebraMap_mem_nonZeroDivisors_idealChart I f)

theorem idealChartEquivOfInverse_algebraMap {S : Type*} [CommRing S] (β : R →+* S)
    (hf : β f ∈ nonZeroDivisors S) (hI : I.map β ≤ span {β f}) (φ : S →+* idealChart I f)
    (hφ : φ.comp β = algebraMap R (idealChart I f))
    (hinv : ∀ ψ : idealChart I f →+* S, ψ.comp (algebraMap R (idealChart I f)) = β →
      ψ.comp φ = RingHom.id S) (r : R) :
    idealChartEquivOfInverse β hf hI φ hφ hinv (algebraMap R (idealChart I f) r) = β r :=
  RingHom.congr_fun (chartLift_comp β hI hf) r

theorem idealChartEquivOfInverse_apply_inv {S : Type*} [CommRing S] (β : R →+* S)
    (hf : β f ∈ nonZeroDivisors S) (hI : I.map β ≤ span {β f}) (φ : S →+* idealChart I f)
    (hφ : φ.comp β = algebraMap R (idealChart I f))
    (hinv : ∀ ψ : idealChart I f →+* S, ψ.comp (algebraMap R (idealChart I f)) = β →
      ψ.comp φ = RingHom.id S) (t : S) :
    idealChartEquivOfInverse β hf hI φ hφ hinv (φ t) = t :=
  (idealChartEquivOfInverse β hf hI φ hφ hinv).apply_symm_apply t

theorem idealChartEquivOfInverse_eq_of_inv {S : Type*} [CommRing S] (β : R →+* S)
    (hf : β f ∈ nonZeroDivisors S) (hI : I.map β ≤ span {β f}) (φ : S →+* idealChart I f)
    (hφ : φ.comp β = algebraMap R (idealChart I f))
    (hinv : ∀ ψ : idealChart I f →+* S, ψ.comp (algebraMap R (idealChart I f)) = β →
      ψ.comp φ = RingHom.id S) {t : S} {a : idealChart I f} (ht : φ t = a) :
    idealChartEquivOfInverse β hf hI φ hφ hinv a = t := by
  rw [← ht]
  exact idealChartEquivOfInverse_apply_inv β hf hI φ hφ hinv t

/-- Under the hypotheses of `Singularity.DFourOneIdeal.idealChartEquivOfInverse`, if `S` is a
regular ring, then so is the chart `R[I/f]`. -/
theorem isRegularRing_idealChart_of_inverse {S : Type*} [CommRing S] [IsRegularRing S]
    (β : R →+* S) (hf : β f ∈ nonZeroDivisors S) (hI : I.map β ≤ span {β f})
    (φ : S →+* idealChart I f) (hφ : φ.comp β = algebraMap R (idealChart I f))
    (hinv : ∀ ψ : idealChart I f →+* S, ψ.comp (algebraMap R (idealChart I f)) = β →
      ψ.comp φ = RingHom.id S) :
    IsRegularRing (idealChart I f) :=
  IsRegularRing.of_ringEquiv (idealChartEquivOfInverse β hf hI φ hφ hinv).symm

end Chart

/-- An ideal with three generators that are multiples of `d` is contained in `(d)`. -/
theorem span_three_le {S : Type*} [CommRing S] {a b c d : S} (ha : d ∣ a) (hb : d ∣ b)
    (hc : d ∣ c) : span {a, b, c} ≤ span {d} := by
  simp only [span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    mem_span_singleton]
  exact ⟨ha, hb, hc⟩

/-! ### The ring `k[x, y, z]/(z^2 + x^3 + y^3)` -/

/-- The `k`-algebra `A` with elements `x, y, z` is `k[x, y, z]/(z^2 + x^3 + y^3)`: ring maps out
of `A` are determined by their values on `k` and on `x, y, z`, and each choice of values with
`c^2 + a^3 + b^3 = 0` comes from a ring map. -/
structure IsCubicPresentation (k : Type u) [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
    (x y z : A) : Prop where
  ext {T : Type u} [CommRing T] {g₁ g₂ : A →+* T} :
    g₁.comp (algebraMap k A) = g₂.comp (algebraMap k A) → g₁ x = g₂ x → g₁ y = g₂ y →
      g₁ z = g₂ z → g₁ = g₂
  lift {T : Type u} [CommRing T] (ι : k →+* T) {a b c : T} (h : c ^ 2 + a ^ 3 + b ^ 3 = 0) :
    ∃ g : A →+* T, g.comp (algebraMap k A) = ι ∧ g x = a ∧ g y = b ∧ g z = c

/-- The polynomial `z^2 + x^3 + y^3` in `k[x, y, z]`, with `x, y, z` the variables `0, 1, 2`. -/
noncomputable abbrev cubic (k : Type u) [CommRing k] : MvPolynomial (Fin 3) k :=
  X 2 ^ 2 + X 0 ^ 3 + X 1 ^ 3

/-- The ring `k[x, y, z]/(z^2 + x^3 + y^3)` of Example 2.5.1. -/
abbrev CubicRing (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 3) k ⧸ span {cubic k}

/-- The quotient `k[x, y, z]/(z^2 + x^3 + y^3)` satisfies `IsCubicPresentation`. -/
theorem isCubicPresentation_quotient (k : Type u) [CommRing k] :
    IsCubicPresentation k (Ideal.Quotient.mk (span {cubic k}) (X 0))
      (Ideal.Quotient.mk (span {cubic k}) (X 1)) (Ideal.Quotient.mk (span {cubic k}) (X 2)) where
  ext {T} _ {g₁ g₂} hk hx hy hz := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_))
    · exact RingHom.congr_fun hk r
    · fin_cases i
      exacts [hx, hy, hz]
  lift {T} _ ι a b c h := by
    have hker : ∀ p ∈ span {cubic k}, eval₂Hom ι ![a, b, c] p = 0 := by
      intro p hp
      obtain ⟨q, rfl⟩ := mem_span_singleton'.1 hp
      rw [map_mul]
      simp only [cubic, map_add, map_pow, eval₂Hom_X', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [h, mul_zero]
    refine ⟨Ideal.Quotient.lift _ _ hker, RingHom.ext fun r => ?_, ?_, ?_, ?_⟩
    · change Ideal.Quotient.lift _ _ hker (Ideal.Quotient.mk _ (C r)) = ι r
      rw [Ideal.Quotient.lift_mk, eval₂Hom_C]
    · rw [Ideal.Quotient.lift_mk, eval₂Hom_X']
      rfl
    · rw [Ideal.Quotient.lift_mk, eval₂Hom_X']
      rfl
    · rw [Ideal.Quotient.lift_mk, eval₂Hom_X']
      rfl

namespace IsCubicPresentation

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {x y z : A}

/-- `IsCubicPresentation` is symmetric in `x` and `y`. -/
theorem swap (hP : IsCubicPresentation k x y z) : IsCubicPresentation k y x z where
  ext hk hy hx hz := hP.ext hk hx hy hz
  lift ι a b c h := by
    obtain ⟨g, hg, hx, hy, hz⟩ := hP.lift ι (a := b) (b := a) (c := c) (by linear_combination h)
    exact ⟨g, hg, hy, hx, hz⟩

end IsCubicPresentation

/-! ### The ring `k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)` -/

section ChartOne

variable (k : Type u) [Field k]

/-- The polynomial `X_0 X_2^2 + 1 + X_1^3`. -/
noncomputable abbrev chartOnePoly : MvPolynomial (Fin 3) k := X 0 * X 2 ^ 2 + 1 + X 1 ^ 3

/-- The ring `k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)` of the chart `B[Q/x]`. -/
abbrev ChartOne : Type u := MvPolynomial (Fin 3) k ⧸ span {chartOnePoly k}

/-- The polynomial `1 + X_i^3` is not zero. -/
theorem one_add_X_pow_three_ne_zero {σ : Type*} (i : σ) :
    (1 + X i ^ 3 : MvPolynomial σ k) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval 0) h
  simp at this

/-- In `k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)` the class of `X_0` is a nonzerodivisor. If
`p X_0 = a F`, then setting `X_0 = 0` gives `a(0, X_1, X_2) (1 + X_1^3) = 0`, so `X_0` divides `a`
and `F` divides `p`. -/
theorem mk_X_zero_mem_nonZeroDivisors :
    Ideal.Quotient.mk (span {chartOnePoly k}) (X 0) ∈ nonZeroDivisors (ChartOne k) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro c hc
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton'] at hc
  obtain ⟨a, ha⟩ := hc
  let e : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k := aeval (Function.update X 0 0)
  have he : ∀ q, q - e q ∈ span {(X 0 : MvPolynomial (Fin 3) k)} := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [e]
    | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, show p * X i - e p * e (X i) = (p - e p) * X i + e p * (X i - e (X i)) by
        ring]
      refine add_mem (mul_mem_right _ _ hp) (mul_mem_left _ _ ?_)
      by_cases hi : i = 0
      · subst hi
        simp [e]
      · simp [e, hi]
  have hF : e (chartOnePoly k) = 1 + X 1 ^ 3 := by
    simp [e, chartOnePoly]
  have he0 : e (X 0) = 0 := by simp [e]
  have h1 := congrArg e ha
  rw [map_mul, map_mul, hF, he0, mul_zero] at h1
  have h3 : e a = 0 := (mul_eq_zero.1 h1).resolve_right (one_add_X_pow_three_ne_zero k 1)
  obtain ⟨b, hb⟩ := mem_span_singleton'.1 (by simpa [h3] using he a)
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton']
  refine ⟨b, mul_right_cancel₀ (X_ne_zero (0 : Fin 3) : (X 0 : MvPolynomial (Fin 3) k) ≠ 0) ?_⟩
  rw [← ha, ← hb]
  ring

/-- **The chart `B[Q/x]` is regular.** In characteristic 2 the ring
`k[X_0, X_1, X_2]/(F)` with `F = X_0 X_2^2 + 1 + X_1^3` is regular: `F + X_0 ∂F/∂X_0 + X_1 ∂F/∂X_1
= 1`, so at each prime one of the partial derivatives is a unit, and the Jacobian criterion
applies. -/
theorem isRegularRing_chartOne (h2 : (2 : k) = 0) : IsRegularRing (ChartOne k) := by
  set F := chartOnePoly k
  have hC2 : (2 : MvPolynomial (Fin 3) k) = 0 := by
    rw [← map_ofNat (C : k →+* MvPolynomial (Fin 3) k) 2, h2, map_zero]
  have hD0 : pderiv 0 F = X 2 ^ 2 := by
    simp [F, chartOnePoly, pderiv_X]
  have hD1 : pderiv 1 F = X 1 ^ 2 := by
    simp only [F, chartOnePoly, map_add, pderiv_X, Derivation.leibniz,
      Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp
    linear_combination hC2
  have hone : (1 : MvPolynomial (Fin 3) k) = F - X 0 * pderiv 0 F - X 1 * pderiv 1 F := by
    rw [hD0, hD1]
    ring
  rw [isRegularRing_iff]
  intro p hp
  let P : PrimeSpectrum (ChartOne k) := ⟨p, hp⟩
  suffices h : P ∈ Singularity.Algebra.regularLocus (ChartOne k) from h
  by_cases h0 : Ideal.Quotient.mk (span {F}) (pderiv 0 F) ∈ p
  · refine regularLocus_quotient_of_derivation (pderiv 1) F ?_
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    intro h1
    apply hp.ne_top
    rw [eq_top_iff_one, ← map_one (Ideal.Quotient.mk (span {F})), hone, map_sub, map_sub,
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self F), zero_sub, map_mul, map_mul]
    exact sub_mem (neg_mem (mul_mem_left _ _ h0)) (mul_mem_left _ _ h1)
  · refine regularLocus_quotient_of_derivation (pderiv 0) F ?_
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    exact h0

end ChartOne

/-! ### The ideal `Q` and the chart of `x` -/

section QIdeal

variable {k : Type u} [Field k] {B : Type u} [CommRing B] (ιB : k →+* B) (X₁ y₁ z₁ : B)

/-- The ideal `Q = (X_1, z_1, 1 + y_1^3)` of a ring `B` with elements `X_1, y_1, z_1`. -/
noncomputable def chartIdeal : Ideal B :=
  span {X₁, z₁, 1 + y₁ ^ 3}

theorem X₁_mem_chartIdeal : X₁ ∈ chartIdeal X₁ y₁ z₁ :=
  subset_span (Set.mem_insert _ _)

theorem z₁_mem_chartIdeal : z₁ ∈ chartIdeal X₁ y₁ z₁ :=
  subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem s_mem_chartIdeal : 1 + y₁ ^ 3 ∈ chartIdeal X₁ y₁ z₁ :=
  subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))

/-- The `k`-algebra `B` (with structure map `ιB`) and its elements `X_1, y_1, z_1` look like the
chart `A[𝔪/x]` with `X_1 = x`, `y_1 = y/x` and `z_1 = z/x`: `z_1^2 + X_1 (1 + y_1^3) = 0`, `X_1`
is a nonzerodivisor, and ring maps out of `B` that send `X_1` to a nonzerodivisor are given by the
images of `k`, `X_1`, `y_1` and `z_1`. -/
structure IsChartX : Prop where
  rel : z₁ ^ 2 + X₁ * (1 + y₁ ^ 3) = 0
  nzd : X₁ ∈ nonZeroDivisors B
  lift {T : Type u} [CommRing T] (ι : k →+* T) {a b c : T} : a ∈ nonZeroDivisors T →
    (a * c) ^ 2 + a ^ 3 + (a * b) ^ 3 = 0 →
      ∃ β : B →+* T, β.comp ιB = ι ∧ β X₁ = a ∧ β y₁ = b ∧ β z₁ = c
  ext {T : Type u} [CommRing T] {g₁ g₂ : B →+* T} : g₁.comp ιB = g₂.comp ιB → g₁ X₁ = g₂ X₁ →
    g₁ X₁ ∈ nonZeroDivisors T → g₁ y₁ = g₂ y₁ → g₁ z₁ = g₂ z₁ → g₁ = g₂

end QIdeal

section XChart

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {x y z : A}
  (hP : IsCubicPresentation k x y z) {M : Ideal A} (hM : M = maxIdeal x y z)
  (hy : y ∈ M) (hz : z ∈ M)

/-- The ideal `Q = (x, z_1, 1 + y_1^3)` of the chart `A[M/x]`, with `y_1 = y/x` and `z_1 = z/x`.
For `M = 𝔪` it is `Singularity.DFourOneIdeal.chartXIdeal`. -/
noncomputable abbrev chartQ : Ideal (idealChart M x) :=
  chartIdeal (algebraMap A _ x) (idealChartDiv hy x) (idealChartDiv hz x)

theorem chartXIdeal_eq_chartQ :
    chartXIdeal x y z = chartQ (mem_maxIdeal_y (x := x) (z := z)) mem_maxIdeal_z :=
  rfl

theorem chartYIdeal_eq_chartQ :
    chartYIdeal x y z = chartQ (x := y) (y := x) (M := maxIdeal x y z)
      (mem_maxIdeal_x (y := y) (z := z)) mem_maxIdeal_z :=
  rfl

/-- On the chart `A[M/x]`, `z_1^2 + x (1 + y_1^3) = 0`. -/
theorem chartX_rel (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) :
    idealChartDiv hz x ^ 2 + algebraMap A (idealChart M x) x * (1 + idealChartDiv hy x ^ 3) =
      0 := by
  have h := congrArg (algebraMap A (idealChart M x)) hf
  simp only [map_add, map_pow, map_zero] at h
  rw [algebraMap_eq_mul_idealChartDiv hy, algebraMap_eq_mul_idealChartDiv hz] at h
  exact (mul_cancel_left_mem_nonZeroDivisors
    (pow_mem (algebraMap_mem_nonZeroDivisors_idealChart M x) 2)).1 (by linear_combination h)

include hP hM in
/-- **Maps out of the chart `A[M/x]`.** Let `ι : k → T` and let `a, b, c ∈ T` with `a` a
nonzerodivisor and `(a c)^2 + a^3 + (a b)^3 = 0`. Then there is a ring map `A[M/x] → T` that is
`ι` on `k` and sends `x, y_1, z_1` to `a, b, c`. -/
theorem exists_chartXLift {T : Type u} [CommRing T] (ι : k →+* T) {a b c : T}
    (ha : a ∈ nonZeroDivisors T) (h : (a * c) ^ 2 + a ^ 3 + (a * b) ^ 3 = 0) :
    ∃ β : idealChart M x →+* T,
      β.comp ((algebraMap A (idealChart M x)).comp (algebraMap k A)) = ι ∧
      β (algebraMap A _ x) = a ∧ β (idealChartDiv hy x) = b ∧ β (idealChartDiv hz x) = c := by
  obtain ⟨α, hαk, hαx, hαy, hαz⟩ := hP.lift ι (a := a) (b := a * b) (c := a * c) h
  have hI : M.map α ≤ span {α x} := by
    rw [hM, map_maxIdeal, hαx, hαy, hαz]
    exact maxIdeal_chart.le
  have hax : α x ∈ nonZeroDivisors T := hαx ▸ ha
  have hc := chartLift_comp α hI hax
  refine ⟨chartLift α hI hax, ?_, ?_, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, hc, hαk]
  · rw [← RingHom.comp_apply (chartLift α hI hax), hc, hαx]
  · refine map_idealChartDiv_eq hc hax hy ?_
    rw [hαx, hαy, mul_comm]
  · refine map_idealChartDiv_eq hc hax hz ?_
    rw [hαx, hαz, mul_comm]

include hP in
/-- **Maps out of the chart `A[M/x]` are determined by `k`, `x`, `y_1` and `z_1`**, if they send
`x` to a nonzerodivisor. -/
theorem chartX_ringHom_ext {T : Type u} [CommRing T] {g₁ g₂ : idealChart M x →+* T}
    (hk : g₁.comp ((algebraMap A (idealChart M x)).comp (algebraMap k A)) =
      g₂.comp ((algebraMap A (idealChart M x)).comp (algebraMap k A)))
    (hX : g₁ (algebraMap A _ x) = g₂ (algebraMap A _ x))
    (hX' : g₁ (algebraMap A _ x) ∈ nonZeroDivisors T)
    (hy₁ : g₁ (idealChartDiv hy x) = g₂ (idealChartDiv hy x))
    (hz₁ : g₁ (idealChartDiv hz x) = g₂ (idealChartDiv hz x)) : g₁ = g₂ := by
  refine ringHom_idealChart_ext (hP.ext ?_ ?_ ?_ ?_) hX'
  · rw [RingHom.comp_assoc, RingHom.comp_assoc]
    exact hk
  · exact hX
  · simp only [RingHom.comp_apply]
    rw [algebraMap_eq_mul_idealChartDiv hy, map_mul, map_mul, hX, hy₁]
  · simp only [RingHom.comp_apply]
    rw [algebraMap_eq_mul_idealChartDiv hz, map_mul, map_mul, hX, hz₁]

include hP hM in
/-- The chart `A[M/x]` with `x`, `y_1 = y/x` and `z_1 = z/x` satisfies
`Singularity.DFourOneIdeal.IsChartX`. -/
theorem isChartX (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) :
    IsChartX ((algebraMap A (idealChart M x)).comp (algebraMap k A)) (algebraMap A _ x)
      (idealChartDiv hy x) (idealChartDiv hz x) where
  rel := chartX_rel hy hz hf
  nzd := algebraMap_mem_nonZeroDivisors_idealChart M x
  lift ι _ _ _ ha h := exists_chartXLift hP hM hy hz ι ha h
  ext hk hX hX' hy₁ hz₁ := chartX_ringHom_ext hP hy hz hk hX hX' hy₁ hz₁

end XChart

/-! ### The three charts of the blowup along `Q` -/

/-- The ring `k[Y, W, W⁻¹]` of the chart `B[Q/z_1]`. -/
abbrev ChartTwo (k : Type u) [Field k] : Type u :=
  Localization.Away (X 1 : MvPolynomial (Fin 2) k)

/-- The ring `k[X, Y, (X^3 + Y^3)⁻¹]` of the chart `A[𝔪/z]`. -/
abbrev ChartZ (k : Type u) [Field k] : Type u :=
  Localization.Away (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) k)

section QCharts

variable {k : Type u} [Field k] {B : Type u} [CommRing B] {ιB : k →+* B} {X₁ y₁ z₁ : B}
  (hB : IsChartX ιB X₁ y₁ z₁)

local notation "toC₁" => algebraMap B (idealChart (chartIdeal X₁ y₁ z₁) X₁)
local notation "toC₂" => algebraMap B (idealChart (chartIdeal X₁ y₁ z₁) z₁)
local notation "toC₃" => algebraMap B (idealChart (chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3))
local notation "mk₁" => Ideal.Quotient.mk (span {chartOnePoly k})
local notation "u₂" => algebraMap (MvPolynomial (Fin 2) k) (ChartTwo k)

include hB in
/-- **The chart `B[Q/X_1]`** is `k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)`, with
`X_1, y_1, z_1/X_1` going to `X_0, X_1, X_2`. -/
theorem exists_ringEquiv_idealChart_X₁ :
    ∃ e : idealChart (chartIdeal X₁ y₁ z₁) X₁ ≃+* ChartOne k,
      (∀ c, e (toC₁ (ιB c)) = mk₁ (C c)) ∧ e (toC₁ X₁) = mk₁ (X 0) ∧ e (toC₁ y₁) = mk₁ (X 1) ∧
        e (toC₁ z₁) = mk₁ (X 0) * mk₁ (X 2) ∧
          e (idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) X₁) = mk₁ (X 2) := by
  have hS : (mk₁ (X 0) * mk₁ (X 2) ^ 2 + 1 + mk₁ (X 1) ^ 3 : ChartOne k) = 0 := by
    rw [← map_pow, ← map_mul, ← map_pow, ← map_one mk₁, ← map_add, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _)
  have ha : (mk₁ (X 0) : ChartOne k) ∈ nonZeroDivisors (ChartOne k) :=
    mk_X_zero_mem_nonZeroDivisors k
  obtain ⟨β, hβk, hβX, hβy, hβz⟩ := hB.lift ((mk₁).comp C) ha (b := mk₁ (X 1))
    (c := mk₁ (X 0) * mk₁ (X 2)) (by linear_combination (mk₁ (X 0) : ChartOne k) ^ 3 * hS)
  have hX₁ : toC₁ X₁ ∈ nonZeroDivisors _ := algebraMap_mem_nonZeroDivisors_idealChart _ X₁
  have hz₁ : toC₁ z₁ = toC₁ X₁ * idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) X₁ :=
    algebraMap_eq_mul_idealChartDiv _
  have hs : toC₁ (1 + y₁ ^ 3) = toC₁ X₁ * idealChartDiv (s_mem_chartIdeal X₁ y₁ z₁) X₁ :=
    algebraMap_eq_mul_idealChartDiv _
  have hrel := congrArg toC₁ hB.rel
  rw [map_add, map_mul, map_pow, map_zero, hz₁, hs] at hrel
  rw [map_add, map_one, map_pow] at hs
  have hF : toC₁ X₁ * idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) X₁ ^ 2 + 1 + toC₁ y₁ ^ 3 = 0 := by
    refine (mul_cancel_left_mem_nonZeroDivisors hX₁).1 ?_
    linear_combination hrel + toC₁ X₁ * hs
  have hker : ∀ p ∈ span {chartOnePoly k},
      eval₂Hom ((toC₁).comp ιB) ![toC₁ X₁, toC₁ y₁, idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) X₁]
        p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := mem_span_singleton'.1 hp
    have h0 : eval₂Hom ((toC₁).comp ιB)
        ![toC₁ X₁, toC₁ y₁, idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) X₁] (chartOnePoly k) =
          0 := by
      simp only [chartOnePoly, map_add, map_mul, map_pow, map_one, eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      exact hF
    rw [map_mul, h0, mul_zero]
  obtain ⟨φ, hφk, hφ0, hφ1, hφ2⟩ : ∃ φ : ChartOne k →+* idealChart (chartIdeal X₁ y₁ z₁) X₁,
      φ.comp ((mk₁).comp C) = (toC₁).comp ιB ∧ φ (mk₁ (X 0)) = toC₁ X₁ ∧
        φ (mk₁ (X 1)) = toC₁ y₁ ∧
        φ (mk₁ (X 2)) = idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) X₁ :=
    ⟨Ideal.Quotient.lift _ _ hker,
      RingHom.ext fun c => show Ideal.Quotient.lift _ _ hker (mk₁ (C c)) = _ from
        (Ideal.Quotient.lift_mk _ _ _).trans (eval₂Hom_C _ _ _),
      (Ideal.Quotient.lift_mk _ _ _).trans (eval₂Hom_X' _ _ _),
      (Ideal.Quotient.lift_mk _ _ _).trans (eval₂Hom_X' _ _ _),
      (Ideal.Quotient.lift_mk _ _ _).trans (eval₂Hom_X' _ _ _)⟩
  have hβX' : β X₁ ∈ nonZeroDivisors (ChartOne k) := hβX ▸ ha
  refine ⟨idealChartEquivOfInverse β hβX' ?_ φ ?_ ?_, fun c => ?_, ?_, ?_, ?_, ?_⟩
  · rw [chartIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      map_add, map_one, map_pow, hβX, hβy, hβz]
    exact span_three_le (dvd_refl _) (dvd_mul_right _ _)
      ⟨-(mk₁ (X 2) : ChartOne k) ^ 2, by linear_combination hS⟩
  · refine Eq.symm (hB.ext ?_ ?_ hX₁ ?_ ?_)
    · rw [RingHom.comp_assoc, hβk, hφk]
    · rw [RingHom.comp_apply, hβX, hφ0]
    · rw [RingHom.comp_apply, hβy, hφ1]
    · rw [RingHom.comp_apply, hβz, map_mul, hφ0, hφ2, hz₁]
  · intro ψ hψ
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_))
    · exact (congrArg ψ (RingHom.congr_fun hφk c)).trans
        ((RingHom.congr_fun hψ (ιB c)).trans (RingHom.congr_fun hβk c))
    · fin_cases i
      · exact (congrArg ψ hφ0).trans ((RingHom.congr_fun hψ X₁).trans hβX)
      · exact (congrArg ψ hφ1).trans ((RingHom.congr_fun hψ y₁).trans hβy)
      · exact (congrArg ψ hφ2).trans (map_idealChartDiv_eq hψ hβX' (z₁_mem_chartIdeal X₁ y₁ z₁)
          (by rw [hβX, hβz, mul_comm]; rfl))
  · rw [idealChartEquivOfInverse_algebraMap]
    exact RingHom.congr_fun hβk c
  · rw [idealChartEquivOfInverse_algebraMap, hβX]
  · rw [idealChartEquivOfInverse_algebraMap, hβy]
  · rw [idealChartEquivOfInverse_algebraMap, hβz]
  · exact idealChartEquivOfInverse_eq_of_inv _ _ _ _ _ _ hφ2

include hB in
/-- **The chart `B[Q/X_1]` is regular** in characteristic 2, by the Jacobian criterion for
`k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)`. -/
theorem isRegularRing_idealChart_X₁ (h2 : (2 : k) = 0) :
    IsRegularRing (idealChart (chartIdeal X₁ y₁ z₁) X₁) := by
  have := isRegularRing_chartOne k h2
  obtain ⟨e, -⟩ := exists_ringEquiv_idealChart_X₁ hB
  exact IsRegularRing.of_ringEquiv e.symm

include hB in
/-- **The chart `B[Q/s]`**, where `s = 1 + y_1^3`, is the polynomial ring `k[Y, R]`, with
`y_1, z_1/s` going to `Y, R`. -/
theorem exists_ringEquiv_idealChart_s :
    ∃ e : idealChart (chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3) ≃+* MvPolynomial (Fin 2) k,
      (∀ c, e (toC₃ (ιB c)) = C c) ∧ e (toC₃ X₁) = -((1 + X 0 ^ 3) * X 1 ^ 2) ∧
        e (toC₃ y₁) = X 0 ∧ e (toC₃ z₁) = (1 + X 0 ^ 3) * X 1 ∧
          e (idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3)) = X 1 := by
  have hs0 : (1 + X 0 ^ 3 : MvPolynomial (Fin 2) k) ≠ 0 := one_add_X_pow_three_ne_zero k 0
  have ha : -((1 + X 0 ^ 3) * X 1 ^ 2 : MvPolynomial (Fin 2) k) ∈ nonZeroDivisors _ :=
    mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.2 (mul_ne_zero hs0 (pow_ne_zero _ (X_ne_zero _))))
  obtain ⟨β, hβk, hβX, hβy, hβz⟩ := hB.lift C ha (b := X 0) (c := (1 + X 0 ^ 3) * X 1)
    (by ring)
  have hβs' : β (1 + y₁ ^ 3) ∈ nonZeroDivisors (MvPolynomial (Fin 2) k) := by
    rw [map_add, map_one, map_pow, hβy]
    exact mem_nonZeroDivisors_of_ne_zero hs0
  have hsC : toC₃ (1 + y₁ ^ 3) ∈ nonZeroDivisors _ :=
    algebraMap_mem_nonZeroDivisors_idealChart _ _
  have hz₁ : toC₃ z₁ = toC₃ (1 + y₁ ^ 3) * idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3) :=
    algebraMap_eq_mul_idealChartDiv _
  have hX₁ : toC₃ X₁ = toC₃ (1 + y₁ ^ 3) * idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3) :=
    algebraMap_eq_mul_idealChartDiv _
  have hsC' : toC₃ (1 + y₁ ^ 3) = 1 + toC₃ y₁ ^ 3 := by rw [map_add, map_one, map_pow]
  have hrel := congrArg toC₃ hB.rel
  rw [map_add, map_mul, map_pow, map_zero, hz₁, hX₁] at hrel
  have hu : idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3) ^ 2 +
      idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3) = 0 :=
    (mul_cancel_left_mem_nonZeroDivisors (pow_mem hsC 2)).1 (by linear_combination hrel)
  obtain ⟨φ, hφk, hφ0, hφ1⟩ : ∃ φ : MvPolynomial (Fin 2) k →+*
      idealChart (chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3), φ.comp C = (toC₃).comp ιB ∧
        φ (X 0) = toC₃ y₁ ∧ φ (X 1) = idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3) :=
    ⟨eval₂Hom ((toC₃).comp ιB)
      ![toC₃ y₁, idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3)],
      eval₂Hom_comp_C _ _, eval₂Hom_X' _ _ _, eval₂Hom_X' _ _ _⟩
  refine ⟨idealChartEquivOfInverse β hβs' ?_ φ ?_ ?_, fun c => ?_, ?_, ?_, ?_, ?_⟩
  · rw [chartIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      hβX, hβz, map_add, map_one, map_pow, hβy]
    exact span_three_le ⟨-(X 1 ^ 2), by ring⟩ (dvd_mul_right _ _) (dvd_refl _)
  · refine Eq.symm (hB.ext ?_ ?_
      (algebraMap_mem_nonZeroDivisors_idealChart_of_mem hB.nzd) ?_ ?_)
    · rw [RingHom.comp_assoc, hβk, hφk]
    · simp only [RingHom.comp_apply, hβX, map_neg, map_mul, map_pow, map_add, map_one, hφ0, hφ1]
      linear_combination hX₁ + toC₃ (1 + y₁ ^ 3) * hu -
        idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3) ^ 2 * hsC'
    · rw [RingHom.comp_apply, hβy, hφ0]
    · simp only [RingHom.comp_apply, hβz, map_mul, map_pow, map_add, map_one, hφ0, hφ1]
      linear_combination hz₁ + idealChartDiv (z₁_mem_chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3) * hsC'
  · intro ψ hψ
    refine MvPolynomial.ringHom_ext (fun c => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact (congrArg ψ (RingHom.congr_fun hφk c)).trans
        ((RingHom.congr_fun hψ (ιB c)).trans (RingHom.congr_fun hβk c))
    · exact (congrArg ψ hφ0).trans ((RingHom.congr_fun hψ y₁).trans hβy)
    · exact (congrArg ψ hφ1).trans (map_idealChartDiv_eq hψ hβs' (z₁_mem_chartIdeal X₁ y₁ z₁)
        (by
          rw [hβz, map_add, map_one, map_pow, hβy]
          simp only [RingHom.id_apply]
          ring))
  · rw [idealChartEquivOfInverse_algebraMap]
    exact RingHom.congr_fun hβk c
  · rw [idealChartEquivOfInverse_algebraMap, hβX]
  · rw [idealChartEquivOfInverse_algebraMap, hβy]
  · rw [idealChartEquivOfInverse_algebraMap, hβz]
  · exact idealChartEquivOfInverse_eq_of_inv _ _ _ _ _ _ hφ1

include hB in
/-- **The chart `B[Q/s]` is regular**, where `s = 1 + y_1^3`, as a polynomial ring. -/
theorem isRegularRing_idealChart_s : IsRegularRing (idealChart (chartIdeal X₁ y₁ z₁) (1 + y₁ ^ 3)) := by
  obtain ⟨e, -⟩ := exists_ringEquiv_idealChart_s hB
  exact IsRegularRing.of_ringEquiv e.symm

include hB in
/-- **The chart `B[Q/z_1]`** is the ring `k[Y, W, W⁻¹]`, with `y_1, X_1/z_1` going to `Y, W`. -/
theorem exists_ringEquiv_idealChart_z₁ :
    ∃ e : idealChart (chartIdeal X₁ y₁ z₁) z₁ ≃+* ChartTwo k,
      (∀ c, e (toC₂ (ιB c)) = u₂ (C c)) ∧ e (toC₂ X₁) = -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) ^ 2) ∧
        e (toC₂ y₁) = u₂ (X 0) ∧ e (toC₂ z₁) = -((1 + u₂ (X 0) ^ 3) * u₂ (X 1)) ∧
          e (idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) z₁) = u₂ (X 1) := by
  have : Module.Flat (MvPolynomial (Fin 2) k) (ChartTwo k) :=
    IsLocalization.flat _ (Submonoid.powers (X 1 : MvPolynomial (Fin 2) k))
  have hW : u₂ (X 1) * IsLocalization.Away.invSelf (S := ChartTwo k) (X 1 : MvPolynomial (Fin 2) k) = 1 :=
    IsLocalization.Away.mul_invSelf _
  have hWu : IsUnit (u₂ (X 1)) := IsUnit.of_mul_eq_one _ hW
  have hs : (1 + u₂ (X 0) ^ 3 : ChartTwo k) ∈ nonZeroDivisors _ := by
    have h := algebraMap_mem_nonZeroDivisors_of_flat (S := ChartTwo k)
      (mem_nonZeroDivisors_of_ne_zero (one_add_X_pow_three_ne_zero k (0 : Fin 2)))
    rwa [map_add, map_one, map_pow] at h
  have ha : -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) ^ 2 : ChartTwo k) ∈ nonZeroDivisors _ := by
    rw [← mul_neg]
    exact mul_mem hs (hWu.pow 2).neg.mem_nonZeroDivisors
  have hc : -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) : ChartTwo k) ∈ nonZeroDivisors _ := by
    rw [← mul_neg]
    exact mul_mem hs hWu.neg.mem_nonZeroDivisors
  obtain ⟨β, hβk, hβX, hβy, hβz⟩ := hB.lift ((u₂).comp C) ha (b := u₂ (X 0))
    (c := -((1 + u₂ (X 0) ^ 3) * u₂ (X 1))) (by ring)
  have hβz' : β z₁ ∈ nonZeroDivisors (ChartTwo k) := hβz ▸ hc
  have hzC : toC₂ z₁ ∈ nonZeroDivisors _ := algebraMap_mem_nonZeroDivisors_idealChart _ _
  have hX₁ : toC₂ X₁ = toC₂ z₁ * idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) z₁ :=
    algebraMap_eq_mul_idealChartDiv _
  have hsC : toC₂ (1 + y₁ ^ 3) = toC₂ z₁ * idealChartDiv (s_mem_chartIdeal X₁ y₁ z₁) z₁ :=
    algebraMap_eq_mul_idealChartDiv _
  have hsC' : toC₂ (1 + y₁ ^ 3) = 1 + toC₂ y₁ ^ 3 := by rw [map_add, map_one, map_pow]
  have hrel := congrArg toC₂ hB.rel
  rw [map_add, map_mul, map_pow, map_zero, hX₁, hsC] at hrel
  have hwt : idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) z₁ *
      idealChartDiv (s_mem_chartIdeal X₁ y₁ z₁) z₁ = -1 :=
    (mul_cancel_left_mem_nonZeroDivisors (pow_mem hzC 2)).1 (by linear_combination hrel)
  have hunit : IsUnit (eval₂Hom ((toC₂).comp ιB)
      ![toC₂ y₁, idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) z₁] (X 1)) := by
    rw [eval₂Hom_X']
    show IsUnit (idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) z₁)
    exact IsUnit.of_mul_eq_one (-idealChartDiv (s_mem_chartIdeal X₁ y₁ z₁) z₁)
      (by linear_combination -hwt)
  obtain ⟨φ, hφu⟩ : ∃ φ : ChartTwo k →+* idealChart (chartIdeal X₁ y₁ z₁) z₁, ∀ p, φ (u₂ p) =
      eval₂Hom ((toC₂).comp ιB) ![toC₂ y₁, idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) z₁] p :=
    ⟨IsLocalization.Away.lift _ hunit, IsLocalization.Away.lift_eq _ hunit⟩
  have hφ0 : φ (u₂ (X 0)) = toC₂ y₁ := (hφu _).trans (eval₂Hom_X' _ _ _)
  have hφ1 : φ (u₂ (X 1)) = idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) z₁ :=
    (hφu _).trans (eval₂Hom_X' _ _ _)
  have hφk : φ.comp ((u₂).comp C) = (toC₂).comp ιB :=
    RingHom.ext fun c => (hφu _).trans (eval₂Hom_C _ _ _)
  refine ⟨idealChartEquivOfInverse β hβz' ?_ φ ?_ ?_, fun c => ?_, ?_, ?_, ?_, ?_⟩
  · rw [chartIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      hβX, hβz, map_add, map_one, map_pow, hβy]
    exact span_three_le ⟨u₂ (X 1), by ring⟩ (dvd_refl _)
      ⟨-IsLocalization.Away.invSelf (S := ChartTwo k) (X 1 : MvPolynomial (Fin 2) k),
        by linear_combination (-(1 + u₂ (X 0) ^ 3 : ChartTwo k)) * hW⟩
  · refine Eq.symm (hB.ext ?_ ?_
      (algebraMap_mem_nonZeroDivisors_idealChart_of_mem hB.nzd) ?_ ?_)
    · rw [RingHom.comp_assoc, hβk, hφk]
    · simp only [RingHom.comp_apply, hβX, map_neg, map_mul, map_pow, map_add, map_one, hφ0, hφ1]
      linear_combination hX₁ + idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) z₁ ^ 2 * hsC -
        idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) z₁ ^ 2 * hsC' +
          toC₂ z₁ * idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) z₁ * hwt
    · rw [RingHom.comp_apply, hβy, hφ0]
    · simp only [RingHom.comp_apply, hβz, map_neg, map_mul, map_pow, map_add, map_one, hφ0, hφ1]
      linear_combination toC₂ z₁ * hwt + idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) z₁ * hsC -
        idealChartDiv (X₁_mem_chartIdeal X₁ y₁ z₁) z₁ * hsC'
  · intro ψ hψ
    refine IsLocalization.ringHom_ext (Submonoid.powers (X 1 : MvPolynomial (Fin 2) k))
      (MvPolynomial.ringHom_ext (fun c => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · exact (congrArg ψ (RingHom.congr_fun hφk c)).trans
        ((RingHom.congr_fun hψ (ιB c)).trans (RingHom.congr_fun hβk c))
    · exact (congrArg ψ hφ0).trans ((RingHom.congr_fun hψ y₁).trans hβy)
    · exact (congrArg ψ hφ1).trans (map_idealChartDiv_eq hψ hβz' (X₁_mem_chartIdeal X₁ y₁ z₁)
        (by
          rw [hβz, hβX]
          simp only [RingHom.comp_apply, RingHom.id_apply]
          ring))
  · rw [idealChartEquivOfInverse_algebraMap]
    exact RingHom.congr_fun hβk c
  · rw [idealChartEquivOfInverse_algebraMap, hβX]
  · rw [idealChartEquivOfInverse_algebraMap, hβy]
  · rw [idealChartEquivOfInverse_algebraMap, hβz]
  · exact idealChartEquivOfInverse_eq_of_inv _ _ _ _ _ _ hφ1

include hB in
/-- **The chart `B[Q/z_1]` is regular**, as a localization of a polynomial ring. -/
theorem isRegularRing_idealChart_z₁ : IsRegularRing (idealChart (chartIdeal X₁ y₁ z₁) z₁) := by
  have : IsRegularRing (ChartTwo k) :=
    isRegularRing_of_isLocalization (Submonoid.powers (X 1 : MvPolynomial (Fin 2) k))
  obtain ⟨e, -⟩ := exists_ringEquiv_idealChart_z₁ hB
  exact IsRegularRing.of_ringEquiv e.symm

end QCharts

section XChartRegular

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {x y z : A}
  (hP : IsCubicPresentation k x y z) {M : Ideal A} (hM : M = maxIdeal x y z)
  (hy : y ∈ M) (hz : z ∈ M)

include hP hM in
/-- **The chart `B[Q/x]` is regular** in characteristic 2, for `B = A[M/x]`. -/
theorem isRegularRing_chartQ_x (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) (h2 : (2 : k) = 0) :
    IsRegularRing (idealChart (chartQ (x := x) hy hz) (algebraMap A (idealChart M x) x)) := by
  have hB := isChartX hP hM hy hz hf
  exact isRegularRing_idealChart_X₁ hB h2

include hP hM in
/-- **The chart `B[Q/z_1]` is regular**, for `B = A[M/x]`. -/
theorem isRegularRing_chartQ_z₁ (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) :
    IsRegularRing (idealChart (chartQ (x := x) hy hz) (idealChartDiv hz x)) := by
  have hB := isChartX hP hM hy hz hf
  exact isRegularRing_idealChart_z₁ hB

include hP hM in
/-- **The chart `B[Q/s]` is regular**, for `B = A[M/x]` and `s = 1 + y_1^3`. -/
theorem isRegularRing_chartQ_s (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) :
    IsRegularRing (idealChart (chartQ (x := x) hy hz) (1 + idealChartDiv hy x ^ 3)) := by
  have hB := isChartX hP hM hy hz hf
  exact isRegularRing_idealChart_s hB

end XChartRegular

/-! ### The chart of `z` -/

section ZChart

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {x y z : A}

local notation "Bz" => idealChart (maxIdeal x y z) z
local notation "x₂" => idealChartDiv (mem_maxIdeal_x (y := y) (z := z)) z
local notation "y₂" => idealChartDiv (mem_maxIdeal_y (x := x) (z := z)) z
local notation "zB" => algebraMap A (idealChart (maxIdeal x y z) z) z
local notation "ιZ" => RingHom.comp (algebraMap A (idealChart (maxIdeal x y z) z)) (algebraMap k A)
local notation "u₀" => algebraMap (MvPolynomial (Fin 2) k) (ChartZ k)

/-- **The chart `A[𝔪/z]`** is the ring `k[X, Y, (X^3 + Y^3)⁻¹]`, with `x/z, y/z` going to `X, Y`;
here `z = -1/(X^3 + Y^3)` is a unit. -/
theorem exists_ringEquiv_idealChart_z (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) :
    ∃ e : Bz ≃+* ChartZ k, (∀ c, e (algebraMap A Bz (algebraMap k A c)) = u₀ (C c)) ∧
      e x₂ = u₀ (X 0) ∧ e y₂ = u₀ (X 1) ∧ IsUnit (e zB) := by
  have hG : (u₀ (X 0) ^ 3 + u₀ (X 1) ^ 3) *
      IsLocalization.Away.invSelf (S := ChartZ k) (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) k) =
        1 := by
    have h := IsLocalization.Away.mul_invSelf (S := ChartZ k)
      (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) k)
    rwa [map_add, map_pow, map_pow] at h
  set Gi := IsLocalization.Away.invSelf (S := ChartZ k)
    (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) k) with hGi
  have hGu : IsUnit Gi := IsUnit.of_mul_eq_one (u₀ (X 0) ^ 3 + u₀ (X 1) ^ 3) (by
    rw [mul_comm]
    exact hG)
  obtain ⟨α, hαk, hαx, hαy, hαz⟩ := hP.lift ((u₀).comp C) (a := -(u₀ (X 0) * Gi))
    (b := -(u₀ (X 1) * Gi)) (c := -Gi) (by linear_combination (-Gi ^ 2) * hG)
  have hαz' : α z ∈ nonZeroDivisors (ChartZ k) := hαz ▸ hGu.neg.mem_nonZeroDivisors
  have hrel := congrArg (algebraMap A Bz) hf
  simp only [map_add, map_pow, map_zero] at hrel
  rw [algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_x (y := y) (z := z)),
    algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_y (x := x) (z := z))] at hrel
  have hzB : zB * (x₂ ^ 3 + y₂ ^ 3) = -1 :=
    (mul_cancel_left_mem_nonZeroDivisors
      (pow_mem (algebraMap_mem_nonZeroDivisors_idealChart (maxIdeal x y z) z) 2)).1
      (by linear_combination hrel)
  have hunit : IsUnit (eval₂Hom ιZ ![x₂, y₂] (X 0 ^ 3 + X 1 ^ 3)) := by
    rw [map_add, map_pow, map_pow, eval₂Hom_X', eval₂Hom_X']
    show IsUnit (x₂ ^ 3 + y₂ ^ 3)
    exact IsUnit.of_mul_eq_one (-zB) (by linear_combination -hzB)
  obtain ⟨φ, hφu⟩ : ∃ φ : ChartZ k →+* Bz, ∀ p, φ (u₀ p) = eval₂Hom ιZ ![x₂, y₂] p :=
    ⟨IsLocalization.Away.lift _ hunit, IsLocalization.Away.lift_eq _ hunit⟩
  have hφ0 : φ (u₀ (X 0)) = x₂ := (hφu _).trans (eval₂Hom_X' _ _ _)
  have hφ1 : φ (u₀ (X 1)) = y₂ := (hφu _).trans (eval₂Hom_X' _ _ _)
  have hφk : φ.comp ((u₀).comp C) = ιZ := RingHom.ext fun c => (hφu _).trans (eval₂Hom_C _ _ _)
  have hφG : φ Gi = -zB := by
    have h1 := congrArg φ hG
    rw [map_mul, map_add, map_pow, map_pow, hφ0, hφ1, map_one] at h1
    linear_combination φ Gi * hzB - zB * h1
  refine ⟨idealChartEquivOfInverse α hαz' ?_ φ ?_ ?_, fun c => ?_, ?_, ?_, ?_⟩
  · rw [map_maxIdeal, hαx, hαy, hαz]
    exact span_three_le ⟨u₀ (X 0), by ring⟩ ⟨u₀ (X 1), by ring⟩ (dvd_refl _)
  · refine hP.ext ?_ ?_ ?_ ?_
    · rw [RingHom.comp_assoc, hαk, hφk]
    · rw [RingHom.comp_apply, hαx, map_neg, map_mul, hφ0, hφG,
        algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_x (y := y) (z := z))]
      ring
    · rw [RingHom.comp_apply, hαy, map_neg, map_mul, hφ1, hφG,
        algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_y (x := x) (z := z))]
      ring
    · rw [RingHom.comp_apply, hαz, map_neg, hφG, neg_neg]
  · intro ψ hψ
    refine IsLocalization.ringHom_ext
      (Submonoid.powers (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) k))
      (MvPolynomial.ringHom_ext (fun c => ?_) (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · exact (congrArg ψ (RingHom.congr_fun hφk c)).trans
        ((RingHom.congr_fun hψ (algebraMap k A c)).trans (RingHom.congr_fun hαk c))
    · exact (congrArg ψ hφ0).trans (map_idealChartDiv_eq hψ hαz'
        (mem_maxIdeal_x (y := y) (z := z)) (by
          rw [hαz, hαx]
          simp only [RingHom.comp_apply, RingHom.id_apply]
          ring))
    · exact (congrArg ψ hφ1).trans (map_idealChartDiv_eq hψ hαz'
        (mem_maxIdeal_y (x := x) (z := z)) (by
          rw [hαz, hαy]
          simp only [RingHom.comp_apply, RingHom.id_apply]
          ring))
  · rw [idealChartEquivOfInverse_algebraMap]
    exact RingHom.congr_fun hαk c
  · exact idealChartEquivOfInverse_eq_of_inv _ _ _ _ _ _ hφ0
  · exact idealChartEquivOfInverse_eq_of_inv _ _ _ _ _ _ hφ1
  · rw [idealChartEquivOfInverse_algebraMap, hαz]
    exact hGu.neg

/-- **The chart `A[𝔪/z]` is regular**, as a localization of a polynomial ring. -/
theorem isRegularRing_idealChart_z (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) : IsRegularRing Bz := by
  have : IsRegularRing (ChartZ k) :=
    isRegularRing_of_isLocalization (Submonoid.powers (X 0 ^ 3 + X 1 ^ 3 : MvPolynomial (Fin 2) k))
  obtain ⟨e, -⟩ := exists_ringEquiv_idealChart_z hP hf
  exact IsRegularRing.of_ringEquiv e.symm

/-- On the chart `A[𝔪/z]`, `z` is a unit, so the chart does not meet the exceptional divisor. -/
theorem isUnit_algebraMap_idealChart_z (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) : IsUnit zB := by
  obtain ⟨e, -, -, -, he⟩ := exists_ringEquiv_idealChart_z hP hf
  exact (isUnit_map_iff e _).1 he

end ZChart

end Singularity.DFourOneIdeal
