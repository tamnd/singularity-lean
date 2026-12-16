/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselSolution

/-!
# Henselian functions: the vocabulary

A function `f` that sends each admissible point `π : A → Ω` of `(A, I)` to a value in `Ω` is
**Henselian with residue `a`** when there are a Hensel system `p` over `A` modulo `I` and a
polynomial `z` in its variables with `z(y₀) ≡ a mod I` such that `f π = z^π(y)` at every solution
`y` of `p` over every admissible `π`. Solutions exist and are unique
(`HenselSystem.existsUnique_isSolution`), so such an `f` is determined on the admissible points by
`(p, z)`.

## Main definitions

* `HenselFun.IsHenselFun I f a`: `f` is Henselian with residue `a`.
* `HenselFun.Closure A I`: the closure properties of the Henselian functions of `(A, I)`: point
  evaluation, ring operations, change of residue, the residue bound, inverses, solutions of square
  systems with Henselian coefficients, and composition.
* `HenselFun.ClosureProperties κ`: the closure properties for every `(A, I)`.
* `HenselFun.ballCIdeal R e`, `HenselFun.IsIsometricPt`, `HenselFun.evalPt`, `HenselFun.IsGaussPt`,
  `HenselFun.HasSmallCoeffs`: the polynomial rings over a subring `R` of a field `L ≤ Ω`, their
  ideal of small constants, isometric points, evaluation and Gauss points.

## Main results

* `HenselFun.isHenselFun_apply`: point evaluation is Henselian.
* `HenselFun.IsHenselFun.of_sub_mem`, `HenselFun.IsHenselFun.congr`: change of residue within its
  class modulo `I`, and agreement on the admissible points.
* `HenselFun.IsHenselFun.absVal_sub_lt_and_le_one`: at an admissible point `π`, `|f π - π a| < 1`
  and `|f π| ≤ 1`.
* `HenselFun.isAdmissiblePoint_evalPt`: an isometric point at a tuple of the closed unit polydisc is
  admissible for the ideal of small constants.

This is item B2 of route R1 for Statement C (issue #1435). The remaining closure properties are
proved in later files; here they are only stated, so that their users can take them as a
hypothesis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.HenselFun

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

section Defs

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- `f` is **Henselian with residue `a`**: there are a Hensel system `p` and a polynomial `z` with
`z(y₀) ≡ a mod I` such that `f π = z^π(y)` at every solution `y` of `p` over every admissible `π`. -/
def IsHenselFun (I : Ideal A) (f : (A →+* Ω) → Ω) (a : A) : Prop :=
  ∃ (p : HenselSystem A I) (z : MvPolynomial (Fin p.m) A), aeval p.y₀ z - a ∈ I ∧
    ∀ π : A →+* Ω, IsAdmissiblePoint I π → ∀ y, p.IsSolution π y → f π = eval₂ π y z

/-- **Point evaluation** `π ↦ π a` is Henselian with residue `a`, by the system with no
variables. -/
theorem isHenselFun_apply (a : A) : IsHenselFun I (fun π : A →+* Ω => π a) a :=
  ⟨HenselSystem.empty, C a, by simp, fun π _ y _ => by rw [eval₂_C]⟩

namespace IsHenselFun

variable {f g : (A →+* HahnSeries ℝ κ) → HahnSeries ℝ κ} {a b : A}

/-- The residue of a Henselian function may be changed within its class modulo `I`. -/
theorem of_sub_mem (hf : IsHenselFun I f a) (h : a - b ∈ I) : IsHenselFun I f b := by
  obtain ⟨p, z, hz, hfz⟩ := hf
  refine ⟨p, z, ?_, hfz⟩
  have := I.add_mem hz h
  rwa [sub_add_sub_cancel] at this

/-- A function that agrees with a Henselian function on the admissible points is Henselian. -/
theorem congr (hf : IsHenselFun I f a) (h : ∀ π, IsAdmissiblePoint I π → g π = f π) :
    IsHenselFun I g a := by
  obtain ⟨p, z, hz, hfz⟩ := hf
  exact ⟨p, z, hz, fun π hπ y hy => (h π hπ).trans (hfz π hπ y hy)⟩

/-- **The residue bound.** At an admissible point `π`, a Henselian function with residue `a` is
within `1` of `π a`, and lies in the closed unit ball. -/
theorem absVal_sub_lt_and_le_one (hf : IsHenselFun I f a) {π : A →+* Ω}
    (hπ : IsAdmissiblePoint I π) : absVal (f π - π a) < 1 ∧ absVal (f π) ≤ 1 := by
  obtain ⟨p, z, hz, hfz⟩ := hf
  obtain ⟨y, hy⟩ := p.exists_isSolution hπ
  have hy1 := p.absVal_le_one_of_isSolution hπ hy
  rw [hfz π hπ y hy]
  refine ⟨?_, absVal_eval₂_le_one hπ.1 hy1 z⟩
  have e : eval₂ π y z - π a =
      (eval₂ π y z - eval₂ π (π ∘ p.y₀) z) + π (aeval p.y₀ z - a) := by
    rw [map_sub, HenselSystem.apply_aeval_eq_eval₂]
    ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt
    (absVal_eval₂_sub_lt hπ.1 hy1 (fun i => hπ.1 _) hy.2 z) (hπ.2 _ hz))

end IsHenselFun

variable (A I) in
/-- **The closure properties** of the Henselian functions of `(A, I)`:
* solutions of Hensel systems exist and are unique over every admissible point;
* point evaluation, sums, products and negatives are Henselian;
* the residue may change within its class modulo `I`, and agreement on admissible points suffices;
* the residue bound;
* inverses, with any inverse of the residue modulo `I` as new residue;
* a square system over `B` with Henselian coefficients and a simple root modulo `I` has Henselian
  solutions;
* a Henselian function of `(B, J)`, composed with such a family of points, is Henselian. -/
structure Closure : Prop where
  /-- Solutions of Hensel systems exist and are unique over admissible points. -/
  existsUnique_isSolution : ∀ (p : HenselSystem A I) {π : A →+* Ω},
    IsAdmissiblePoint I π → ∃! y : Fin p.m → Ω, p.IsSolution π y
  /-- Point evaluation is Henselian. -/
  apply : ∀ a : A, IsHenselFun I (fun π : A →+* Ω => π a) a
  /-- Sums of Henselian functions are Henselian. -/
  add : ∀ {f g : (A →+* Ω) → Ω} {a b : A}, IsHenselFun I f a → IsHenselFun I g b →
    IsHenselFun I (fun π => f π + g π) (a + b)
  /-- Products of Henselian functions are Henselian. -/
  mul : ∀ {f g : (A →+* Ω) → Ω} {a b : A}, IsHenselFun I f a → IsHenselFun I g b →
    IsHenselFun I (fun π => f π * g π) (a * b)
  /-- Negatives of Henselian functions are Henselian. -/
  neg : ∀ {f : (A →+* Ω) → Ω} {a : A}, IsHenselFun I f a → IsHenselFun I (fun π => -f π) (-a)
  /-- Change of residue within its class modulo `I`. -/
  of_sub_mem : ∀ {f : (A →+* Ω) → Ω} {a b : A}, IsHenselFun I f a → a - b ∈ I →
    IsHenselFun I f b
  /-- Agreement on the admissible points. -/
  congr : ∀ {f g : (A →+* Ω) → Ω} {a : A}, IsHenselFun I f a →
    (∀ π, IsAdmissiblePoint I π → g π = f π) → IsHenselFun I g a
  /-- The residue bound. -/
  absVal_sub_lt_and_le_one : ∀ {f : (A →+* Ω) → Ω} {a : A}, IsHenselFun I f a →
    ∀ {π : A →+* Ω}, IsAdmissiblePoint I π → absVal (f π - π a) < 1 ∧ absVal (f π) ≤ 1
  /-- Inverses. -/
  inv : ∀ {f : (A →+* Ω) → Ω} {a u : A}, IsHenselFun I f a → u * a - 1 ∈ I →
    IsHenselFun I (fun π => (f π)⁻¹) u
  /-- Square systems over `B` with Henselian coefficients and a simple root modulo `I` have
  Henselian solutions. -/
  hensel : ∀ {B : Type u} [CommRing B] (T : (A →+* Ω) → (B →+* Ω)) (τ : B →+* A ⧸ I),
    (∀ b a, Ideal.Quotient.mk I a = τ b → IsHenselFun I (fun π => T π b) a) →
    ∀ {m : ℕ} (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → A),
      (∀ i, eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (G i) = 0) →
      IsUnit (eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (jacobianDet G)) →
      ∃ y : (A →+* Ω) → Fin m → Ω, (∀ l, IsHenselFun I (fun π => y π l) (y₀ l)) ∧
        ∀ π : A →+* Ω, IsAdmissiblePoint I π → ∀ i, eval₂ (T π) (y π) (G i) = 0
  /-- Composition: a family of points of `B` with Henselian coordinates, compatible with
  `τ : B → A / I` killing `J`, sends admissible points to admissible points, and a Henselian
  function of `(B, J)` composed with it is Henselian. -/
  comp : ∀ {B : Type u} [CommRing B] (J : Ideal B) (T : (A →+* Ω) → (B →+* Ω))
    (τ : B →+* A ⧸ I),
    (∀ b a, Ideal.Quotient.mk I a = τ b → IsHenselFun I (fun π => T π b) a) →
    (∀ b ∈ J, τ b = 0) →
    (∀ π, IsAdmissiblePoint I π → IsAdmissiblePoint J (T π)) ∧
      ∀ (g : (B →+* Ω) → Ω) (b : B) (a : A), IsHenselFun J g b →
        Ideal.Quotient.mk I a = τ b → IsHenselFun I (fun π => g (T π)) a

end Defs

variable (κ) in
/-- **The closure properties** of the Henselian functions, for every ring `A` and ideal `I`. -/
def ClosureProperties : Prop :=
  ∀ (A : Type u) [CommRing A] (I : Ideal A), Closure (κ := κ) A I

section Polydisc

variable {k : Type u} [Field k] [Algebra k κ] {L : IntermediateField k (HahnSeries ℝ κ)}

/-- The **ideal of small constants** of `R[X₁, …, X_e]`: the ideal generated by the constants of
absolute value `< 1`. -/
noncomputable def ballCIdeal (R : Subring L) (e : ℕ) : Ideal (MvPolynomial (Fin e) R) :=
  Ideal.span {q : MvPolynomial (Fin e) R | ∃ r : R, absVal ((r : L) : Ω) < 1 ∧ q = C r}

theorem C_mem_ballCIdeal {R : Subring L} {e : ℕ} {r : R} (hr : absVal ((r : L) : Ω) < 1) :
    C r ∈ ballCIdeal R e :=
  Ideal.subset_span ⟨r, hr, rfl⟩

/-- `P : R → Ω` is **isometric**: it keeps the absolute value. -/
def IsIsometricPt {R : Subring L} (P : R →+* Ω) : Prop :=
  ∀ r : R, absVal (P r) = absVal ((r : L) : Ω)

/-- The inclusion of `R` in `Ω` is isometric. -/
theorem isIsometricPt_inclusion (R : Subring L) :
    IsIsometricPt ((algebraMap L Ω).comp R.subtype) :=
  fun _ => rfl

/-- **Evaluation** of `R[X₁, …, X_e]` at the tuple `s` over `P : R → Ω`. -/
noncomputable def evalPt {R : Subring L} {e : ℕ} (P : R →+* Ω) (s : Fin e → Ω) :
    MvPolynomial (Fin e) R →+* Ω :=
  eval₂Hom P s

@[simp]
theorem evalPt_apply {R : Subring L} {e : ℕ} (P : R →+* Ω) (s : Fin e → Ω)
    (q : MvPolynomial (Fin e) R) : evalPt P s q = eval₂ P s q :=
  rfl

/-- `s` is a **Gauss point** over `P`: it lies in the closed unit polydisc, and the value of each
polynomial at `s` is at least each of its coefficients in absolute value. -/
def IsGaussPt {R : Subring L} {e : ℕ} (P : R →+* Ω) (s : Fin e → Ω) : Prop :=
  (∀ i, absVal (s i) ≤ 1) ∧
    ∀ (q : MvPolynomial (Fin e) R) (d : Fin e →₀ ℕ), absVal (P (q.coeff d)) ≤ absVal (evalPt P s q)

/-- All the coefficients of `q` have absolute value `< 1`. -/
def HasSmallCoeffs {R : Subring L} {σ : Type*} (q : MvPolynomial σ R) : Prop :=
  ∀ d : σ →₀ ℕ, absVal (((q.coeff d : R) : L) : Ω) < 1

/-- An isometric point at a tuple of the closed unit polydisc is admissible for the ideal of small
constants, when `R` lies in the closed unit ball. -/
theorem isAdmissiblePoint_evalPt {R : Subring L} (hR : ∀ r : R, absVal ((r : L) : Ω) ≤ 1)
    {e : ℕ} {P : R →+* Ω} (hP : IsIsometricPt P) {s : Fin e → Ω} (hs : ∀ i, absVal (s i) ≤ 1) :
    IsAdmissiblePoint (ballCIdeal R e) (evalPt P s) := by
  have hP1 : ∀ r : R, absVal (P r) ≤ 1 := fun r => (hP r).trans_le (hR r)
  refine ⟨fun q => absVal_eval₂_le_one hP1 hs q, fun q hq => ?_⟩
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    rw [evalPt_apply, eval₂_C, hP r]
    exact hr
  | zero => rw [map_zero, map_zero]; exact zero_lt_one
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (absVal_eval₂_le_one hP1 hs a)) hx

end Polydisc

end Singularity.Charts.HenselFun
