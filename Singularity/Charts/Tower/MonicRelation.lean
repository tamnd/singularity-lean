/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselFunFinite
import Singularity.Charts.Proof.HenselFunGauss
import Singularity.Charts.Proof.MonicRootBound
import Singularity.Charts.Tower.LiftInputs

/-!
# Monic relations of Henselian functions of finite free algebras

A Henselian function `g` of a finite free algebra over the polynomial ring `R[X₁, …, X_e]`
satisfies a monic equation over the base with Henselian coefficients. When the values of `g` over
a Gauss point are small, each coefficient is small there, and overconvergent evaluation writes it
as a power of `ϖ x` times a Henselian function of the variables scaled by `ν`. A monic relation
that holds at the isometric points over a scaled Gauss point then holds at every admissible point,
by the identity principle on the base. Its roots are bounded by the absolute value of `ϖ x`.

## Main results

* `HenselFun.IsHenselFun.pow`, `HenselFun.IsHenselFun.sum`: powers and finite sums of Henselian
  functions are Henselian.
* `HenselFun.exists_monicRelation`: the monic equations of finitely many Henselian functions with
  small values over a Gauss point, and the factorization of their coefficients.
* `HenselFun.monicRelation_spread`: a monic relation at the isometric points over a scaled Gauss
  point holds at every admissible point.
* `HenselFun.absVal_le_of_monicRelation`: the root bound of such a relation.

This is part of item RC-monic of block B4 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

section Ring

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- **Powers** of a Henselian function are Henselian, with the power of the residue. -/
theorem IsHenselFun.pow {f : (A →+* Ω) → Ω} {a : A} (hf : IsHenselFun I f a) (n : ℕ) :
    IsHenselFun I (fun π => f π ^ n) (a ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact (isHenselFun_apply 1).congr fun π _ => (map_one π).symm
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

/-- **Finite sums** of Henselian functions are Henselian, with the sum of the residues. -/
theorem IsHenselFun.sum {ι : Type*} (s : Finset ι) {F : ι → (A →+* Ω) → Ω} {b : ι → A}
    (h : ∀ j ∈ s, IsHenselFun I (F j) (b j)) :
    IsHenselFun I (fun π => ∑ j ∈ s, F j π) (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (isHenselFun_apply 0).congr fun π _ => (map_zero π).symm
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **The root bound of a monic relation.** If `z` is a root of a monic polynomial whose
coefficient of `z ^ j` is `π (b ^ (N - j))` times the value of a Henselian function with residue
`0` at the admissible point `π`, then `|z| ≤ |π b|`. -/
theorem absVal_le_of_monicRelation {N : ℕ} (b : A) {f' : Fin N → (A →+* Ω) → Ω}
    (hf' : ∀ j, IsHenselFun I (f' j) 0) {π : A →+* Ω} (hπ : IsAdmissiblePoint I π) {z : Ω}
    (hz : z ^ N + ∑ j : Fin N, π (b ^ (N - (j : ℕ))) * f' j π * z ^ (j : ℕ) = 0) :
    absVal z ≤ absVal (π b) := by
  refine absVal_le_of_monic_eq_zero (fun j => π (b ^ (N - (j : ℕ))) * f' j π) _ (fun j => ?_) z hz
  rw [map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_right' ((hf' j).absVal_sub_lt_and_le_one hπ).2

end Ring

variable [Algebra k κ] {L : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

local notation "𝒪L" => Valuation.integer (Valuation.comap (algebraMap L Ω) absVal)

/-- The ideal of small constants goes into the ideal of small constants under the base change
of the polynomial ring along an inclusion of subrings. -/
theorem ballCIdeal_le_comap_map {R R' : Subring L} (h : R ≤ R') :
    ballCIdeal R e ≤ (ballCIdeal R' e).comap (MvPolynomial.map (σ := Fin e) (Subring.inclusion h)) :=
  Ideal.span_le.2 fun q hq => by
    obtain ⟨r, hr, rfl⟩ := hq
    rw [SetLike.mem_coe, Ideal.mem_comap, map_C]
    exact C_mem_ballCIdeal hr

/-- Evaluation after the base change along a ring map is evaluation over the composite. -/
theorem evalPt_comp_map {R R' : Subring L} (φ : R →+* R') (P : R' →+* Ω) (s : Fin e → Ω) :
    (evalPt P s).comp (MvPolynomial.map (σ := Fin e) φ) = evalPt (P.comp φ) s :=
  RingHom.ext fun q => by rw [RingHom.comp_apply, evalPt_apply, evalPt_apply, eval₂_map]

/-- **The monic equations at a Gauss point.** Let `g₀ i` be finitely many Henselian functions of
a finite free algebra `E₀` over `R₀[X₁, …, X_e]`, whose values over the Gauss point `s₀` are at
most `ϑ |x i|`, with `ϑ < |ϖ|`. Then each `g₀ i` satisfies a monic equation of degree `N i` with
Henselian coefficients `c i j`, whose roots at an admissible point are the values of `g₀ i` over
it. Moreover there is `ρb < 1` such that for each `ν` with `ρb < |ν|`, over each subring `R` of the
closed unit ball containing a finite set `S`, on the isometric points of the closed polydisc
`c i j = P (ϖ x i) ^ (N i - j) · f' i j` in the variables scaled by `P ν`, with `f' i j` Henselian
of residue `0`. -/
theorem exists_monicRelation (hF1 : FiniteFreeCharpoly κ) (hO3 : OverconvergentEvaluation κ)
    [IsAlgClosed Ω] {R₀ : Subring L} (hR₀ : R₀ ≤ 𝒪L) {E₀ : Type u} [CommRing E₀]
    [Algebra (MvPolynomial (Fin e) R₀) E₀] [Module.Free (MvPolynomial (Fin e) R₀) E₀]
    [Module.Finite (MvPolynomial (Fin e) R₀) E₀] {ι : Type*} [Fintype ι]
    (g₀ : ι → (E₀ →+* Ω) → Ω)
    (hg₀ : ∀ i, ∃ b, IsHenselFun ((ballCIdeal R₀ e).map (algebraMap _ E₀)) (g₀ i) b)
    (x : ι → R₀) (hx : ∀ i, x i ≠ 0) (ϖ : R₀) {ϑ : ℝ≥0} (hϑ : ϑ < absVal ((ϖ : L) : Ω))
    (hL : ∃ r : L, r ≠ 0 ∧ absVal (r : Ω) < 1) {s₀ : Fin e → Ω} (hs₀ : IsGaussTuple L s₀ 1)
    (hfib : ∀ (i : ι) (χ : E₀ →+* Ω),
      χ.comp (algebraMap (MvPolynomial (Fin e) R₀) E₀) =
          evalPt ((algebraMap L Ω).comp R₀.subtype) s₀ →
        absVal (g₀ i χ) ≤ ϑ * absVal ((x i : L) : Ω)) :
    ∃ (N : ι → ℕ) (c : ∀ i, Fin (N i) → (MvPolynomial (Fin e) R₀ →+* Ω) → Ω),
      (∀ i j, ∃ a, IsHenselFun (ballCIdeal R₀ e) (c i j) a) ∧
      (∀ i π, IsAdmissiblePoint (ballCIdeal R₀ e) π → ∀ z,
        (z ^ N i + ∑ j, c i j π * z ^ (j : ℕ) = 0 ↔
          ∃ χ : E₀ →+* Ω, χ.comp (algebraMap _ E₀) = π ∧ g₀ i χ = z)) ∧
      ∃ ρb : ℝ≥0, ρb < 1 ∧ ∀ ν : 𝒪L, ρb < absVal ((ν : L) : Ω) → ∃ S : Finset L,
        (∀ y ∈ S, absVal (y : Ω) ≤ 1) ∧ ∀ (R : Subring L) (hR : R ≤ 𝒪L), (↑S : Set L) ⊆ R →
          ∃ f' : ∀ i, Fin (N i) → (MvPolynomial (Fin e) R →+* Ω) → Ω,
            (∀ i j, IsHenselFun (ballCIdeal R e) (f' i j) 0) ∧
            ∀ i j (P : 𝒪L →+* Ω), IsIsometricPt P → ∀ s : Fin e → Ω, (∀ l, absVal (s l) ≤ 1) →
              c i j (evalPt (P.comp (Subring.inclusion hR₀)) s) =
                P (Subring.inclusion hR₀ ((ϖ * x i) ^ (N i - j))) *
                  f' i j (evalPt (P.comp (Subring.inclusion hR)) fun l => P ν * s l) := by
  classical
  have hR₀' : ∀ r : R₀, absVal ((r : L) : Ω) ≤ 1 := fun r => hR₀ r.2
  choose N c hc hroot using fun i => hF1 ‹_› _ (ballCIdeal R₀ e) E₀ (g₀ i) (hg₀ i)
  refine ⟨N, c, hc, hroot, ?_⟩
  have hπ₀ : IsAdmissiblePoint (ballCIdeal R₀ e) (evalPt ((algebraMap L Ω).comp R₀.subtype) s₀) :=
    isAdmissiblePoint_evalPt hR₀' (isIsometricPt_inclusion R₀) fun l => (hs₀.absVal_eq l).le
  have hO : ∀ i j, ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : 𝒪L, ρ < absVal ((ν : L) : Ω) → ∃ S : Finset L,
      (∀ y ∈ S, absVal (y : Ω) ≤ 1) ∧ ∀ (R : Subring L) (hR : R ≤ 𝒪L), (↑S : Set L) ⊆ R →
        ∃ f' : (MvPolynomial (Fin e) R →+* Ω) → Ω, IsHenselFun (ballCIdeal R e) f' 0 ∧
          ∀ P : 𝒪L →+* Ω, IsIsometricPt P → ∀ s : Fin e → Ω, (∀ l, absVal (s l) ≤ 1) →
            c i j (evalPt (P.comp (Subring.inclusion hR₀)) s) =
              P (Subring.inclusion hR₀ ((ϖ * x i) ^ (N i - j))) *
                f' (evalPt (P.comp (Subring.inclusion hR)) fun l => P ν * s l) := by
    intro i j
    obtain ⟨a, ha⟩ := hc i j
    have hcb : absVal (c i j (evalPt ((algebraMap L Ω).comp R₀.subtype) s₀)) ≤
        (ϑ * absVal ((x i : L) : Ω)) ^ (N i - j) :=
      absVal_coeff_le_of_roots (fun j => c i j _) _ (fun z hz => by
        obtain ⟨χ, hχ, rfl⟩ := (hroot i _ hπ₀ z).1 hz
        exact hfib i χ hχ) j
    have hx0 : 0 < absVal ((x i : L) : Ω) :=
      (Valuation.pos_iff _).2 fun h => hx i (Subtype.ext (Subtype.ext h))
    have hlt : (ϑ * absVal ((x i : L) : Ω)) ^ (N i - j) <
        absVal ((((ϖ * x i) ^ (N i - j) : R₀) : L) : Ω) := by
      simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, map_pow, map_mul]
      exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hϑ hx0) zero_le
        (Nat.sub_ne_zero_of_lt j.isLt)
    obtain ⟨ρ, hρ1, hρ⟩ := hO3 k L e (fun π => c i j (π.comp (MvPolynomial.map
        (σ := Fin e) (Subring.inclusion hR₀)))) ⟨_, ha.comp_ringHom _ (ballCIdeal_le_comap_map hR₀)⟩
      ((algebraMap L Ω).comp (𝒪L).subtype) (isIsometricPt_inclusion _) s₀
      (isGaussPt_of_isGaussTuple hs₀) _ (by rw [evalPt_comp_map]; exact hcb)
      (Subring.inclusion hR₀ ((ϖ * x i) ^ (N i - j))) hlt hL
    refine ⟨ρ, hρ1, fun ν hν => ?_⟩
    obtain ⟨S, hS1, hS⟩ := hρ ν hν
    refine ⟨S, hS1, fun R hR hSR => ?_⟩
    obtain ⟨f', hf'0, hf'⟩ := hS R hR hSR
    refine ⟨f', hf'0, fun P hP s hs => ?_⟩
    have h := hf' P hP s hs
    rwa [evalPt_comp_map] at h
  choose ρ hρ1 hρ using hO
  refine ⟨Finset.univ.sup fun p : (Σ i, Fin (N i)) => ρ p.1 p.2,
    (Finset.sup_lt_iff (by simp)).2 fun p _ => hρ1 p.1 p.2, fun ν hν => ?_⟩
  choose S hS1 hS using fun i j => hρ i j ν (lt_of_le_of_lt
    (Finset.le_sup (f := fun p : (Σ i, Fin (N i)) => ρ p.1 p.2) (Finset.mem_univ ⟨i, j⟩)) hν)
  refine ⟨Finset.univ.biUnion fun p : (Σ i, Fin (N i)) => S p.1 p.2, fun y hy => ?_,
    fun R hR hSR => ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hy
    exact hS1 p.1 p.2 y hp
  choose f' hf'0 hf' using fun i j => hS i j R hR fun y hy =>
    hSR (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨⟨i, j⟩, Finset.mem_univ _, Finset.mem_coe.1 hy⟩))
  exact ⟨f', hf'0, hf'⟩

/-- **The spread of a monic relation.** Let `g` be a Henselian function of a finite free algebra
`E` over `R[X₁, …, X_e]`, for an integrally closed `R` in the closed unit ball. If a monic relation
for `g` with coefficients `q j · f' j` holds at the isometric points over the Gauss point `s₀`
scaled by `ν ≠ 0`, it holds at every admissible point. The relation is a Henselian function of
`E`; its monic equation over the base has roots `0` at the injective scaled Gauss point, so its
coefficients vanish there, hence everywhere.

In the application `ν` is the scale `ν''` of the tower, and nothing here chooses it: `ν'' ∈ K` is
chosen after the `ρb` of `exists_monicRelation` with `max(ρb, |ν_m|) < |ν''| < 1` over all lift
monomials `ν_m`; the ratios `r_m := ν_m / ν''` are required only in `R`, the top chart ring
(hypothesis `hr` of the caller). At the outer Θ stage the input is `X' = U·C(r)·W'`, where `U` is
the Henselian unit factor of the inner stages, supplied by the caller (item B4.5c). -/
theorem monicRelation_spread (hF1 : FiniteFreeCharpoly κ) [IsAlgClosed Ω] {R : Subring L}
    (hR : R ≤ 𝒪L) [IsIntegrallyClosed R] (ν : R) (hν : ν ≠ 0) {s₀ : Fin e → Ω}
    (hs₀ : IsGaussTuple L s₀ 1) {E : Type u} [CommRing E] [Algebra (MvPolynomial (Fin e) R) E]
    [Module.Free (MvPolynomial (Fin e) R) E] [Module.Finite (MvPolynomial (Fin e) R) E]
    (g : (E →+* Ω) → Ω) (hg : ∃ b, IsHenselFun ((ballCIdeal R e).map (algebraMap _ E)) g b)
    (N : ℕ) (q : Fin N → R) (f' : Fin N → (MvPolynomial (Fin e) R →+* Ω) → Ω)
    (hf' : ∀ j, IsHenselFun (ballCIdeal R e) (f' j) 0)
    (hiso : ∀ P : 𝒪L →+* Ω, IsIsometricPt P → ∀ s : Fin e → Ω, (∀ l, absVal (s l) ≤ 1) →
      ∀ χ : E →+* Ω, χ.comp (algebraMap _ E) =
          evalPt (P.comp (Subring.inclusion hR)) (fun l => P (Subring.inclusion hR ν) * s l) →
        g χ ^ N + ∑ j, P (Subring.inclusion hR (q j)) * f' j (χ.comp (algebraMap _ E)) *
          g χ ^ (j : ℕ) = 0) :
    ∀ π, IsAdmissiblePoint (ballCIdeal R e) π → ∀ χ : E →+* Ω, χ.comp (algebraMap _ E) = π →
      g χ ^ N + ∑ j, π (C (q j)) * f' j π * g χ ^ (j : ℕ) = 0 := by
  classical
  obtain ⟨b, hb⟩ := hg
  replace hb : IsHenselFun ((ballCIdeal R e).map (algebraMap _ E)) g b := hb
  have hR' : ∀ r : R, absVal ((r : L) : Ω) ≤ 1 := fun r => hR r.2
  have hs : ∀ l, absVal (((ν : L) : Ω) * s₀ l) ≤ 1 := fun l => by
    rw [map_mul]
    exact mul_le_one' (hR' ν) (hs₀.absVal_eq l).le
  have hπ₀ := isAdmissiblePoint_evalPt hR' (isIsometricPt_inclusion R) hs
  have hh := (hb.pow N).add (IsHenselFun.sum Finset.univ fun j _ =>
    ((isHenselFun_apply (algebraMap (MvPolynomial (Fin e) R) E (C (q j)))).mul
      ((hf' j).comp_ringHom (algebraMap (MvPolynomial (Fin e) R) E) Ideal.le_comap_map)).mul (hb.pow j))
  obtain ⟨M, d, hd, hdroot⟩ := hF1 ‹_› _ (ballCIdeal R e) E _ ⟨_, hh⟩
  have h0 : ∀ j, d j (evalPt ((algebraMap L Ω).comp R.subtype) fun l => (ν : L) * s₀ l) = 0 :=
    coeff_eq_zero_of_roots_eq_zero _ fun z hz => by
      obtain ⟨χ, hχ, rfl⟩ := (hdroot _ hπ₀ z).1 hz
      have h := hiso ((algebraMap L Ω).comp (𝒪L).subtype) (isIsometricPt_inclusion _) s₀
        (fun l => (hs₀.absVal_eq l).le) χ hχ
      have hq : ∀ j, χ (algebraMap _ E (C (q j))) = algebraMap L Ω (q j : L) := fun j => by
        rw [← RingHom.comp_apply χ, hχ, evalPt_apply, eval₂_C]; rfl
      have hq' : ∀ j, algebraMap L Ω ((𝒪L).subtype (Subring.inclusion hR (q j))) =
          algebraMap L Ω (q j : L) := fun j => rfl
      simp only [RingHom.comp_apply] at h ⊢
      rw [hχ] at h ⊢
      simpa only [hq, hq'] using h
  intro π hπ χ hχ
  have hd0 : ∀ j, d j π = 0 := fun j => (hd j).choose_spec.eq_zero_of_injective_evalPt hR'
    (isIsometricPt_inclusion R) hs (Tower.injective_evalPt_scaled hs₀ fun h => hν (Subtype.ext h))
    (h0 j) hπ
  have hz := (hdroot π hπ _).2 ⟨χ, hχ, rfl⟩
  simp only [hd0, zero_mul, Finset.sum_const_zero, add_zero] at hz
  rw [← hχ]
  exact eq_zero_of_pow_eq_zero hz

end Singularity.Charts.HenselFun
