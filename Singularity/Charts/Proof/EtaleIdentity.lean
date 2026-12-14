/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Artinian.Ring
import Singularity.Charts.Proof.DeltaHensel

/-!
# The identity principle for Hensel solutions

This file is part II-a of the patch base of route Θ for Statement C♭ (item Θ3 of Statement C). Existence in Lemma A defines a specialization of a patch ring by evaluating at the Hensel solutions of square systems over a point `π`. This file proves the identity principle that makes that definition well defined: if a polynomial in the solution vanishes at one injective point, then it vanishes at every point.

## Main results

* `Charts.jacobianDet`, `Charts.SystemEtale`: the Jacobian determinant of a square system `G` over `A` in `m` variables, and the étale `A`-algebra `(A[Y] / (G))_J`. It is étale (`Charts.SystemEtale.etale`). A point of `A[Y]` that kills `G` and inverts `J` factors through it uniquely (`SystemEtale.lift`, `SystemEtale.ringHom_ext`).
* `Charts.exists_isIdempotentElem_of_etale`: let `E` be étale over a normal domain `A` and let `φ : E → F` be a ring hom to a field that is injective on `A`. If `φ z = 0`, then some idempotent `ε` with `φ ε = 0` has `z ^ n (1 - ε) = 0`.
* `Charts.IsAdmissiblePoint`, `Charts.HenselSystem`, `Charts.HenselSystem.IsSolution`: a ring hom `π : A → Ω` with `|π a| ≤ 1` for all `a` and `|π a| < 1` on an ideal `I`; a square system with a root `y₀` modulo `I` and Jacobian a unit modulo `I`; a solution `y` over `π` with `|y - π y₀| < 1`.
* `Charts.HenselSystem.eval₂_eq_zero`: for a normal domain `A` and a prime `I`, if a polynomial `q` vanishes at a solution over one injective admissible point, then it vanishes at every solution over every admissible point.

## The proofs

A solution `y` over an admissible `π` gives a ring hom `χ : E → 𝒪` from the étale algebra into the closed unit ball. Modulo the open unit ball, `χ` is the residue of `π` after the reduction `ρ : E → A / I` at `y₀`: both factor `E` through the same point of `A[Y]`, so they agree by the uniqueness of the factorization. Over the injective point, `z = q(Y)` maps to `0`, so the idempotent `ε` of `exists_isIdempotentElem_of_etale` maps to `0`. Its reduction `ρ ε` is an idempotent of the domain `A / I`, so it is `0` or `1`, and it is `0` because `χ₀ ε = 0`. Over any other admissible point, `χ ε` is an idempotent of `𝒪`, so `0` or `1`, and it is `0` because its residue is the residue of `ρ ε = 0`. Then `χ z ^ n = 0`, so `q(y) = χ z = 0`.

The idempotent lemma: over the fraction field `K` of `A`, the algebra `K ⊗ E` is étale, hence finite and Artinian, so a power of `z` generates an idempotent ideal there: `z ^ (n + 1) y = z ^ n` for some `y`, and `e = (z y) ^ (n + 1)` is an idempotent with `z ^ (n + 1) (1 - e) = 0`. It is integral over `E`, so it comes from `E ⊗ (integral closure of A in K) = E`, because smooth base change keeps integral closures (`TensorProduct.toIntegralClosure_bijective_of_smooth`) and `A` is normal. The map `E ⊗ K → F` built from `φ` and the field map `K → F` sends `e` to `(φ z φ y) ^ (n + 1) = 0`.

## The choices

* The points are abstract: `A` is any normal domain, not a subring of `Ω`. Existence in Lemma A uses the base ring `localRing(D₀)[τ][δ₀⁻¹]` with the inclusion as the injective point and the specialization `τ ↦ t` as the other point.
* No uniqueness of solutions is used or proved. Since the principle holds for every solution over every admissible point, a value `q(y)` defined with any chosen solution does not depend on the choice.
* The étale algebra is the concrete localization `(A[Y] / (G))_J`, with its universal property stated for any target ring, so no universe or existential packaging is needed.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal
open scoped TensorProduct

universe u v

namespace Singularity.Charts

/-! ### The étale algebra of a square system -/

section Etale

variable {A : Type u} [CommRing A] {m : ℕ}

/-- The Jacobian determinant `det (∂ G_i / ∂ Y_j)` of a square system `G` over `A`. -/
noncomputable def jacobianDet (G : Fin m → MvPolynomial (Fin m) A) : MvPolynomial (Fin m) A :=
  (Matrix.of fun i j => pderiv j (G i)).det

/-- The quotient `A[Y] / (G)` of a square system `G`. -/
abbrev SystemQuot (G : Fin m → MvPolynomial (Fin m) A) : Type u :=
  MvPolynomial (Fin m) A ⧸ Ideal.span (Set.range G)

/-- The étale algebra `(A[Y] / (G))_J` of a square system `G`, with `J` its Jacobian determinant. -/
abbrev SystemEtale (G : Fin m → MvPolynomial (Fin m) A) : Type u :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range G)) (jacobianDet G))

namespace SystemEtale

variable (G : Fin m → MvPolynomial (Fin m) A)

/-- The map `A[Y] → (A[Y] / (G))_J`. -/
noncomputable def ofPoly : MvPolynomial (Fin m) A →ₐ[A] SystemEtale G :=
  (IsScalarTower.toAlgHom A (SystemQuot G) (SystemEtale G)).comp (Ideal.Quotient.mkₐ A _)

theorem ofPoly_apply (p : MvPolynomial (Fin m) A) :
    ofPoly G p = algebraMap (SystemQuot G) (SystemEtale G) (Ideal.Quotient.mk _ p) :=
  rfl

/-- The algebra `(A[Y] / (G))_J` is étale over `A`: the system and the inverse of `J` form a submersive presentation of relative dimension `0`. -/
instance etale : Algebra.Etale A (SystemEtale G) := by
  classical
  set d := Ideal.Quotient.mk (Ideal.span (Set.range G)) (jacobianDet G)
  let P : Algebra.PreSubmersivePresentation A (SystemQuot G) (Fin m) (Fin m) :=
    .naive (v := G) id Function.injective_id
  have hval : (aeval P.val : MvPolynomial (Fin m) A →ₐ[A] SystemQuot G) =
      Ideal.Quotient.mkₐ A _ := by
    ext i
    simp only [aeval_X]
    rfl
  have hJ : P.jacobiMatrix = (Matrix.of fun i j => pderiv j (G i)).transpose := by
    ext i j
    rw [P.jacobiMatrix_apply]
    rfl
  have hP : P.jacobian = d := by
    rw [P.jacobian_eq_jacobiMatrix_det, hJ, Matrix.det_transpose,
      Algebra.Generators.algebraMap_apply]
    exact DFunLike.congr_fun hval (jacobianDet G)
  let Q : Algebra.PreSubmersivePresentation (SystemQuot G) (SystemEtale G) Unit Unit :=
    .localizationAway (SystemEtale G) d
  have hd : IsUnit (algebraMap (SystemQuot G) (SystemEtale G) d) :=
    IsLocalization.Away.algebraMap_isUnit d
  let R : Algebra.SubmersivePresentation A (SystemEtale G) (Unit ⊕ Fin m) (Unit ⊕ Fin m) :=
    { Q.comp P with
      jacobian_isUnit := by
        show IsUnit (Q.comp P).jacobian
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, hP,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
        exact hd.mul hd }
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 A (SystemEtale G) :=
    R.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance

variable {G}

/-- A ring hom from `A[Y]` that kills the system kills the ideal `(G)`. -/
theorem span_le_ker {D : Type v} [CommRing D] {φ : MvPolynomial (Fin m) A →+* D}
    (h0 : ∀ i, φ (G i) = 0) : Ideal.span (Set.range G) ≤ RingHom.ker φ :=
  Ideal.span_le.2 (Set.range_subset_iff.2 fun i => RingHom.mem_ker.2 (h0 i))

/-- A point `φ` of `A[Y]` that kills the system and inverts its Jacobian factors through `(A[Y] / (G))_J`. -/
noncomputable def lift {D : Type v} [CommRing D] (φ : MvPolynomial (Fin m) A →+* D)
    (h0 : ∀ i, φ (G i) = 0) (hu : IsUnit (φ (jacobianDet G))) : SystemEtale G →+* D :=
  IsLocalization.Away.lift (Ideal.Quotient.mk (Ideal.span (Set.range G)) (jacobianDet G))
    (g := Ideal.Quotient.lift _ φ fun _ ha => RingHom.mem_ker.1 (span_le_ker h0 ha))
    (by rwa [Ideal.Quotient.lift_mk])

theorem lift_ofPoly {D : Type v} [CommRing D] (φ : MvPolynomial (Fin m) A →+* D)
    (h0 : ∀ i, φ (G i) = 0) (hu : IsUnit (φ (jacobianDet G))) (p : MvPolynomial (Fin m) A) :
    lift φ h0 hu (ofPoly G p) = φ p := by
  rw [ofPoly_apply, lift, IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]

/-- Two ring homs out of `(A[Y] / (G))_J` that agree on `A[Y]` are equal. -/
theorem ringHom_ext {D : Type v} [CommRing D] {χ χ' : SystemEtale G →+* D}
    (h : ∀ p, χ (ofPoly G p) = χ' (ofPoly G p)) : χ = χ' := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (Ideal.Quotient.mk (Ideal.span (Set.range G)) (jacobianDet G)))
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext h

end SystemEtale

end Etale

/-! ### The idempotent lemma -/

/-- Let `E` be étale over a normal domain `A` and `φ : E → F` a ring hom to a field, injective on `A`. If `φ z = 0`, then there is an idempotent `ε` with `φ ε = 0` and `z ^ n (1 - ε) = 0`. -/
theorem exists_isIdempotentElem_of_etale {A E F : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing E] [Algebra A E] [Algebra.Etale A E] [Field F]
    (φ : E →+* F) (hφ : Function.Injective (φ.comp (algebraMap A E))) {z : E} (hz : φ z = 0) :
    ∃ (ε : E) (n : ℕ), IsIdempotentElem ε ∧ φ ε = 0 ∧ z ^ n * (1 - ε) = 0 := by
  let K := FractionRing A
  -- `K ⊗ E` is étale over the field `K`, so finite and Artinian.
  have : Module.Finite K (K ⊗[A] E) := Algebra.FormallyUnramified.finite_of_free K _
  have : IsArtinianRing (K ⊗[A] E) := .of_finite K _
  let c := Algebra.TensorProduct.comm A K E
  let j : E →ₐ[A] E ⊗[A] K := Algebra.TensorProduct.includeLeft
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeLeft_injective (S := A) (IsFractionRing.injective A K)
  -- Fitting: `w ^ (n + 1) y = w ^ n` for `w = j z`.
  obtain ⟨n, y, hy⟩ : ∃ (n : ℕ) (y : E ⊗[A] K), j z ^ (n + 1) * y = j z ^ n := by
    obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd (c.symm (j z)) (1 : K ⊗[A] E)
    refine ⟨n, c y, ?_⟩
    simpa only [smul_eq_mul, map_mul, map_pow, AlgEquiv.apply_symm_apply, map_one, mul_one]
      using congrArg c hy
  have hpow : ∀ k : ℕ, j z ^ (n + 1) * (j z * y) ^ k = j z ^ (n + 1) := by
    intro k
    induction k with
    | zero => rw [pow_zero, mul_one]
    | succ k ih =>
      calc j z ^ (n + 1) * (j z * y) ^ (k + 1)
          = (j z ^ (n + 1) * y) * j z * (j z * y) ^ k := by ring
        _ = j z ^ (n + 1) * (j z * y) ^ k := by rw [hy]; ring
        _ = j z ^ (n + 1) := ih
  set e := (j z * y) ^ (n + 1) with he
  have hee : e * e = e := by
    calc e * e = y ^ (n + 1) * (j z ^ (n + 1) * e) := by rw [he]; ring
      _ = e := by rw [he, hpow]; ring
  -- `e` is integral over `E`, so it comes from `E`, since `A` is normal.
  have hint : IsIntegral E e :=
    ⟨Polynomial.X ^ 2 - Polynomial.X, by monicity!, by simp [sq, hee]⟩
  obtain ⟨ε, hε⟩ : ∃ ε, j ε = e := by
    obtain ⟨x, hx⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
      (R := A) (S := E) (B := K)).2 ⟨e, hint⟩
    have hx' : Algebra.TensorProduct.map (AlgHom.id E E) (integralClosure A K).val x = e :=
      congrArg Subtype.val hx
    rw [← hx']
    clear hx hx'
    induction x with
    | add x x' hx hx' =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hx'
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | tmul x b =>
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (K := K) b.2
      refine ⟨a • x, ?_⟩
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.coe_val, ← ha,
        Algebra.algebraMap_eq_smul_one a, ← TensorProduct.smul_tmul]
      rfl
  refine ⟨ε, n + 1, hj (by rw [map_mul, hε, hee]), ?_, hj ?_⟩
  · -- The map `E ⊗ K → F` from `φ` and the field map `K → F` kills `e`.
    let : Algebra A F := (φ.comp (algebraMap A E)).toAlgebra
    let φ' : E →ₐ[A] F := { φ with commutes' := fun _ => rfl }
    let l : K →ₐ[A] F := IsFractionRing.liftAlgHom (g := Algebra.ofId A F) hφ
    let Φ := Algebra.TensorProduct.productMap φ' l
    have hΦ : ∀ x, Φ (j x) = φ x := fun x => by
      show Φ (x ⊗ₜ 1) = _
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
      rfl
    rw [← hΦ, hε, he, map_pow, map_mul, hΦ, hz, zero_mul, zero_pow (Nat.succ_ne_zero n)]
  · rw [map_mul, map_sub, hε, he, map_pow, map_one, map_zero, mul_sub, hpow, mul_one, sub_self]

/-! ### Admissible points and Hensel systems -/

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

/-- The open unit ball of `𝒪 = {|x| ≤ 1}`, as an ideal of `𝒪`. -/
noncomputable def openUnitBall : Ideal (absVal (κ := κ)).integer where
  carrier := {x | absVal (x : Ω) < 1}
  add_mem' {a b} (ha : absVal (a : Ω) < 1) (hb : absVal (b : Ω) < 1) := by
    show absVal ((a : Ω) + (b : Ω)) < 1
    exact (Valuation.map_add _ _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x (hx : absVal (x : Ω) < 1) := by
    show absVal ((c : Ω) * (x : Ω)) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le c.2).trans_lt hx

theorem mem_openUnitBall {x : (absVal (κ := κ)).integer} :
    x ∈ openUnitBall ↔ absVal (x : Ω) < 1 :=
  Iff.rfl

theorem one_notMem_openUnitBall : (1 : (absVal (κ := κ)).integer) ∉ openUnitBall := by
  simp [mem_openUnitBall]

/-- An element of `𝒪` whose residue is a unit is a unit. -/
theorem isUnit_of_isUnit_mk_openUnitBall {x : (absVal (κ := κ)).integer}
    (h : IsUnit (Ideal.Quotient.mk openUnitBall x)) : IsUnit x := by
  rw [(Valuation.integer.integers absVal).isUnit_iff_valuation_eq_one]
  refine le_antisymm x.2 (not_lt.1 fun hlt => one_notMem_openUnitBall (κ := κ) ?_)
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (show x ∈ openUnitBall from hlt), isUnit_zero_iff] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_one _).trans h.symm)

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- `π : A → Ω` is **admissible** for the ideal `I`: `|π a| ≤ 1` for all `a`, and `|π a| < 1` for `a ∈ I`. -/
def IsAdmissiblePoint (I : Ideal A) (π : A →+* Ω) : Prop :=
  (∀ a, absVal (π a) ≤ 1) ∧ ∀ a ∈ I, absVal (π a) < 1

variable (A I) in
/-- A **Hensel system** over `A` modulo `I`: a square system `G` in `m` variables with a root `y₀` modulo `I` at which the Jacobian determinant is a unit modulo `I`. -/
structure HenselSystem where
  /-- The number of variables and of equations. -/
  m : ℕ
  /-- The equations. -/
  G : Fin m → MvPolynomial (Fin m) A
  /-- The root modulo `I`. -/
  y₀ : Fin m → A
  /-- The equations vanish at `y₀` modulo `I`. -/
  hG : ∀ i, aeval y₀ (G i) ∈ I
  /-- The Jacobian determinant at `y₀` is a unit modulo `I`. -/
  hJ : ∃ w, aeval y₀ (jacobianDet G) * w - 1 ∈ I

namespace HenselSystem

variable (p : HenselSystem A I)

/-- `y` is a **solution** of the system over `π`: `G^π(y) = 0` and `|y - π y₀| < 1`. -/
def IsSolution (π : A →+* Ω) (y : Fin p.m → Ω) : Prop :=
  (∀ i, eval₂ π y (p.G i) = 0) ∧ ∀ i, absVal (y i - π (p.y₀ i)) < 1

/-- The reduction `ρ : (A[Y] / (G))_J → A / I` at the root `y₀` modulo `I`. -/
noncomputable def reduction : SystemEtale p.G →+* A ⧸ I :=
  SystemEtale.lift ((Ideal.Quotient.mk I).comp (aeval p.y₀).toRingHom)
    (fun i => Ideal.Quotient.eq_zero_iff_mem.2 (p.hG i))
    (by
      obtain ⟨w, hw⟩ := p.hJ
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I w) ?_
      rw [RingHom.comp_apply, ← map_mul, ← map_one (Ideal.Quotient.mk I)]
      exact Ideal.Quotient.eq.2 hw)

theorem reduction_ofPoly (q : MvPolynomial (Fin p.m) A) :
    p.reduction (SystemEtale.ofPoly p.G q) = Ideal.Quotient.mk I (aeval p.y₀ q) :=
  SystemEtale.lift_ofPoly _ _ _ q

/-- A solution over an admissible point gives a ring hom `χ` from the étale algebra into `𝒪`, which is the residue of `π` after the reduction `ρ` modulo the open unit ball. -/
theorem exists_ringHom_of_isSolution {π : A →+* Ω} (hπ : IsAdmissiblePoint I π) {y : Fin p.m → Ω}
    (hy : p.IsSolution π y) :
    ∃ (χ : SystemEtale p.G →+* (absVal (κ := κ)).integer)
      (πb : A ⧸ I →+* (absVal (κ := κ)).integer ⧸ openUnitBall),
      (∀ a, (χ (algebraMap A (SystemEtale p.G) a) : Ω) = π a) ∧
      (∀ q, (χ (SystemEtale.ofPoly p.G q) : Ω) = eval₂ π y q) ∧
      ∀ x, Ideal.Quotient.mk openUnitBall (χ x) = πb (p.reduction x) := by
  let πO : A →+* (absVal (κ := κ)).integer := π.codRestrict _ fun a => hπ.1 a
  have hyO : ∀ i, absVal (y i) ≤ 1 := fun i => by
    have h := Valuation.map_add absVal (y i - π (p.y₀ i)) (π (p.y₀ i))
    rw [sub_add_cancel] at h
    exact h.trans (max_le (hy.2 i).le (hπ.1 _))
  let yO : Fin p.m → (absVal (κ := κ)).integer := fun i => ⟨y i, hyO i⟩
  let φ : MvPolynomial (Fin p.m) A →+* (absVal (κ := κ)).integer := eval₂Hom πO yO
  have hφ : ∀ q, (φ q : Ω) = eval₂ π y q := fun q =>
    eval₂_comp_left (absVal (κ := κ)).integer.subtype πO yO q
  let πb : A ⧸ I →+* (absVal (κ := κ)).integer ⧸ openUnitBall :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk _).comp πO)
      fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (mem_openUnitBall.2 (hπ.2 a ha))
  have hres : ∀ q, Ideal.Quotient.mk openUnitBall (φ q) =
      πb (Ideal.Quotient.mk I (aeval p.y₀ q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [φ, πb]
    | add q q' hq hq' => simp only [map_add, hq, hq']
    | mul_X q i hq =>
      simp only [map_mul, hq, aeval_X]
      congr 1
      simp only [φ, eval₂Hom_X', πb, Ideal.Quotient.lift_mk, RingHom.comp_apply]
      exact Ideal.Quotient.eq.2 (mem_openUnitBall.2 (hy.2 i))
  have h0 : ∀ i, φ (p.G i) = 0 := fun i => Subtype.ext (by rw [hφ, hy.1 i]; rfl)
  have hu : IsUnit (φ (jacobianDet p.G)) := by
    refine isUnit_of_isUnit_mk_openUnitBall ?_
    rw [hres]
    obtain ⟨w, hw⟩ := p.hJ
    refine (IsUnit.of_mul_eq_one (Ideal.Quotient.mk I w) ?_).map πb
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq.2 hw
  refine ⟨SystemEtale.lift φ h0 hu, πb, fun a => ?_, fun q => ?_, fun x => ?_⟩
  · rw [← (SystemEtale.ofPoly p.G).commutes, SystemEtale.lift_ofPoly, hφ, algebraMap_eq,
      eval₂_C]
  · rw [SystemEtale.lift_ofPoly, hφ]
  · refine DFunLike.congr_fun (SystemEtale.ringHom_ext
      (χ := (Ideal.Quotient.mk openUnitBall).comp (SystemEtale.lift φ h0 hu))
      (χ' := πb.comp p.reduction) fun q => ?_) x
    rw [RingHom.comp_apply, RingHom.comp_apply, SystemEtale.lift_ofPoly, hres, reduction_ofPoly]

/-- **The identity principle.** Over a normal domain `A` and a prime `I`, if a polynomial `q` vanishes at a solution over one injective admissible point `π₀`, then it vanishes at every solution over every admissible point `π`. -/
theorem eval₂_eq_zero [IsDomain A] [IsIntegrallyClosed A] [hI : I.IsPrime]
    {π₀ π : A →+* Ω} (h₀ : IsAdmissiblePoint I π₀) (hinj : Function.Injective π₀)
    (h : IsAdmissiblePoint I π) {y₀' y : Fin p.m → Ω} (hy₀ : p.IsSolution π₀ y₀')
    (hy : p.IsSolution π y) {q : MvPolynomial (Fin p.m) A} (hq : eval₂ π₀ y₀' q = 0) :
    eval₂ π y q = 0 := by
  obtain ⟨χ₀, πb₀, a1, a2, a3⟩ := p.exists_ringHom_of_isSolution h₀ hy₀
  obtain ⟨χ, πb, -, b2, b3⟩ := p.exists_ringHom_of_isSolution h hy
  have hinj' : Function.Injective
      (((absVal (κ := κ)).integer.subtype.comp χ₀).comp (algebraMap A (SystemEtale p.G))) := by
    have : ⇑(((absVal (κ := κ)).integer.subtype.comp χ₀).comp
        (algebraMap A (SystemEtale p.G))) = π₀ := funext a1
    rw [this]
    exact hinj
  obtain ⟨ε, n, hε, e0, ez⟩ := exists_isIdempotentElem_of_etale
    ((absVal (κ := κ)).integer.subtype.comp χ₀) hinj' (z := SystemEtale.ofPoly p.G q)
    ((a2 q).trans hq)
  have e0' : χ₀ ε = 0 := Subtype.ext e0
  have hρ : p.reduction ε = 0 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (hε.map p.reduction) with h1 | h1
    · exact h1
    · have h3 := a3 ε
      rw [e0', h1, map_one, map_zero] at h3
      exact absurd (Ideal.Quotient.eq_zero_iff_mem.1 ((map_one _).trans h3.symm))
        one_notMem_openUnitBall
  have hχ : χ ε = 0 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (hε.map χ) with h1 | h1
    · exact h1
    · have h3 := b3 ε
      rw [h1, hρ, map_zero] at h3
      exact absurd (Ideal.Quotient.eq_zero_iff_mem.1 h3) one_notMem_openUnitBall
  have hz := congrArg χ ez
  rw [map_mul, map_sub, hχ, map_one, sub_zero, mul_one, map_pow, map_zero] at hz
  rw [← b2, eq_zero_of_pow_eq_zero hz]
  rfl

end HenselSystem

end Singularity.Charts
