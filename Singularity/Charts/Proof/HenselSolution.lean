/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselSystemValues
import Singularity.Charts.Proof.Presentable

/-!
# Solutions of Hensel systems over every admissible point

Let `p` be a Hensel system over `A` modulo `I`: a square system `G` in `m` variables with a root
`y₀` modulo `I` at which the Jacobian determinant is a unit modulo `I`. This file shows that over
every admissible point `π : A → Ω` the system has exactly one solution, that is, exactly one `y`
with `G^π(y) = 0` and `|y - π y₀| < 1`.

This is item U1 of block B2 (the layer of Henselian functions) on route R1 for Statement C (issue
#1435). Until now, solutions were only known for one new variable at a time
(`Charts.HenselSystem.exists_isSolution_extend_one`), and `Charts.PresentedSystem` takes their
existence as a field.

## Main results

* `Charts.isMaximal_openUnitBall`, `Charts.isUnit_of_notMem_openUnitBall`: the open unit ball is
  the maximal ideal of `𝒪`, and the elements of `𝒪` outside it are units.
* `Charts.HenselSystem.exists_isSolution`: a Hensel system has a solution over every admissible
  point.
* `Charts.HenselSystem.IsSolution.unique`: two solutions over the same admissible point are equal.
* `Charts.HenselSystem.existsUnique_isSolution`: both together.
* `Charts.PresentedSystem.exists_isSolution`, `Charts.PresentedSystem.ofHenselSystem`: the field
  `solvable` of a presented system follows from its Hensel system, so every Hensel system over
  `B ≤ 𝒪` modulo the ball ideal is presented.

## The proofs

Existence. Let `E = (A[Y] / (G))_J` be the étale algebra of the system. The residue of `π` after the
reduction `E → A / I` at `y₀` is a ring hom `ψ : E → 𝒪 / 𝔪` to the residue field, so its kernel `Q`
is prime. Since `E` is étale over `A` at `Q`, some `f ∉ Q` makes `E_f` standard étale:
`E_f ≅ A[X]_g / (P)` with `P` monic and `P'` invertible. The hom `ψ` extends to `E_f` because
`ψ(f) ≠ 0`, and the image `x̄` of `X` is a simple root of `P^π` modulo `𝔪` with `g^π(x̄) ≠ 0`. The
lemma of Hensel in `Ω` (`Charts.exists_root_of_absVal_lt`) lifts `x̄` to a root `θ ∈ 𝒪`. Then
`g^π(θ)` is a unit of `𝒪`, so `X ↦ θ` defines `χ : E_f → 𝒪` over `A`. Its residue agrees with `ψ`
at `X`, so everywhere. The point `y_i = χ(Y_i)` kills `G` because `E` does, and `y_i ≡ π(y₀ i)`
modulo `𝔪` because the residue of `χ` is `ψ`.

Uniqueness. For two solutions `y, y'` in the closed unit polydisc, first order divided differences
over `𝒪` give `0 = G(y') - G(y) = H (y' - y)` with `H ≡ (∂_j G_i)(y)` modulo the ideal of the
differences `y'_k - y_k`, which lies in `𝔪`. So `det H` has the residue of `J(y)`, which is the
residue of `π(J(y₀))`, a unit. Hence `det H` is a unit of `𝒪`, and the adjugate gives `y' = y`.

## The choices

* The target is `𝒪` throughout, so the extension of `χ` needs no bound on its values.
* Uniqueness uses no completeness and no Newton iteration: one divided difference suffices,
  because the Jacobian is a unit modulo `𝔪`.
* `PresentedSystem` is left unchanged. Its field `solvable` stays, and
  `PresentedSystem.exists_isSolution` shows that it is redundant.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open MvPolynomial NNReal

namespace Singularity.Charts

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

local notation "𝒪" => Valuation.integer (absVal (κ := κ))

/-! ### The residue field of `𝒪` -/

/-- An element of `𝒪` outside the open unit ball is a unit. -/
theorem isUnit_of_notMem_openUnitBall {x : 𝒪} (hx : x ∉ openUnitBall) : IsUnit x := by
  rw [(Valuation.integer.integers absVal).isUnit_iff_valuation_eq_one]
  exact le_antisymm x.2 (not_lt.1 fun hlt => hx hlt)

/-- A unit of `𝒪` has absolute value `1`. -/
theorem absVal_eq_one_of_isUnit {x : 𝒪} (hx : IsUnit x) : absVal (x : Ω) = 1 :=
  (Valuation.integer.integers absVal).isUnit_iff_valuation_eq_one.1 hx

/-- The open unit ball is the maximal ideal of `𝒪`. -/
theorem isMaximal_openUnitBall : (openUnitBall (κ := κ)).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨one_notMem_openUnitBall, fun J x _ hx hxJ => ?_⟩
  exact (Ideal.eq_top_iff_one J).1 (Ideal.eq_top_of_isUnit_mem J hxJ
    (isUnit_of_notMem_openUnitBall hx))

/-- A nonzero residue is a unit. -/
theorem isUnit_of_ne_zero_residue {z : 𝒪 ⧸ (openUnitBall (κ := κ))} (hz : z ≠ 0) : IsUnit z := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (isUnit_of_notMem_openUnitBall fun h => hz (Ideal.Quotient.eq_zero_iff_mem.2 h)).map _

/-! ### Existence and uniqueness -/

namespace HenselSystem

variable {A : Type u} [CommRing A] {I : Ideal A} (p : HenselSystem A I)

/-- **Existence of solutions.** A Hensel system has a solution over every admissible point. -/
theorem exists_isSolution {π : A →+* Ω} (hπ : IsAdmissiblePoint I π) :
    ∃ y : Fin p.m → Ω, p.IsSolution π y := by
  classical
  have : (openUnitBall (κ := κ)).IsMaximal := isMaximal_openUnitBall
  let πO : A →+* 𝒪 := π.codRestrict _ fun a => hπ.1 a
  let : Algebra A 𝒪 := πO.toAlgebra
  let mkO : 𝒪 →+* 𝒪 ⧸ (openUnitBall (κ := κ)) := Ideal.Quotient.mk _
  -- The residue of `π` after the reduction at `y₀`.
  let πb : A ⧸ I →+* 𝒪 ⧸ (openUnitBall (κ := κ)) :=
    Ideal.Quotient.lift I (mkO.comp πO)
      fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (mem_openUnitBall.2 (hπ.2 a ha))
  let ψ : SystemEtale p.G →+* 𝒪 ⧸ (openUnitBall (κ := κ)) := πb.comp p.reduction
  have hred : ∀ a, p.reduction (algebraMap A (SystemEtale p.G) a) = Ideal.Quotient.mk I a := by
    intro a
    rw [← (SystemEtale.ofPoly p.G).commutes, reduction_ofPoly, MvPolynomial.algebraMap_eq,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  have hψA : ∀ a, ψ (algebraMap A (SystemEtale p.G) a) =
      algebraMap A (𝒪 ⧸ (openUnitBall (κ := κ))) a := by
    intro a
    simp only [ψ, RingHom.comp_apply, hred, πb, Ideal.Quotient.lift_mk]
    rfl
  let ψA : SystemEtale p.G →ₐ[A] 𝒪 ⧸ (openUnitBall (κ := κ)) := { ψ with commutes' := hψA }
  -- A standard étale neighbourhood of the residue point.
  let Q := RingHom.ker ψ
  have : Q.IsPrime := RingHom.ker_isPrime ψ
  have : Algebra.IsEtaleAt A Q :=
    inferInstanceAs (Algebra.FormallyEtale A (Localization.AtPrime Q))
  obtain ⟨f, hfQ, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) Q
  have hfu : IsUnit (ψ f) := isUnit_of_ne_zero_residue fun h => hfQ (RingHom.mem_ker.2 h)
  let Ef := Localization.Away f
  let ψf : Ef →+* 𝒪 ⧸ (openUnitBall (κ := κ)) := IsLocalization.Away.lift f hfu
  have hψf : ∀ e, ψf (algebraMap (SystemEtale p.G) Ef e) = ψ e :=
    fun e => IsLocalization.Away.lift_eq f hfu e
  let ψfA : Ef →ₐ[A] 𝒪 ⧸ (openUnitBall (κ := κ)) :=
    { ψf with
      commutes' := fun a => by
        show ψf (algebraMap A Ef a) = _
        rw [IsScalarTower.algebraMap_apply A (SystemEtale p.G) Ef, hψf]
        exact ψA.commutes a }
  let Pr := hst.nonempty_standardEtalePresentation.some
  have hxb : Pr.P.HasMap (ψfA Pr.x) := Pr.hasMap.map ψfA
  -- Values of polynomials over `A` in `𝒪` and their residues.
  have hres : ∀ (q : Polynomial A) (b : 𝒪),
      mkO (Polynomial.aeval b q) = Polynomial.aeval (mkO b) q := by
    intro q b
    have h := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ A (openUnitBall (κ := κ))) b q
    rw [Ideal.Quotient.mkₐ_eq_mk] at h
    exact h.symm
  have hae : ∀ (q : Polynomial A) (b : 𝒪), Polynomial.aeval b q = (q.map πO).eval b := by
    intro q b
    rw [Polynomial.aeval_def, Polynomial.eval_map]
    rfl
  -- Lift the residue of `X` to a root `θ ∈ 𝒪`.
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ψfA Pr.x)
  have h1 : absVal (((Pr.f.map πO).eval a : 𝒪) : Ω) < 1 := by
    rw [← hae]
    refine mem_openUnitBall.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    change mkO _ = 0
    rw [hres, show mkO a = ψfA Pr.x from ha]
    exact hxb.1
  have h2 : absVal (((Pr.f.map πO).derivative.eval a : 𝒪) : Ω) = 1 := by
    rw [Polynomial.derivative_map, ← hae]
    refine absVal_eq_one_of_isUnit (isUnit_of_isUnit_mk_openUnitBall ?_)
    change IsUnit (mkO _)
    rw [hres, show mkO a = ψfA Pr.x from ha]
    exact hxb.isUnit_derivative_f
  obtain ⟨θ, hθ0, hθa⟩ := exists_root_of_absVal_lt (Pr.f.map πO) a h1 h2
  have hθres : mkO θ = ψfA Pr.x := by
    rw [← ha]
    refine Ideal.Quotient.eq.2 (mem_openUnitBall.2 ?_)
    exact hθa.trans_lt h1
  have hθ : Pr.P.HasMap θ := by
    refine ⟨by rw [hae]; exact hθ0, isUnit_of_isUnit_mk_openUnitBall ?_⟩
    change IsUnit (mkO _)
    rw [hres, hθres]
    exact hxb.2
  -- The hom `χ : E_f → 𝒪` with `X ↦ θ`, and its residue.
  let χf : Ef →ₐ[A] 𝒪 := (Pr.P.lift θ hθ).comp Pr.equivRing.toAlgHom
  have hχfx : χf Pr.x = θ := by
    simp only [χf, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, StandardEtalePresentation.equivRing_x,
      StandardEtalePair.lift_X]
  have hχres : (Ideal.Quotient.mkₐ A (openUnitBall (κ := κ))).comp χf = ψfA :=
    Pr.hom_ext (by rw [AlgHom.comp_apply, hχfx, Ideal.Quotient.mkₐ_eq_mk]; exact hθres)
  let χ : SystemEtale p.G →+* 𝒪 := χf.toRingHom.comp (algebraMap (SystemEtale p.G) Ef)
  have hχA : ∀ a, χ (algebraMap A (SystemEtale p.G) a) = πO a := by
    intro a
    show χf (algebraMap (SystemEtale p.G) Ef (algebraMap A (SystemEtale p.G) a)) = _
    rw [← IsScalarTower.algebraMap_apply, χf.commutes]
    rfl
  have hχψ : ∀ e, mkO (χ e) = ψ e := by
    intro e
    have h := DFunLike.congr_fun hχres (algebraMap (SystemEtale p.G) Ef e)
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
    exact h.trans (hψf e)
  -- The solution.
  let yO : Fin p.m → 𝒪 := fun i => χ (SystemEtale.ofPoly p.G (X i))
  have hχq : ∀ q, χ (SystemEtale.ofPoly p.G q) = eval₂ πO yO q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, hχA, MvPolynomial.algebraMap_eq,
        eval₂_C]
    | add q q' hq hq' => rw [map_add, map_add, hq, hq', eval₂_add]
    | mul_X q i hq => rw [map_mul, map_mul, hq, eval₂_mul, eval₂_X]
  have hcoe : ∀ q, ((eval₂ πO yO q : 𝒪) : Ω) = eval₂ π (fun i => (yO i : Ω)) q := fun q =>
    eval₂_comp_left (absVal (κ := κ)).integer.subtype πO yO q
  refine ⟨fun i => (yO i : Ω), fun i => ?_, fun i => ?_⟩
  · have h0 : SystemEtale.ofPoly p.G (p.G i) = 0 := by
      rw [SystemEtale.ofPoly_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self i)),
        map_zero]
    rw [← hcoe, ← hχq, h0, map_zero]
    rfl
  · have h := hχψ (SystemEtale.ofPoly p.G (X i))
    have h' : ψ (SystemEtale.ofPoly p.G (X i)) = mkO (πO (p.y₀ i)) := by
      simp only [ψ, RingHom.comp_apply, reduction_ofPoly, aeval_X, πb, Ideal.Quotient.lift_mk]
    rw [h'] at h
    exact mem_openUnitBall.1 (Ideal.Quotient.eq.1 h)

/-- **Uniqueness of solutions.** Two solutions of a Hensel system over the same admissible point are
equal. -/
theorem IsSolution.unique {p : HenselSystem A I} {π : A →+* Ω} (hπ : IsAdmissiblePoint I π)
    {y y' : Fin p.m → Ω} (hy : p.IsSolution π y) (hy' : p.IsSolution π y') : y = y' := by
  classical
  let πO : A →+* 𝒪 := π.codRestrict _ fun a => hπ.1 a
  have hle : ∀ {z : Fin p.m → Ω}, p.IsSolution π z → ∀ i, absVal (z i) ≤ 1 := by
    intro z hz i
    have h := Valuation.map_add absVal (z i - π (p.y₀ i)) (π (p.y₀ i))
    rw [sub_add_cancel] at h
    exact h.trans (max_le (hz.2 i).le (hπ.1 _))
  let yO : Fin p.m → 𝒪 := fun i => ⟨y i, hle hy i⟩
  let yO' : Fin p.m → 𝒪 := fun i => ⟨y' i, hle hy' i⟩
  have hcoe : ∀ (z : Fin p.m → 𝒪) q,
      ((eval₂ πO z q : 𝒪) : Ω) = eval₂ π (fun i => (z i : Ω)) q := fun z q =>
    eval₂_comp_left (absVal (κ := κ)).integer.subtype πO z q
  have hG : ∀ i, eval₂ πO yO (p.G i) = 0 := fun i => Subtype.ext ((hcoe yO _).trans (hy.1 i))
  have hG' : ∀ i, eval₂ πO yO' (p.G i) = 0 := fun i => Subtype.ext ((hcoe yO' _).trans (hy'.1 i))
  -- Divided differences.
  choose h hh1 hh2 using fun i => exists_eval₂_sub_eval₂_eq_sum πO yO' yO (p.G i)
  let H : Matrix (Fin p.m) (Fin p.m) 𝒪 := Matrix.of h
  let d : Fin p.m → 𝒪 := fun j => yO' j - yO j
  have hHd : H.mulVec d = 0 := by
    funext i
    show ∑ j, h i j * (yO' j - yO j) = 0
    rw [← hh1 i, hG, hG', sub_self]
  -- The differences lie in the open unit ball.
  have hdm : Ideal.span (Set.range d) ≤ openUnitBall := by
    refine Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)
    show absVal (y' j - y j) < 1
    rw [show y' j - y j = (y' j - π (p.y₀ j)) - (y j - π (p.y₀ j)) by ring]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt (hy'.2 j) (hy.2 j))
  -- The residue of `det H` is the residue of `J(y)`, which is a unit.
  let Jy : Matrix (Fin p.m) (Fin p.m) 𝒪 := Matrix.of fun i j => eval₂ πO yO (pderiv j (p.G i))
  have hJy : Jy.det = eval₂ πO yO (jacobianDet p.G) := by
    rw [jacobianDet, ← coe_eval₂Hom, RingHom.map_det]
    rfl
  have hmap : (Ideal.Quotient.mk openUnitBall).mapMatrix H =
      (Ideal.Quotient.mk openUnitBall).mapMatrix Jy := by
    ext i j
    exact Ideal.Quotient.eq.2 (hdm (hh2 i j))
  have hdet : Ideal.Quotient.mk openUnitBall H.det = Ideal.Quotient.mk openUnitBall Jy.det := by
    rw [RingHom.map_det, RingHom.map_det, hmap]
  have hJu : IsUnit (Ideal.Quotient.mk openUnitBall Jy.det) := by
    obtain ⟨χ, πb, -, b2, b3⟩ := p.exists_ringHom_of_isSolution hπ hy
    have hχ : χ (SystemEtale.ofPoly p.G (jacobianDet p.G)) = Jy.det := by
      rw [hJy]
      exact Subtype.ext ((b2 _).trans (hcoe yO _).symm)
    rw [← hχ, b3, reduction_ofPoly]
    obtain ⟨w, hw⟩ := p.hJ
    refine (IsUnit.of_mul_eq_one (Ideal.Quotient.mk I w) ?_).map πb
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq.2 hw
  have hHu : IsUnit H.det := isUnit_of_isUnit_mk_openUnitBall (by rw [hdet]; exact hJu)
  -- The adjugate gives `d = 0`.
  have hd0 : H.det • d = 0 := by
    have h := congrArg H.adjugate.mulVec hHd
    rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
  funext j
  have hj : H.det * d j = 0 := congrFun hd0 j
  rw [hHu.mul_right_eq_zero, sub_eq_zero] at hj
  exact (congrArg Subtype.val hj).symm

/-- **Unique solutions.** A Hensel system has exactly one solution over each admissible point. -/
theorem existsUnique_isSolution {π : A →+* Ω} (hπ : IsAdmissiblePoint I π) :
    ∃! y : Fin p.m → Ω, p.IsSolution π y := by
  obtain ⟨y, hy⟩ := p.exists_isSolution hπ
  exact ⟨y, hy, fun y' hy' => (IsSolution.unique hπ hy hy').symm⟩

end HenselSystem

/-! ### Presented systems -/

section Presented

variable {B : Subring (HahnSeries ℝ κ)} {hB : B ≤ Valuation.integer (absVal (κ := κ))}

/-- The field `solvable` of a presented system follows from its Hensel system. -/
theorem PresentedSystem.exists_isSolution (S : PresentedSystem hB) (π : B →+* Ω)
    (hπ : IsLocalContraction π) : ∃ y, S.sys.IsSolution π y :=
  S.sys.exists_isSolution (isAdmissiblePoint_ballIdeal_iff.2 hπ)

variable (hB) in
/-- Every Hensel system over `B ≤ 𝒪` modulo the ball ideal is presented, with its solution over the
inclusion. -/
noncomputable def PresentedSystem.ofHenselSystem (p : HenselSystem B (ballIdeal hB)) :
    PresentedSystem hB where
  sys := p
  Y := (p.exists_isSolution (isAdmissiblePoint_subtype hB)).choose
  hY := (p.exists_isSolution (isAdmissiblePoint_subtype hB)).choose_spec
  solvable _ hπ := p.exists_isSolution (isAdmissiblePoint_ballIdeal_iff.2 hπ)

@[simp]
theorem PresentedSystem.ofHenselSystem_sys (p : HenselSystem B (ballIdeal hB)) :
    (PresentedSystem.ofHenselSystem hB p).sys = p :=
  rfl

end Presented

end Singularity.Charts
