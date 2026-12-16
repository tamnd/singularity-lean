/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Lipschitz.Action
import Singularity.Charts.Letter.Lipschitz.Symbol
import Singularity.Charts.Proof.HenselFunFinite

/-!
# Composition of Henselian point actions

Let `ℓA`, `ℓB` be Henselian point actions with `eA`, `eB` parameters, and `σA : Fin eA → Fin e`,
`σB : Fin eB → Fin e`. Acting by `ℓA` on `s ∘ σA` and then by `ℓB` on `s ∘ σB` is again a Henselian
point action, as soon as `ℓA` keeps the leading terms.

The values of the moved point are Henselian but are not a ring map at every admissible point, so
the Hensel system of the factor of `ℓB` is lifted to a free ring on symbols (`Letter.symbolLift`,
from `Singularity.Charts.Letter.Lipschitz.Symbol`), solved there, and matched with the true
solution at real points.

## Main results

* `Letter.PreservesSameGraded.exists_isHenselFun_act`: the values of an action that keeps the
  leading terms are Henselian functions of the evaluation point.
* `Letter.PreservesSameGraded.exists_isHenselFun_comp`: Henselian functions of the moved
  evaluation point are Henselian functions of the original one.
* `Letter.HenselianPointAction.comp`, `Letter.HenselianPointAction.comp_act`: the composite action.

This is item B3.5 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-- **The values of an action are Henselian.** If `ℓ` keeps the leading terms, each value
`(ℓ.act P s) c` on the closed unit ball is a Henselian function of the evaluation point with
residue `C c`. -/
theorem PreservesSameGraded.exists_isHenselFun_act {e : ℕ} {ℓ : HenselianPointAction K e}
    (hℓ : PreservesSameGraded ℓ) (c : unitBall K) :
    ∃ h : (MvPolynomial (Fin e) (unitBall K) →+* Ω) → Ω,
      HenselFun.IsHenselFun (HenselFun.ballCIdeal (unitBall K) e) h (C c) ∧
      ∀ (P : K →ₐ[k] Ω) (s : Fin e → Ω), IsPt P → (∀ i, absVal (s i) ≤ 1) →
        ℓ.act P s c = h (HenselFun.evalPt ((P : K →+* Ω).comp (unitBall K).subtype) s) := by
  by_cases hc : (c : K) = 0
  · obtain rfl : c = 0 := Subtype.ext hc
    exact ⟨fun π => π (C 0), HenselFun.isHenselFun_apply _, fun P s _ _ => by simp⟩
  obtain ⟨u, -, g, hg, hact⟩ := ℓ.hens c hc
  have hP0 : IsPt K.val := fun _ => rfl
  have h0 : ∀ i, absVal ((0 : Fin e → Ω) i) ≤ 1 := fun _ => by simp
  set π₀ := HenselFun.evalPt (((K.val : K →ₐ[k] Ω) : K →+* Ω).comp (unitBall K).subtype) 0
  have h1 := hℓ K.val 0 hP0 h0 c hc
  change absVal (ℓ.act K.val 0 (c : K) - ((c : K) : Ω)) < absVal ((c : K) : Ω) at h1
  rw [hact _ _ hP0 h0] at h1
  change absVal (((c : K) : Ω) * g π₀ - ((c : K) : Ω)) < absVal ((c : K) : Ω) at h1
  rw [← mul_sub_one, map_mul] at h1
  have h2 := (hg.absVal_sub_lt_and_le_one (isAdmissiblePoint_evalPt_of_isPt hP0 h0)).1
  rw [HenselFun.evalPt_apply, eval₂_C] at h2
  change absVal (g π₀ - ((u : K) : Ω)) < 1 at h2
  have hcpos : 0 < absVal ((c : K) : Ω) := (absVal (κ := κ)).pos_iff.2 (by simpa using hc)
  have hu : absVal (((u : K) : Ω) - 1) < 1 := by
    rw [← sub_sub_sub_cancel_left (1 : Ω) ((u : K) : Ω) (g π₀)]
    exact Valuation.map_sub_lt _ ((mul_lt_iff_lt_one_right hcpos).1 h1) h2
  have hmem : C c * C u - C c ∈ HenselFun.ballCIdeal (unitBall K) e := by
    rw [← C_mul, ← map_sub, ← mul_sub_one]
    refine HenselFun.C_mem_ballCIdeal ?_
    push_cast
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' c.2) hu
  refine ⟨fun π => π (C c) * g π, ((HenselFun.isHenselFun_apply (C c)).mul hg).of_sub_mem hmem,
    fun P s hP hs => ?_⟩
  rw [hact P s hP hs]
  show _ = HenselFun.evalPt _ s (C c) * _
  rw [HenselFun.evalPt_apply, eval₂_C]
  rfl

/-- The residue ring of the closed ball polynomials in `e` variables. It is a `def` with one ring
structure, so that elaboration does not unfold the quotient. -/
private def BallQ (K : IntermediateField k Ω) (e : ℕ) :=
  MvPolynomial (Fin e) (unitBall K) ⧸ HenselFun.ballCIdeal (unitBall K) e

private noncomputable instance (e : ℕ) : CommRing (BallQ K e) :=
  inferInstanceAs (CommRing (_ ⧸ HenselFun.ballCIdeal (unitBall K) e))

/-- The residue map onto `BallQ K e`. -/
private noncomputable def ballMk (K : IntermediateField k Ω) (e : ℕ) :
    MvPolynomial (Fin e) (unitBall K) →+* BallQ K e :=
  Ideal.Quotient.mk (HenselFun.ballCIdeal (unitBall K) e)

private theorem ballMk_eq_zero_iff {e : ℕ} {a : MvPolynomial (Fin e) (unitBall K)} :
    ballMk K e a = 0 ↔ a ∈ HenselFun.ballCIdeal (unitBall K) e :=
  Ideal.Quotient.eq_zero_iff_mem

private theorem ballMk_rename_eq {eB e : ℕ} (σB : Fin eB → Fin e)
    {a b : MvPolynomial (Fin eB) (unitBall K)} (h : a - b ∈ HenselFun.ballCIdeal (unitBall K) eB) :
    ballMk K e (rename σB a) = ballMk K e (rename σB b) :=
  (Ideal.Quotient.eq (I := HenselFun.ballCIdeal (unitBall K) e)).2
    (by rw [← map_sub]; exact rename_mem_ballCIdeal σB h)

/-- The values of the moved point as Henselian functions of the original evaluation point: a ring
map `T π` on the symbols that lifts the residues modulo the ball ideal and, at real points, sends
symbol lifts to their values at the moved point. -/
private theorem PreservesSameGraded.exists_isHenselFun_symbol {eA eB e : ℕ}
    {ℓA : HenselianPointAction K eA} (hA : PreservesSameGraded ℓA) (σA : Fin eA → Fin e)
    (σB : Fin eB → Fin e) (τ : MvPolynomial (unitBall K ⊕ Fin eB) ℤ →+* BallQ K e)
    (hτ : τ = eval₂Hom (Int.castRingHom _) fun l => ballMk K e (Sum.elim C (fun i => X (σB i)) l)) :
    ∃ T : (MvPolynomial (Fin e) (unitBall K) →+* Ω) → MvPolynomial (unitBall K ⊕ Fin eB) ℤ →+* Ω,
      (∀ b a, ballMk K e a = τ b →
        HenselFun.IsHenselFun (HenselFun.ballCIdeal (unitBall K) e) (fun π => T π b) a) ∧
      ∀ (P : K →ₐ[k] Ω) (s : Fin e → Ω), IsPt P → (∀ i, absVal (s i) ≤ 1) → ∀ q,
        T (HenselFun.evalPt ((P : K →+* Ω).comp (unitBall K).subtype) s) (symbolLift q) =
          HenselFun.evalPt (((ℓA.act P (s ∘ σA)) : K →+* Ω).comp (unitBall K).subtype)
            (s ∘ σB) q := by
  classical
  subst hτ
  set I := HenselFun.ballCIdeal (unitBall K) e
  choose h hh hact using fun c => hA.exists_isHenselFun_act c
  let y₀s : unitBall K ⊕ Fin eB → MvPolynomial (Fin e) (unitBall K) :=
    Sum.elim C fun i => X (σB i)
  let ys : (MvPolynomial (Fin e) (unitBall K) →+* Ω) → unitBall K ⊕ Fin eB → Ω := fun π =>
    Sum.elim (fun c => h c (π.comp (rename σA).toRingHom)) fun i => π (X (σB i))
  have hys : ∀ l, HenselFun.IsHenselFun I (fun π => ys π l) (y₀s l) := fun l => by
    rcases l with c | i
    · show HenselFun.IsHenselFun I (fun π => h c (π.comp (rename σA).toRingHom)) (C c)
      simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C] using
        (hh c).comp_ringHom (I := I) (rename σA).toRingHom fun _ hq => rename_mem_ballCIdeal σA hq
    · exact HenselFun.isHenselFun_apply _
  refine ⟨fun π => eval₂Hom (Int.castRingHom Ω) (ys π), fun b a ha => ?_, fun P s hP hs q => ?_⟩
  · refine (HenselFun.IsHenselFun.eval₂ (fun π => π) (Ideal.Quotient.mk I)
      (fun b a ha => (HenselFun.isHenselFun_apply b).of_sub_mem (Ideal.Quotient.eq.1 ha.symm))
      ys y₀s hys (map (Int.castRingHom _) b) a (by
        rw [eval₂_map, RingHom.ext_int ((Ideal.Quotient.mk I).comp (Int.castRingHom _))
          (Int.castRingHom _)]
        exact ha)).congr fun π _ => ?_
    show eval₂ (Int.castRingHom Ω) (ys π) b = eval₂ π (ys π) (map (Int.castRingHom _) b)
    rw [eval₂_map, RingHom.ext_int (π.comp (Int.castRingHom _)) (Int.castRingHom Ω)]
  · have hsA : ∀ i, absVal ((s ∘ σA) i) ≤ 1 := fun i => hs (σA i)
    set π := HenselFun.evalPt ((P : K →+* Ω).comp (unitBall K).subtype) s with hπdef
    exact eval₂_symbolLift (((ℓA.act P (s ∘ σA)) : K →+* Ω).comp (unitBall K).subtype) (s ∘ σB)
      (ys π) (fun c => show h c (π.comp (rename σA).toRingHom) = ℓA.act P (s ∘ σA) c by
        rw [hπdef, evalPt_comp_rename, hact c P (s ∘ σA) hP hsA])
      (fun i => by show π (X (σB i)) = s (σB i); simp [hπdef]) q

/-- The lifted system of a Hensel system `p`, at the renamed root and modulo the ideal of
`Fin e`: symbol lifts reduce to renamed residues, the lifted system reduces to the renamed
system of `p`, and its Jacobian determinant stays a unit. -/
private theorem exists_symbolSystem_isUnit {eB e : ℕ} (σB : Fin eB → Fin e)
    (p : HenselSystem (MvPolynomial (Fin eB) (unitBall K)) (HenselFun.ballCIdeal (unitBall K) eB))
    (τ : MvPolynomial (unitBall K ⊕ Fin eB) ℤ →+* BallQ K e)
    (hτ : τ = eval₂Hom (Int.castRingHom _) fun l => ballMk K e (Sum.elim C (fun i => X (σB i)) l)) :
    (∀ q, τ (symbolLift q) = ballMk K e (rename σB q)) ∧
    (∀ P, eval₂ τ (fun l => ballMk K e (rename σB (p.y₀ l))) (mvMapCoeffs symbolLift P) =
      ballMk K e (rename σB (aeval p.y₀ P))) ∧
    IsUnit (eval₂ τ (fun l => ballMk K e (rename σB (p.y₀ l)))
      (jacobianDet fun i => mvMapCoeffs symbolLift (p.G i))) := by
  classical
  obtain ⟨χ, hχdef⟩ : ∃ χ, χ = (ballMk K e).comp (rename σB).toRingHom := ⟨_, rfl⟩
  have hχ : ∀ q, χ q = ballMk K e (rename σB q) := fun q => by rw [hχdef]; rfl
  have hres : ∀ P, eval₂ χ (fun l => ballMk K e (rename σB (p.y₀ l))) P = χ (aeval p.y₀ P) := by
    have h := ringHom_ext (f := eval₂Hom χ fun l => ballMk K e (rename σB (p.y₀ l)))
      (g := χ.comp (aeval p.y₀).toRingHom) (fun r => by simp [hχdef]) fun l => by simp [hχdef]
    intro P
    simpa only [coe_eval₂Hom, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] using RingHom.congr_fun h P
  -- the lifted system is evaluated over `MvPolynomial (Fin e) (unitBall K)`, then reduced
  obtain ⟨τ', hτ'def⟩ : ∃ τ' : MvPolynomial (unitBall K ⊕ Fin eB) ℤ →+*
      MvPolynomial (Fin e) (unitBall K), τ' = eval₂Hom (Int.castRingHom _)
        (Sum.elim C fun i => X (σB i)) := ⟨_, rfl⟩
  have hτ' : ∀ q, τ' (symbolLift q) = (rename σB).toRingHom q := fun q => by
    rw [hτ'def, coe_eval₂Hom,
      eval₂_symbolLift C (fun i => X (σB i)) _ (fun _ => rfl) (fun _ => rfl)]
    exact RingHom.congr_fun (ringHom_ext (f := eval₂Hom C fun i => X (σB i))
      (g := (rename σB).toRingHom) (fun r => by simp) fun i => by simp) q
  have hττ' : τ = (ballMk K e).comp τ' := by
    rw [hτ, hτ'def]; exact ringHom_ext (fun r => by simp) fun l => by simp
  have hred : ∀ Q : MvPolynomial (Fin p.m) (MvPolynomial (unitBall K ⊕ Fin eB) ℤ),
      eval₂ τ (fun l => ballMk K e (rename σB (p.y₀ l))) Q =
        ballMk K e (eval₂ τ' (fun l => rename σB (p.y₀ l)) Q) := fun Q =>
    (congrArg (fun f => eval₂ f (fun l => ballMk K e (rename σB (p.y₀ l))) Q) hττ').trans
      (eval₂_comp_left (ballMk K e) τ' _ Q).symm
  have hmk : ∀ P, ballMk K e (eval₂ (rename σB).toRingHom (fun l => rename σB (p.y₀ l)) P) =
      χ (aeval p.y₀ P) := fun P =>
    (eval₂_comp_left (ballMk K e) (rename σB).toRingHom _ P).trans (hχdef ▸ hres P)
  have hlift : ∀ P, eval₂ τ (fun l => ballMk K e (rename σB (p.y₀ l)))
      (mvMapCoeffs symbolLift P) = χ (aeval p.y₀ P) := fun P =>
    (hred _).trans ((congrArg (ballMk K e)
      (eval₂_mvMapCoeffs_symbolLift τ' _ hτ' _ P)).trans (hmk P))
  refine ⟨fun q => by rw [hττ']; exact congrArg (ballMk K e) (hτ' q),
    fun P => (hlift P).trans (hχ _), ?_⟩
  obtain ⟨w, hw⟩ := p.hJ
  rw [(hred _).trans ((congrArg (ballMk K e)
    (eval₂_jacobianDet_mvMapCoeffs_symbolLift τ' _ hτ' _ p.G)).trans (hmk _))]
  refine IsUnit.of_mul_eq_one (χ w) ?_
  rw [← map_mul, hχ, ballMk_rename_eq σB hw, map_one, map_one]

/-- **Henselian functions of the moved point.** If `ℓA` keeps the leading terms, a Henselian
function of the evaluation point of `ℓA.act P (s ∘ σA)` at `s ∘ σB` is one of `P` at `s`. -/
theorem PreservesSameGraded.exists_isHenselFun_comp {eA eB e : ℕ}
    {ℓA : HenselianPointAction K eA} (hA : PreservesSameGraded ℓA) (σA : Fin eA → Fin e)
    (σB : Fin eB → Fin e) {g : (MvPolynomial (Fin eB) (unitBall K) →+* Ω) → Ω}
    {b : MvPolynomial (Fin eB) (unitBall K)}
    (hg : HenselFun.IsHenselFun (HenselFun.ballCIdeal (unitBall K) eB) g b) :
    ∃ g' : (MvPolynomial (Fin e) (unitBall K) →+* Ω) → Ω,
      HenselFun.IsHenselFun (HenselFun.ballCIdeal (unitBall K) e) g' (rename σB b) ∧
      ∀ (P : K →ₐ[k] Ω) (s : Fin e → Ω), IsPt P → (∀ i, absVal (s i) ≤ 1) →
        g (HenselFun.evalPt (((ℓA.act P (s ∘ σA)) : K →+* Ω).comp (unitBall K).subtype)
          (s ∘ σB)) = g' (HenselFun.evalPt ((P : K →+* Ω).comp (unitBall K).subtype) s) := by
  classical
  obtain ⟨τ, hτdef⟩ : ∃ τ : MvPolynomial (unitBall K ⊕ Fin eB) ℤ →+* BallQ K e,
      τ = eval₂Hom (Int.castRingHom _) fun l => ballMk K e (Sum.elim C (fun i => X (σB i)) l) :=
    ⟨_, rfl⟩
  obtain ⟨T, hT, hTs⟩ := hA.exists_isHenselFun_symbol σA σB τ hτdef
  obtain ⟨p, z, hz, hgz⟩ := hg
  obtain ⟨hτ, hlift, hJ⟩ := exists_symbolSystem_isUnit σB p τ hτdef
  obtain ⟨y, hyH, hyE⟩ := HenselFun.IsHenselFun.hensel (I := HenselFun.ballCIdeal (unitBall K) e)
    T τ hT (fun i => mvMapCoeffs symbolLift (p.G i)) (fun l => rename σB (p.y₀ l))
    (fun i => (hlift _).trans (ballMk_eq_zero_iff.2 (rename_mem_ballCIdeal σB (p.hG i)))) hJ
  have hE := HenselFun.IsHenselFun.eval₂ (I := HenselFun.ballCIdeal (unitBall K) e) T τ hT y
    (fun l => rename σB (p.y₀ l)) hyH (mvMapCoeffs symbolLift z) _
    ((hlift z).trans (ballMk_rename_eq σB hz)).symm
  refine ⟨_, hE, fun P s hP hs => ?_⟩
  have hsA : ∀ i, absVal ((s ∘ σA) i) ≤ 1 := fun i => hs (σA i)
  set π := HenselFun.evalPt ((P : K →+* Ω).comp (unitBall K).subtype) s with hπdef
  set π' := HenselFun.evalPt (((ℓA.act P (s ∘ σA)) : K →+* Ω).comp (unitBall K).subtype)
    (s ∘ σB) with hπ'def
  have hπ := isAdmissiblePoint_evalPt_of_isPt hP hs
  have hπ' := isAdmissiblePoint_evalPt_of_isPt (ℓA.isPt_act hP hsA) fun i => hs (σB i)
  have hTπ : ∀ q, T π (symbolLift q) = π' q := hTs P s hP hs
  have hTP : ∀ v (Q : MvPolynomial (Fin p.m) _),
      eval₂ (T π) v (mvMapCoeffs symbolLift Q) = eval₂ π' v Q :=
    eval₂_mvMapCoeffs_symbolLift (T π) π' hTπ
  have hsol : p.IsSolution π' (y π) := by
    refine ⟨fun i => (hTP (y π) (p.G i)).symm.trans (hyE π hπ i), fun l => ?_⟩
    have h₁ := ((hyH l).absVal_sub_lt_and_le_one hπ).1
    have h₂ := ((hT _ (rename σB (p.y₀ l)) (hτ (p.y₀ l)).symm).absVal_sub_lt_and_le_one
      hπ).1
    rw [hTπ] at h₂
    rw [← sub_sub_sub_cancel_right (y π l) (π' (p.y₀ l)) (π (rename σB (p.y₀ l)))]
    exact Valuation.map_sub_lt _ h₁ h₂
  exact (hgz π' hπ' (y π) hsol).trans (hTP _ _).symm

namespace HenselianPointAction

/-- **The composite action**: `ℓA` acts on `s ∘ σA`, then `ℓB` acts on `s ∘ σB`. It is a
Henselian point action when `ℓA` keeps the leading terms. -/
noncomputable def comp {eA eB e : ℕ} (ℓA : HenselianPointAction K eA)
    (ℓB : HenselianPointAction K eB) (hA : PreservesSameGraded ℓA) (σA : Fin eA → Fin e)
    (σB : Fin eB → Fin e) : HenselianPointAction K e where
  act P s := ℓB.act (ℓA.act P (s ∘ σA)) (s ∘ σB)
  hens f hf := by
    obtain ⟨cA, hcA, gA, hgA, hactA⟩ := ℓA.hens f hf
    obtain ⟨cB, hcB, gB, hgB, hactB⟩ := ℓB.hens f hf
    obtain ⟨g', hg', hg'e⟩ := hA.exists_isHenselFun_comp σA σB hgB
    refine ⟨cA * cB, by simp [hcA, hcB], fun π => gA (π.comp (rename σA).toRingHom) * g' π,
      ?_, fun P s hP hs => ?_⟩
    · have := (hgA.comp_ringHom (I := HenselFun.ballCIdeal (unitBall K) e)
        (rename σA).toRingHom fun _ hq => rename_mem_ballCIdeal σA hq).mul hg'
      simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, ← C_mul] using this
    · have hsA : ∀ i, absVal ((s ∘ σA) i) ≤ 1 := fun i => hs (σA i)
      show ℓB.act (ℓA.act P (s ∘ σA)) (s ∘ σB) f = _
      rw [hactB _ (s ∘ σB) (ℓA.isPt_act hP hsA) fun i => hs (σB i),
        hactA P (s ∘ σA) hP hsA, hg'e P s hP hs, mul_assoc, ← evalPt_comp_rename]

theorem comp_act {eA eB e : ℕ} (ℓA : HenselianPointAction K eA) (ℓB : HenselianPointAction K eB)
    (hA : PreservesSameGraded ℓA) (σA : Fin eA → Fin e) (σB : Fin eB → Fin e) (P : K →ₐ[k] Ω)
    (s : Fin e → Ω) : (ℓA.comp ℓB hA σA σB).act P s = ℓB.act (ℓA.act P (s ∘ σA)) (s ∘ σB) :=
  rfl

end HenselianPointAction

end Singularity.Charts.Letter
