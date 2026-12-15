/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.IntegerLetter
import Singularity.Charts.Letter.Spec.Closure
import Singularity.Charts.Letter.Spec.HenselClosure

/-!
# The transport of a Hensel value

Part S4 of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Let `φ` and `φ'` be ring maps into `Ω` with `|φ'| ≤ |φ|`, and `F` the extension of
`φ' ∘ φ⁻¹` to the closure of the image of `φ` (`AbsDominates.closureEval`). A Henselian function
`g` read through `φ` and `φ'` commutes with `F`: `F (g φ) = g φ'`. For a transport base, the
evaluations at `(P₀, c₀)` and at an admissible `(Q, c)` are such a pair as soon as a transport `Q'`
exists, and `Q'` is `F` on the closure. So a transport sends an element with a Hensel value at
`(P₀, c₀)` to the value of the same Henselian function at `(Q, c)`.

## Main results

* `Singularity.Charts.Letter.AbsDominates.closureEval_isHenselFun`: `F (g (φ ∘ ι)) = g (φ' ∘ ι)`.
* `Singularity.Charts.Letter.closureEval_isHenselFun_apply`: the same at the evaluations
  `(P₀, U(P₀, c₀)⁻¹, c₀)` and `(Q, U(Q, c)⁻¹, c)`.
* `Singularity.Charts.Letter.TransportBase.IsTransportTo.absDominates`: a transport exists only
  when the evaluation at `(Q, c)` is dominated by the one at `(P₀, c₀)`.
* `Singularity.Charts.Letter.TransportBase.IsTransportTo.apply_eq_of_isHenselFun` and
  `Singularity.Charts.Letter.TransportBase.transport_apply_of_isHenselFun`: a transport takes
  `f` with `W₀ f = g (P₀, U(P₀, c₀)⁻¹, c₀)` to `g (Q, U(Q, c)⁻¹, c)`.
* `Singularity.Charts.Letter.transportApplyOfIsHenselFun`: this is the interface
  `TransportApplyOfIsHenselFun` of part L1.

## The proof

Take a solution `y` of the Hensel system of `g` over `φ ∘ ι`. Its coordinates lie in the closure of
the image of `φ` (`HenselSystem.IsSolution.mem_valuedClosureSubring`), and `F ∘ y` is a solution
over `φ' ∘ ι`: `F` is a ring map that extends `φ' ∘ φ⁻¹`, and `|F (y i) - φ' (ι y₀ i)|` is at most
`|y i - φ (ι y₀ i)| < 1`. By uniqueness of solutions, `g (φ' ∘ ι) = z(F ∘ y) = F (z(y)) = F (g (φ ∘
ι))`. This is the analogue for a contraction on the closure of the equivariance of Henselian
functions under isometries of `Ω` (`HenselFun.IsHenselFun.apply_comp_isometry`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Letter

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] {I : Ideal A}

local notation "Ω" => HahnSeries ℝ κ

/-- **Henselian functions commute with the extension.** If `|φ'| ≤ |φ|` and `g` is Henselian, with
`φ ∘ ι` and `φ' ∘ ι` admissible, then the extension of `φ' ∘ φ⁻¹` sends `g (φ ∘ ι)` to
`g (φ' ∘ ι)`. -/
theorem AbsDominates.closureEval_isHenselFun {A' : Type*} [CommRing A'] {φ φ' : A' →+* Ω}
    (hφ : AbsDominates φ φ') (ι : A →+* A') (hπ : IsAdmissiblePoint I (φ.comp ι))
    (hπ' : IsAdmissiblePoint I (φ'.comp ι)) {g : (A →+* Ω) → Ω} {a : A}
    (hg : HenselFun.IsHenselFun I g a)
    (hm : g (φ.comp ι) ∈ Arc.valuedClosureSubring absVal φ.range) :
    hφ.closureEval ⟨g (φ.comp ι), hm⟩ = g (φ'.comp ι) := by
  obtain ⟨p, z, -, hz⟩ := hg
  obtain ⟨y, hy⟩ := p.exists_isSolution hπ
  have hyC : ∀ i, y i ∈ Arc.valuedClosureSubring absVal φ.range := by
    intro i ε hε
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := (show ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ ((φ.comp ι).range : Set Ω),
      absVal (y i - x) < ε from hy.mem_valuedClosureSubring hπ i) ε hε
    exact ⟨φ (ι b), RingHom.mem_range_self φ (ι b), hb⟩
  let C := Arc.valuedClosureSubring absVal φ.range
  let πC : A →+* C := (φ.comp ι).codRestrict C fun b => AbsDominates.apply_mem φ (ι b)
  let yC : Fin p.m → C := fun i => ⟨y i, hyC i⟩
  have e1 : C.subtype.comp πC = φ.comp ι := RingHom.ext fun _ => rfl
  have e2 : hφ.closureEval.comp πC = φ'.comp ι :=
    RingHom.ext fun b => hφ.closureEval_apply (ι b) (AbsDominates.apply_mem φ (ι b))
  have hsub : ∀ q, ((eval₂ πC yC q : C) : Ω) = eval₂ (φ.comp ι) y q := fun q =>
    (eval₂_comp_left C.subtype πC yC q).trans (congrArg (fun F => eval₂ F y q) e1)
  have hF : ∀ q, hφ.closureEval (eval₂ πC yC q) = eval₂ (φ'.comp ι) (hφ.closureEval ∘ yC) q :=
    fun q => (eval₂_comp_left hφ.closureEval πC yC q).trans
      (congrArg (fun F => eval₂ F (hφ.closureEval ∘ yC) q) e2)
  have hy' : p.IsSolution (φ'.comp ι) (hφ.closureEval ∘ yC) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h0 : eval₂ πC yC (p.G i) = 0 := Subtype.ext <| by
        rw [hsub, hy.1 i, ZeroMemClass.coe_zero]
      rw [← hF, h0, map_zero]
    · exact (hφ.absVal_closureEval_sub_le (yC i) (ι (p.y₀ i))).trans_lt (hy.2 i)
  rw [hz _ hπ' _ hy', ← hF]
  congr 1
  exact Subtype.ext ((hz _ hπ y hy).trans (hsub z).symm)

variable {k : Type u} [Field k] [Algebra k κ] {K : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}

/-- **At the evaluations with the inverse.** If the evaluation of `K[X][1/U]` at the admissible
`(Q, c)` is dominated by the one at the admissible `(P₀, c₀)`, then the extension sends
`g (P₀, U(P₀, c₀)⁻¹, c₀)` to `g (Q, U(Q, c)⁻¹, c)`. -/
theorem closureEval_isHenselFun_apply {U : MvPolynomial (Fin n) K}
    {U₀ : MvPolynomial (Fin n) (unitBall K)} (hU : map (unitBall K).subtype U₀ = U)
    {P₀ Q : K →ₐ[k] Ω} {c₀ c : Fin n → Ω} (hP : IsAdmissibleAt U P₀ c₀)
    (hQ : IsAdmissibleAt U Q c)
    (hφ : AbsDominates (awayEval U P₀ c₀ hP.ne_zero) (awayEval U Q c hQ.ne_zero))
    {g : (MvPolynomial (Option (Fin n)) (unitBall K) →+* Ω) → Ω}
    {a : MvPolynomial (Option (Fin n)) (unitBall K)}
    (hg : HenselFun.IsHenselFun (smallInvIdeal U₀) g a)
    (hm : g (evalWithInv U₀ P₀ c₀) ∈
      Arc.valuedClosureSubring absVal (awayEval U P₀ c₀ hP.ne_zero).range) :
    hφ.closureEval ⟨g (evalWithInv U₀ P₀ c₀), hm⟩ = g (evalWithInv U₀ Q c) := by
  subst hU
  have eP := awayEval_comp_toAway rfl P₀ c₀ hP.ne_zero
  have eQ := awayEval_comp_toAway rfl Q c hQ.ne_zero
  have hπ := isAdmissiblePoint_evalWithInv (U := U₀) hP
  rw [← eP] at hπ
  have hπ' := isAdmissiblePoint_evalWithInv (U := U₀) hQ
  rw [← eQ] at hπ'
  have hm' := hm
  rw [← eP] at hm'
  have key := hφ.closureEval_isHenselFun _ hπ hπ' hg hm'
  rw [eQ] at key
  exact (congrArg hφ.closureEval (Subtype.ext (congrArg g eP.symm))).trans key

namespace TransportBase

/-- **A transport forces domination.** If a transport to `(Q, c)` exists, then the evaluation of
`K[X][1/U]` at `(Q, c)` is dominated by the one at `(P₀, c₀)`: take `a = 0` in the bound. -/
theorem IsTransportTo.absDominates {U : MvPolynomial (Fin n) K} {B : TransportBase K U}
    {Q : K →ₐ[k] Ω} {c : Fin n → Ω} {h : IsAdmissibleAt U Q c} {Q' : K →ₐ[k] Ω}
    (hQ' : B.IsTransportTo h Q') :
    AbsDominates (awayEval U B.P₀ B.c₀ B.adm.ne_zero) (awayEval U Q c h.ne_zero) := fun b => by
  have h0 := hQ' 0 (by rw [map_zero]; exact zero_mem _) b
  simpa only [map_zero, zero_sub, Valuation.map_neg] using h0

/-- **A transport of a Hensel value.** If `W₀ f` is the value of a Henselian function `g` at
`(P₀, U(P₀, c₀)⁻¹, c₀)`, then every transport to `(Q, c)` sends `f` to `g (Q, U(Q, c)⁻¹, c)`. -/
theorem IsTransportTo.apply_eq_of_isHenselFun {U : MvPolynomial (Fin n) K}
    {U₀ : MvPolynomial (Fin n) (unitBall K)} (hU : map (unitBall K).subtype U₀ = U)
    {B : TransportBase K U} {Q : K →ₐ[k] Ω} {c : Fin n → Ω} {h : IsAdmissibleAt U Q c}
    {Q' : K →ₐ[k] Ω} (hQ' : B.IsTransportTo h Q')
    {g : (MvPolynomial (Option (Fin n)) (unitBall K) →+* Ω) → Ω}
    {a : MvPolynomial (Option (Fin n)) (unitBall K)}
    (hg : HenselFun.IsHenselFun (smallInvIdeal U₀) g a) {f : K}
    (hf : B.W₀ f = g (evalWithInv U₀ B.P₀ B.c₀)) : Q' f = g (evalWithInv U₀ Q c) := by
  have hm' : g (evalWithInv U₀ B.P₀ B.c₀) ∈
      Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range :=
    IsHenselValue.mem_valuedClosureSubring hU B.adm ⟨g, a, hg, rfl⟩
  have hm : B.W₀ f ∈ Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range :=
    hf ▸ hm'
  rw [← closureEval_isHenselFun_apply hU B.adm h hQ'.absDominates hg hm']
  refine (hQ'.absDominates.closureEval_eq_of_forall_le _ fun b => ?_).symm
  have hb := hQ' f hm b
  rwa [hf] at hb

theorem transport_apply_of_isHenselFun {n : ℕ} {U : MvPolynomial (Fin n) K}
    {U₀ : MvPolynomial (Fin n) (unitBall K)} (hU : map (unitBall K).subtype U₀ = U)
    (B : TransportBase K U) {Q : K →ₐ[k] Ω} {c : Fin n → Ω} (h : IsAdmissibleAt U Q c)
    (he : ∃ Q', B.IsTransportTo h Q')
    {g : (MvPolynomial (Option (Fin n)) (unitBall K) →+* Ω) → Ω}
    {a : MvPolynomial (Option (Fin n)) (unitBall K)}
    (hg : HenselFun.IsHenselFun (smallInvIdeal U₀) g a) {f : K}
    (hf : B.W₀ f = g (evalWithInv U₀ B.P₀ B.c₀)) :
    B.transport h f = g (evalWithInv U₀ Q c) :=
  (B.isTransportTo_transport he).apply_eq_of_isHenselFun hU hg hf

end TransportBase

/-- Part S4 discharges the interface `TransportApplyOfIsHenselFun` of part L1. -/
theorem transportApplyOfIsHenselFun : TransportApplyOfIsHenselFun K :=
  fun hU B => TransportBase.transport_apply_of_isHenselFun hU B

/-! ### Tests -/

/-- Test: the extension sends the value of a polynomial at `(P₀, U(P₀, c₀)⁻¹, c₀)` to its value at
`(Q, U(Q, c)⁻¹, c)`. -/
example {U₀ : MvPolynomial (Fin n) (unitBall K)} {P₀ Q : K →ₐ[k] Ω} {c₀ c : Fin n → Ω}
    (hP : IsAdmissibleAt (map (unitBall K).subtype U₀) P₀ c₀)
    (hQ : IsAdmissibleAt (map (unitBall K).subtype U₀) Q c)
    (hφ : AbsDominates (awayEval (map (unitBall K).subtype U₀) P₀ c₀ hP.ne_zero)
      (awayEval (map (unitBall K).subtype U₀) Q c hQ.ne_zero))
    (b : MvPolynomial (Option (Fin n)) (unitBall K))
    (hm : evalWithInv U₀ P₀ c₀ b ∈ Arc.valuedClosureSubring absVal
      (awayEval (map (unitBall K).subtype U₀) P₀ c₀ hP.ne_zero).range) :
    hφ.closureEval ⟨evalWithInv U₀ P₀ c₀ b, hm⟩ = evalWithInv U₀ Q c b :=
  closureEval_isHenselFun_apply (U₀ := U₀) (g := fun π => π b) rfl hP hQ hφ
    (HenselFun.isHenselFun_apply b) hm

/-- Test: a transport to the base point itself forces self domination, the trivial case. -/
example {U : MvPolynomial (Fin n) K} (B : TransportBase K U) {Q' : K →ₐ[k] Ω}
    (hQ' : B.IsTransportTo B.adm Q') :
    AbsDominates (awayEval U B.P₀ B.c₀ B.adm.ne_zero) (awayEval U B.P₀ B.c₀ B.adm.ne_zero) :=
  hQ'.absDominates

end Singularity.Charts.Letter
