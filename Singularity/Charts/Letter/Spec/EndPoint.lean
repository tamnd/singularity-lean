/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.GradedMatch
import Singularity.Charts.Letter.Spec.TransportFacts

/-!
# The end point of a transport

Part S5a of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Let `B` be a transport base over `U` with Gauss pair `(P₀, c₀)`, let `φ` be the
evaluation at `(P₀, c₀)` on `K[X][1/U]`, and let `F_Q` be the extension by continuity of the
evaluation at an admissible `(Q, c)` to the closure of the image of `φ`. Every value of `W₀` lies
in that closure, and the transport `T` of `W₀` to `(Q, c)` is `z ↦ F_Q (W₀ z)`. The evaluation at
`(W₀, c₀)` also lands in the closure, and the evaluation at `(T, c)` is `F_Q` after it. So if a
second base `B'` with the same Gauss pair carries `(W₀, c₀)` back to `P₀`, then `B'` carries
`(T, c)` back to `Q`: the two transports are inverse to each other.

## Main results

* `Singularity.Charts.Letter.inv_mem_valuedClosureSubring`: an element of a closed subring near an
  element with inverse in the closure has its inverse in the closure.
* `Singularity.Charts.Letter.TransportBase.W₀_mem_closure`: every value of `W₀` lies in the
  closure of the image of `φ`.
* `Singularity.Charts.Letter.TransportBase.transport_apply_eq_closureEval`: the transport is the
  extension by continuity applied to `W₀`.
* `Singularity.Charts.Letter.TransportBase.closureEval_transport`: the extension at `(T, c)` is
  the extension at `(Q, c)` after the extension at `(W₀, c₀)`.
* `Singularity.Charts.Letter.TransportBase.transport_transport_eq`: the transport back.
* `Singularity.Charts.Letter.TransportBase.transport_W₀_eq_of_isometry`: the transport back of
  `(W₀, c₀)` to `P₀`, from an isometric automorphism exchanging the two points.

## The proof

An inverse in the closure is a geometric series: if `|1 - u| < 1` then the partial sums of
`∑ (1 - u)^i` lie in the closure and approach `u⁻¹`. This inverts `W₀ b / P₀ b` (by `B.sg`) and
`U(W₀, c₀) / U(P₀, c₀)` (by `B.sg` and the Gauss point). Both sides of the chain rule are ring maps
on `K[X][1/U]` that agree on the constants and on the variables, and the extension at `(T, c)` is
characterized by its approximation bound.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Letter

/-- **Inverses in a closed subring.** If `x` and `s⁻¹` lie in the closure of `S` and
`|x - s| < |s|`, then `x⁻¹` lies in the closure: `x s⁻¹` is within `1` of `1`, and its inverse is
the limit of the partial sums of a geometric series. -/
theorem inv_mem_valuedClosureSubring {P : Type*} [Field P] {w : Valuation P ℝ≥0}
    {S : Subring P} {x s : P} (hx : x ∈ Arc.valuedClosureSubring w S)
    (hs : s⁻¹ ∈ Arc.valuedClosureSubring w S) (h : w (x - s) < w s) :
    x⁻¹ ∈ Arc.valuedClosureSubring w S := by
  have hs0 : s ≠ 0 := (Valuation.ne_zero_iff w).1 (zero_le.trans_lt h).ne'
  have hu : w (1 - x * s⁻¹) < 1 := by
    rw [show 1 - x * s⁻¹ = (s - x) * s⁻¹ by rw [sub_mul, mul_inv_cancel₀ hs0], map_mul,
      map_inv₀, ← div_eq_mul_inv, div_lt_one ((Valuation.pos_iff w).2 hs0),
      Valuation.map_sub_swap]
    exact h
  set u := x * s⁻¹ with hu_def
  have hu0 : u ≠ 0 := fun e => by simp [e] at hu
  have hum : u ∈ Arc.valuedClosureSubring w S := mul_mem hx hs
  have hinv : u⁻¹ ∈ Arc.valuedClosureSubring w S := by
    refine Arc.valuedClosure_valuedClosure_subset w (S : Set P) fun ε hε => ?_
    obtain ⟨n, hn⟩ := _root_.exists_pow_lt_of_lt_one hε hu
    refine ⟨∑ i ∈ Finset.range n, (1 - u) ^ i,
      (Arc.valuedClosureSubring w S).sum_mem fun i _ => pow_mem (sub_mem (one_mem _) hum) i, ?_⟩
    have hg := mul_neg_geom_sum (1 - u) n
    rw [sub_sub_cancel] at hg
    have hw : w u = 1 := by
      have := Valuation.map_eq_of_sub_lt w (x := 1) (y := u)
        (by rwa [Valuation.map_sub_swap, map_one])
      rwa [map_one] at this
    rw [show u⁻¹ - ∑ i ∈ Finset.range n, (1 - u) ^ i =
        u⁻¹ * (1 - u * ∑ i ∈ Finset.range n, (1 - u) ^ i) by
      rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul], hg, sub_sub_cancel,
      map_mul, map_inv₀, hw, inv_one, one_mul, map_pow]
    exact hn
  have e : x⁻¹ = s⁻¹ * u⁻¹ := by
    rw [hu_def, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  rw [e]
  exact mul_mem hs hinv

/-- The extension sends an element equal to `φ(a)` to `φ'(a)`, whatever the proof of membership. -/
private theorem AbsDominates.closureEval_eq_apply {κ : Type*} [Field κ] {A : Type*} [CommRing A]
    {φ φ' : A →+* HahnSeries ℝ κ} (hφ : AbsDominates φ φ') {y : HahnSeries ℝ κ}
    (hy : y ∈ Arc.valuedClosureSubring absVal φ.range) (a : A) (e : y = φ a) :
    hφ.closureEval ⟨y, hy⟩ = φ' a := by
  subst e
  exact hφ.closureEval_apply a hy

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}

namespace TransportBase

variable {U : MvPolynomial (Fin N) K} (B : TransportBase K U)

/-- `(W₀, c₀)` is admissible: it is the transport of `W₀` to `(P₀, c₀)`. -/
theorem isAdmissibleAt_W₀ : IsAdmissibleAt U B.W₀ B.c₀ :=
  B.transport_self ▸ B.isAdmissible_transport B.adm

private theorem P₀_mem (z : K) :
    B.P₀ z ∈ Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range := by
  have h := AbsDominates.apply_mem (awayEval U B.P₀ B.c₀ B.adm.ne_zero)
    (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C z))
  rwa [awayEval_algebraMap, evalAt_apply, eval₂_C] at h

private theorem c₀_mem (i : Fin N) :
    B.c₀ i ∈ Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range := by
  have h := AbsDominates.apply_mem (awayEval U B.P₀ B.c₀ B.adm.ne_zero)
    (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (X i))
  rwa [awayEval_algebraMap, evalAt_apply, eval₂_X] at h

/-- **The terminal closure.** Every value of `W₀` lies in the closure of the image of `φ`: write
`z = a / b` with `W₀ a`, `W₀ b` in the closure, and invert `W₀ b` near `P₀ b`. -/
theorem W₀_mem_closure (z : K) :
    B.W₀ z ∈ Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range := by
  obtain ⟨a, b, hb, rfl, ha, hb'⟩ := B.frac z
  have hinv := inv_mem_valuedClosureSubring hb' (s := B.P₀ b)
    (by rw [← map_inv₀]; exact B.P₀_mem b⁻¹) (B.sg b hb)
  rw [map_div₀, div_eq_mul_inv]
  exact mul_mem ha hinv

/-- **The transport is the extension applied to `W₀`.** -/
theorem transport_apply_eq_closureEval {Q : K →ₐ[k] Ω} {c : Fin N → Ω}
    (h : IsAdmissibleAt U Q c) (z : K) :
    B.transport h z =
      (awayEval_lipschitz B.adm B.gauss h).closureEval ⟨B.W₀ z, B.W₀_mem_closure z⟩ :=
  ((awayEval_lipschitz B.adm B.gauss h).closureEval_eq_of_forall_le _
    (B.transport_spec h z (B.W₀_mem_closure z))).symm

/-- The evaluation at `(W₀, c₀)` lands in the closure of the image of `φ`. -/
theorem awayEval_W₀_mem_closure (b : Localization.Away U) :
    awayEval U B.W₀ B.c₀ B.isAdmissibleAt_W₀.ne_zero b ∈
      Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range := by
  have hev : ∀ p, evalAt B.W₀ B.c₀ p ∈
      Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range := fun p =>
    eval₂_mem (fun d _ => B.W₀_mem_closure _) B.c₀_mem
  have hs : (evalAt B.P₀ B.c₀ U)⁻¹ ∈
      Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range := by
    have h := AbsDominates.apply_mem (awayEval U B.P₀ B.c₀ B.adm.ne_zero)
      (IsLocalization.mk' _ 1 (⟨U ^ 1, 1, rfl⟩ : Submonoid.powers U))
    rwa [awayEval_mk', map_one, pow_one, one_div] at h
  have hU : U ≠ 0 := fun h0 =>
    B.adm.ne_zero ((congrArg (evalAt B.P₀ B.c₀) h0).trans (map_zero _))
  have hinv := inv_mem_valuedClosureSubring (hev U) hs (s := evalAt B.P₀ B.c₀ U)
    (absVal_eval₂_sub_lt_of_isGaussPoint B.adm.abs_le B.gauss B.sg hU)
  obtain ⟨p, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers U) b
  rw [awayEval_mk', div_eq_mul_inv, ← inv_pow]
  exact mul_mem (hev p) (pow_mem hinv n)

/-- The extension at `(W₀, c₀)` maps the closure of the image of `φ` into itself. -/
theorem closureEval_W₀_mem
    (y : Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range) :
    (awayEval_lipschitz B.adm B.gauss B.isAdmissibleAt_W₀).closureEval y ∈
      Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range := by
  refine Arc.valuedClosure_valuedClosure_subset absVal _ fun ε hε => ?_
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ :=
    (awayEval_lipschitz B.adm B.gauss B.isAdmissibleAt_W₀).closureEval_mem y ε hε
  exact ⟨_, B.awayEval_W₀_mem_closure b, hb⟩

/-- **The chain rule.** The evaluation at `(T, c)` is the extension at `(Q, c)` after the
evaluation at `(W₀, c₀)`: both are ring maps on `K[X][1/U]`, equal on constants and variables. -/
theorem awayEval_transport {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (h : IsAdmissibleAt U Q c)
    (h' : IsAdmissibleAt U (B.transport h) c) (b : Localization.Away U) :
    awayEval U (B.transport h) c h'.ne_zero b =
      (awayEval_lipschitz B.adm B.gauss h).closureEval
        ⟨awayEval U B.W₀ B.c₀ B.isAdmissibleAt_W₀.ne_zero b, B.awayEval_W₀_mem_closure b⟩ := by
  have hd := awayEval_lipschitz B.adm B.gauss h
  let g : Localization.Away U →+* Ω := hd.closureEval.comp
    ((awayEval U B.W₀ B.c₀ B.isAdmissibleAt_W₀.ne_zero).codRestrict _ B.awayEval_W₀_mem_closure)
  have e : awayEval U (B.transport h) c h'.ne_zero = g := by
    refine IsLocalization.ringHom_ext (Submonoid.powers U)
      (MvPolynomial.ringHom_ext (fun z => ?_) fun i => ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, awayEval_algebraMap, evalAt_apply, eval₂_C]
      refine (B.transport_apply_eq_closureEval h z).trans ?_
      refine congrArg hd.closureEval (Subtype.ext ?_)
      change B.W₀ z = awayEval U B.W₀ B.c₀ _ (algebraMap _ _ (C z))
      rw [awayEval_algebraMap, evalAt_apply, eval₂_C]
      rfl
    · rw [RingHom.comp_apply, RingHom.comp_apply, awayEval_algebraMap, evalAt_apply, eval₂_X]
      refine Eq.trans ?_ (hd.closureEval_eq_apply (B.awayEval_W₀_mem_closure _)
        (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (X i)) ?_).symm
      · rw [awayEval_algebraMap, evalAt_apply, eval₂_X]
      · rw [awayEval_algebraMap, awayEval_algebraMap, evalAt_apply, evalAt_apply, eval₂_X,
          eval₂_X]
  exact DFunLike.congr_fun e b

/-- **The extensions compose along the transport.** The extension at `(T, c)` is the extension at
`(Q, c)` after the extension at `(W₀, c₀)`, by the approximation bound. -/
theorem closureEval_transport {Q : K →ₐ[k] Ω} {c : Fin N → Ω} (h : IsAdmissibleAt U Q c)
    (h' : IsAdmissibleAt U (B.transport h) c)
    (y : Arc.valuedClosureSubring absVal (awayEval U B.P₀ B.c₀ B.adm.ne_zero).range) :
    (awayEval_lipschitz B.adm B.gauss h').closureEval y =
      (awayEval_lipschitz B.adm B.gauss h).closureEval
        ⟨(awayEval_lipschitz B.adm B.gauss B.isAdmissibleAt_W₀).closureEval y,
          B.closureEval_W₀_mem y⟩ := by
  refine (awayEval_lipschitz B.adm B.gauss h').closureEval_eq_of_forall_le y fun b => ?_
  rw [B.awayEval_transport h h' b]
  exact ((awayEval_lipschitz B.adm B.gauss h).absVal_closureEval_sub_closureEval_le _ _).trans
    ((awayEval_lipschitz B.adm B.gauss B.isAdmissibleAt_W₀).absVal_closureEval_sub_le y b)

/-- The transport depends only on the pair `(Q, c)`, not on the proof of admissibility. -/
private theorem transport_congr {Q₁ Q₂ : K →ₐ[k] Ω} {c₁ c₂ : Fin N → Ω}
    (h₁ : IsAdmissibleAt U Q₁ c₁) (h₂ : IsAdmissibleAt U Q₂ c₂) (hQ : Q₁ = Q₂) (hc : c₁ = c₂) :
    B.transport h₁ = B.transport h₂ := by
  subst hQ hc
  rfl

/-- **The transport back.** If `B'` has the Gauss pair of `B` and carries `(W₀, c₀)` back to
`P₀`, then it carries the transport `(T, c)` back to `Q`. -/
theorem transport_transport_eq (B' : TransportBase K U) (hP : B'.P₀ = B.P₀) (hc : B'.c₀ = B.c₀)
    (hback : B'.transport B.isAdmissibleAt_W₀ = B.P₀) {Q : K →ₐ[k] Ω} {c : Fin N → Ω}
    (h : IsAdmissibleAt U Q c) (h' : IsAdmissibleAt U (B.transport h) c) :
    B'.transport h' = Q := by
  obtain ⟨P₀', c₀', adm', gauss', W₀', sg', frac'⟩ := B'
  subst hP hc
  refine AlgHom.ext fun z => ?_
  set B'' : TransportBase K U := ⟨B.P₀, B.c₀, adm', gauss', W₀', sg', frac'⟩
  have hW := B''.transport_apply_eq_closureEval B.isAdmissibleAt_W₀ z
  rw [hback] at hW
  rw [B''.transport_apply_eq_closureEval h', B.closureEval_transport h h']
  refine (awayEval_lipschitz B.adm B.gauss h).closureEval_eq_apply _
    (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C z)) ?_ |>.trans ?_
  · rw [awayEval_algebraMap, evalAt_apply, eval₂_C]
    exact hW.symm
  · rw [awayEval_algebraMap, evalAt_apply, eval₂_C]
    rfl

/-- **The transport back from an isometry.** If an isometric automorphism `γ` fixes `c₀`, sends
`P₀` to `W₀` and `W₀'` to `P₀`, then `B'` carries `(W₀, c₀)` back to `P₀`. -/
theorem transport_W₀_eq_of_isometry (B' : TransportBase K U) (hP : B'.P₀ = B.P₀)
    (hc : B'.c₀ = B.c₀) (γ : isometricAut k κ)
    (hγc : ∀ i, (γ : Ω ≃ₐ[k] Ω) (B.c₀ i) = B.c₀ i)
    (hγP : ((γ : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp B.P₀ = B.W₀)
    (hγW : ((γ : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp B'.W₀ = B.P₀) :
    B'.transport B.isAdmissibleAt_W₀ = B.P₀ := by
  rw [B'.transport_congr B.isAdmissibleAt_W₀ (B'.adm.comp γ) (by rw [hP, hγP])
      (funext fun i => by rw [hc, hγc]), B'.transport_comp B'.adm γ, B'.transport_self, hγW]

end TransportBase

end Singularity.Charts.Letter
