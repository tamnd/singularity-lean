/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.Defs
import Singularity.Charts.Proof.HenselFunFinite
import Singularity.Charts.RadiusPos

/-!
# The letter of a transport base at integer constants

Part L1 of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Fix an integral polynomial `U₀` in `n` variables over the closed unit ball of `K`,
integer constants `α` with `|U₀(α)| = 1`, and let `U` be `U₀` over `K` in the first `n` of `n + 1`
variables. At a point `P` of `K` and `t` with `|t| ≤ 1`, the parameters `(P α, t)` are admissible
for `U`. The substitution `Y ↦ U₀(α)⁻¹`, `X_i ↦ α_i`, `X_n ↦ X` sends the ideal of small
constants and of `Y U - 1` into the ideal of small constants of `𝒪_K[X]`, and the evaluation at
`(P, U(P, (P α, t))⁻¹, (P α, t))` is the evaluation at `(P, t)` after it.

## Main results

* `Charts.Letter.evalAt_snoc_rename_castSucc`: `U(P, (P α, t)) = P (U₀(α))`.
* `Charts.Letter.isAdmissibleAt_snoc`: `(P, (P α, t))` is admissible for `U`.
* `Charts.Letter.integerSubst`: the substitution at the integer constants.
* `Charts.Letter.smallInvIdeal_le_comap_integerSubst`: it sends `smallInvIdeal` into the small
  constants.
* `Charts.Letter.evalWithInv_snoc_eq_comp`: the evaluation with the inverse is the evaluation of
  `𝒪_K[X]` after the substitution.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}

/-- `U` over `K` in the first `n` of `n + 1` variables, evaluated at `(P α, t)`, is `P (U₀(α))`. -/
theorem evalAt_snoc_rename_castSucc (U₀ : MvPolynomial (Fin n) (unitBall K))
    (α : Fin n → unitBall K) (P : K →ₐ[k] HahnSeries ℝ κ) (t : HahnSeries ℝ κ) :
    evalAt P (Fin.snoc (α := fun _ => HahnSeries ℝ κ) (fun i => P (α i : K)) t)
      (rename Fin.castSucc (map (unitBall K).subtype U₀)) = P ((eval α U₀ : unitBall K) : K) := by
  rw [evalAt_apply, eval₂_rename, eval₂_map]
  have h := eval₂_comp_left ((P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype)
    (RingHom.id _) α U₀
  rw [RingHom.comp_id] at h
  refine (h.trans ?_).symm
  congr 1
  funext i
  simp

/-- At a point `P` and `t` with `|t| ≤ 1`, the parameters `(P α, t)` are admissible for `U` when
`|U₀(α)| = 1`. -/
theorem isAdmissibleAt_snoc {U₀ : MvPolynomial (Fin n) (unitBall K)} {α : Fin n → unitBall K}
    (hα : absVal (((eval α U₀ : unitBall K) : K) : HahnSeries ℝ κ) = 1)
    {P : K →ₐ[k] HahnSeries ℝ κ} (hP : IsPt P) {t : HahnSeries ℝ κ} (ht : absVal t ≤ 1) :
    IsAdmissibleAt (rename Fin.castSucc (map (unitBall K).subtype U₀)) P
      (Fin.snoc (α := fun _ => HahnSeries ℝ κ) (fun i => P (α i : K)) t) := by
  refine ⟨hP, fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using ht
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (hP _).trans_le (α i).2
  · rw [evalAt_snoc_rename_castSucc]
    exact (hP _).trans hα

/-- The substitution at the integer constants `α`: `Y ↦ U₀(α)⁻¹`, `X_i ↦ α_i` for `i < n` and
`X_n ↦ X`. -/
def integerSubst {U₀ : MvPolynomial (Fin n) (unitBall K)} (α : Fin n → unitBall K)
    (hu : IsUnit (eval α U₀)) :
    MvPolynomial (Option (Fin (n + 1))) (unitBall K) →+* MvPolynomial (Fin 1) (unitBall K) :=
  eval₂Hom C fun o => o.elim (C (↑hu.unit⁻¹ : unitBall K))
    (Fin.lastCases (X 0) fun i => C (α i))

theorem integerSubst_rename_some {U₀ : MvPolynomial (Fin n) (unitBall K)}
    {α : Fin n → unitBall K} (hu : IsUnit (eval α U₀)) :
    integerSubst α hu (rename some (rename Fin.castSucc U₀)) = C (eval α U₀) := by
  rw [integerSubst, coe_eval₂Hom, eval₂_rename, eval₂_rename]
  have h := eval₂_comp_left (C : unitBall K →+* MvPolynomial (Fin 1) (unitBall K))
    (RingHom.id _) α U₀
  rw [RingHom.comp_id] at h
  refine Eq.trans ?_ h.symm
  congr 1
  funext i
  simp

/-- The substitution sends the small constants and `Y U - 1` to the small constants. -/
theorem smallInvIdeal_le_comap_integerSubst {U₀ : MvPolynomial (Fin n) (unitBall K)}
    {α : Fin n → unitBall K} (hu : IsUnit (eval α U₀)) :
    smallInvIdeal (rename Fin.castSucc U₀) ≤
      (HenselFun.ballCIdeal (unitBall K) 1).comap (integerSubst α hu) := by
  rw [smallInvIdeal, Ideal.span_le]
  rintro p (⟨r, hr, rfl⟩ | rfl)
  · rw [SetLike.mem_coe, Ideal.mem_comap, integerSubst, coe_eval₂Hom, eval₂_C]
    exact HenselFun.C_mem_ballCIdeal hr
  · rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul, map_one, integerSubst_rename_some]
    have hX : integerSubst α hu (X none) = C (↑hu.unit⁻¹ : unitBall K) := by
      rw [integerSubst, coe_eval₂Hom, eval₂_X, Option.elim_none]
    rw [hX, ← C_mul, hu.val_inv_mul, C_1, sub_self]
    exact zero_mem _

/-- The evaluation at `(P, U(P, (P α, t))⁻¹, (P α, t))` is the evaluation at `(P, t)` after the
substitution at the integer constants. -/
theorem evalWithInv_snoc_eq_comp {U₀ : MvPolynomial (Fin n) (unitBall K)}
    {α : Fin n → unitBall K} (hu : IsUnit (eval α U₀)) (P : K →ₐ[k] HahnSeries ℝ κ)
    (s : Fin 1 → HahnSeries ℝ κ) :
    evalWithInv (rename Fin.castSucc U₀) P
        (Fin.snoc (α := fun _ => HahnSeries ℝ κ) (fun i => P (α i : K)) (s 0)) =
      (HenselFun.evalPt ((P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype) s).comp
        (integerSubst α hu) := by
  set φ := (P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype
  have hU : eval₂ φ (Fin.snoc (α := fun _ => HahnSeries ℝ κ) (fun i => P (α i : K)) (s 0))
      (rename Fin.castSucc U₀) = φ (eval α U₀) := by
    have h := evalAt_snoc_rename_castSucc U₀ α P (s 0)
    rw [evalAt_apply, eval₂_rename, eval₂_map] at h
    rw [eval₂_rename]
    exact h
  refine ringHom_ext (fun r => ?_) fun o => ?_
  · simp [evalWithInv, integerSubst, φ]
  · rcases o with _ | j
    · have e1 : evalWithInv (rename Fin.castSucc U₀) P
          (Fin.snoc (α := fun _ => HahnSeries ℝ κ) (fun i => P (α i : K)) (s 0)) (X none) =
          (φ (eval α U₀))⁻¹ := by
        rw [evalWithInv, coe_eval₂Hom, eval₂_X, Option.elim_none, hU]
      have e2 : ((HenselFun.evalPt φ s).comp (integerSubst α hu)) (X none) =
          φ (↑hu.unit⁻¹ : unitBall K) := by
        rw [RingHom.comp_apply, integerSubst, coe_eval₂Hom, eval₂_X, Option.elim_none,
          HenselFun.evalPt_apply, eval₂_C]
      rw [e1, e2]
      exact ((map_units_inv (φ : unitBall K →* HahnSeries ℝ κ) hu.unit).trans
        (by rw [MonoidHom.coe_ofClass, hu.unit_spec])).symm
    · rw [evalWithInv, coe_eval₂Hom, eval₂_X, Option.elim_some, RingHom.comp_apply,
        integerSubst, coe_eval₂Hom, eval₂_X, Option.elim_some]
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last, Fin.lastCases_last, HenselFun.evalPt_apply, eval₂_X]
      | cast i => simp [Fin.snoc_castSucc, Fin.lastCases_castSucc, φ]

variable (K) in
/-- The transport of a Hensel value is the same Henselian function at the target: if `W₀ f` is
the value of a Henselian function `g` of `(𝒪_K[Y, X], smallInvIdeal U₀)` at `(P₀, U(P₀, c₀)⁻¹,
c₀)` and a transport to the admissible `(Q, c)` exists, then the transport sends `f` to the value
of `g` at `(Q, U(Q, c)⁻¹, c)`. This is a temporary interface: it is discharged by part S4 of
block B3.4b (`TransportBase.transport_apply_of_isHenselFun`). -/
def TransportApplyOfIsHenselFun : Prop :=
  ∀ {n : ℕ} {U : MvPolynomial (Fin n) K} {U₀ : MvPolynomial (Fin n) (unitBall K)},
    map (unitBall K).subtype U₀ = U → ∀ (B : TransportBase K U) {Q : K →ₐ[k] HahnSeries ℝ κ}
    {c : Fin n → HahnSeries ℝ κ} (h : IsAdmissibleAt U Q c), (∃ Q', B.IsTransportTo h Q') →
    ∀ {g : (MvPolynomial (Option (Fin n)) (unitBall K) →+* HahnSeries ℝ κ) → HahnSeries ℝ κ}
    {a : MvPolynomial (Option (Fin n)) (unitBall K)},
    HenselFun.IsHenselFun (smallInvIdeal U₀) g a → ∀ {f : K},
    B.W₀ f = g (evalWithInv U₀ B.P₀ B.c₀) → B.transport h f = g (evalWithInv U₀ Q c)

/-- **The transport on the algebra of the generators is Henselian.** If the transport of `W₀`
exists at every admissible pair and `W₀` takes Hensel values on `A`, then for every `a` in the
`k`-algebra generated by `A` there is a Henselian function `G` of the small constants of `𝒪_K[X]`
with `transport (P, (P α, s)) a = G (P, s)` at every admissible `(P, (P α, s))`. -/
theorem exists_isHenselFun_transport_of_mem_adjoin (hS4 : TransportApplyOfIsHenselFun K)
    {U₀ : MvPolynomial (Fin n) (unitBall K)} {α : Fin n → unitBall K} (hu : IsUnit (eval α U₀))
    (B : TransportBase K (rename Fin.castSucc (map (unitBall K).subtype U₀)))
    (he : ∀ {Q : K →ₐ[k] HahnSeries ℝ κ} {c : Fin (n + 1) → HahnSeries ℝ κ}
      (h : IsAdmissibleAt (rename Fin.castSucc (map (unitBall K).subtype U₀)) Q c),
      ∃ Q', B.IsTransportTo h Q')
    {A : Finset K} (hA : ∀ f ∈ A, IsHenselValue (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f))
    {a : K} (ha : a ∈ Algebra.adjoin k (A : Set K)) :
    ∃ (G : (MvPolynomial (Fin 1) (unitBall K) →+* HahnSeries ℝ κ) → HahnSeries ℝ κ)
      (r : MvPolynomial (Fin 1) (unitBall K)),
      HenselFun.IsHenselFun (HenselFun.ballCIdeal (unitBall K) 1) G r ∧
      ∀ (P : K →ₐ[k] HahnSeries ℝ κ) (s : Fin 1 → HahnSeries ℝ κ)
        (h : IsAdmissibleAt (rename Fin.castSucc (map (unitBall K).subtype U₀)) P
          (Fin.snoc (α := fun _ => HahnSeries ℝ κ) (fun i => P (α i : K)) (s 0))),
        B.transport h a =
          G (HenselFun.evalPt ((P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype) s) := by
  have hcl := HenselFun.henselFun_closure κ _ (HenselFun.ballCIdeal (unitBall K) 1)
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, b, hg, hW⟩ := hA x hx
    refine ⟨fun π => g (π.comp (integerSubst α hu)), integerSubst α hu b,
      hg.comp_ringHom _ (smallInvIdeal_le_comap_integerSubst hu), fun P s h => ?_⟩
    rw [hS4 (map_rename _ _ _) B h (he h) hg hW, evalWithInv_snoc_eq_comp hu]
  | algebraMap c =>
    have hc : absVal (((algebraMap k K c : K) : HahnSeries ℝ κ)) ≤ 1 :=
      absVal_C_le_one (algebraMap k κ c)
    have hc' : algebraMap k K c ∈ unitBall K := (Valuation.mem_integer_iff _ _).2 hc
    refine ⟨fun π => π (C ⟨algebraMap k K c, hc'⟩), C ⟨algebraMap k K c, hc'⟩,
      HenselFun.isHenselFun_apply _, fun P s h => ?_⟩
    simp [HenselFun.evalPt_apply]
  | add x y _ _ hx hy =>
    obtain ⟨G₁, r₁, h₁, e₁⟩ := hx
    obtain ⟨G₂, r₂, h₂, e₂⟩ := hy
    exact ⟨_, _, hcl.add h₁ h₂, fun P s h => by rw [map_add, e₁, e₂]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨G₁, r₁, h₁, e₁⟩ := hx
    obtain ⟨G₂, r₂, h₂, e₂⟩ := hy
    exact ⟨_, _, hcl.mul h₁ h₂, fun P s h => by rw [map_mul, e₁, e₂]⟩

end

end Singularity.Charts.Letter
