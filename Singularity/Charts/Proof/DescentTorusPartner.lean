/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussFlow
import Singularity.Charts.Proof.DescentChart
import Singularity.Charts.Proof.DescentGaussQb
import Singularity.Charts.Proof.PushHenselValues
import Singularity.Charts.Proof.PushLM

/-!
# Torus moves along `(u, b)` with a prescribed pattern

The torus action on descent points multiplies each entry of the later variables `(u, b)` either
by `1` or by `1 + a_l`, following a pattern. This file shows that every such pattern is realised
by a torus move over the image `Q(K)` of a push.

* `Charts.Descent.LaterGauss.exists_isTorusMove_pattern`: on a descent push with later Gauss
  variables, for every pattern `Fin (m + 1) → Option (Fin N)` there is a torus move over `Q(K)`
  along `(u, b)` that sends the entry `ub i` to `ub i` times `1`, when the pattern gives `none`,
  or times `1 + a_l`, when it gives `some l`.

## The proof

Put `F = Q(K)`. It has transcendence degree at most `ℵ₀` since `Q` is a `k`-embedding of `K`,
and `a` is Gauss of radius `1` over it, since `a` is Gauss of radius `1` over `Q(K(u))`. Over
`F(a)` the entry `u` is Gauss of radius `r`, as it is over the henselization of `F(a)`, and `b`
is Gauss of radii `rb` over `F(a)(u)`, a subfield of the field over which the later variables
are Gauss. By the tower property `(u, b)` is a Gauss tuple of positive radii over `F(a)`. The
identity is a generic flow over `(F, a)` for the class of isometric automorphisms, and the
extension of generic flows along a Gauss tuple, with the multipliers of the pattern (which lie
in `F(a)` and have absolute value `1`), gives the move. It fixes `F(a)^h`, so it fixes `F`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  {R : TowerData p K a FF ℓA}

namespace LaterGauss

variable {P : PushView R} (G : LaterGauss P)

/-- **Torus moves with a pattern.** On a descent push with later Gauss variables `(u, b)`, for
every pattern there is a torus move over `Q(K)` along `(u, b)` that multiplies `ub i` by `1`
where the pattern is `none` and by `1 + a_l` where it is `some l`. -/
theorem exists_isTorusMove_pattern (hk : IsLarge k κ)
    (hK : Algebra.trdeg k K ≤ Cardinal.aleph0) (hP : P.IsDescentPush)
    (ha : IsGaussTuple K a fun _ => 1) (hG : G.IsLater) (pat : Fin (G.m + 1) → Option (Fin N)) :
    ∃ g₁, IsTorusMove P.field G.ub a g₁ ∧
      ∀ i, g₁ (G.ub i) = G.ub i * (pat i).elim 1 fun l => 1 + a l := by
  classical
  have hcore := hP.toIsPush.isPushCoreView
  have hQ : adjoinTuple P.field ![P.u] ≤ P.Q.fieldRange := hcore.fieldRange_Q.ge
  have hFQ : P.field ≤ P.Q.fieldRange := (le_adjoinTuple _ _).trans hQ
  have hF : Algebra.trdeg k P.field ≤ Cardinal.aleph0 := (trdeg_fieldRange P.QK).trans_le hK
  have haF : IsGaussTuple P.field a fun _ => 1 := (hcore.isGaussTuple_a_fieldRange_Q ha).mono hFQ
  -- `u` and then `b` over `Q(K)(a)`
  have hu : IsGaussTuple (adjoinTuple P.field a) ![P.u] fun _ => P.r :=
    (hcore.isGaussTuple_u_henselization ha).mono (le_henselizationField _)
  set M := adjoinTuple (adjoinTuple K a) P.tuple
  have hFa : adjoinTuple P.field a ≤ M ⊔ P.Q.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun y hy => (le_sup_right : P.Q.fieldRange ≤ M ⊔ P.Q.fieldRange) (hFQ hy))
      (Set.range_subset_iff.2 fun i => (le_sup_left : M ≤ M ⊔ P.Q.fieldRange)
        (le_adjoinTuple _ _ (mem_adjoinTuple K a i))))
  have hFau : adjoinTuple (adjoinTuple P.field a) ![P.u] ≤ M ⊔ P.Q.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun y hy => hFa hy)
      (Set.range_subset_iff.2 fun i => (le_sup_right : P.Q.fieldRange ≤ M ⊔ P.Q.fieldRange)
        (hQ (mem_adjoinTuple _ ![P.u] i))))
  -- `(u, b)` over `Q(K)(a)`, indexed as `ub`
  let f : Fin (G.m + 1) → Fin 1 ⊕ Fin G.m := Fin.cons (α := fun _ => Fin 1 ⊕ Fin G.m) (.inl 0) .inr
  have hf : Function.Injective f := Fin.cons_injective_iff.2 ⟨by simp, Sum.inr_injective⟩
  have hub := (hu.sumElim (hG.gauss.mono hFau)).comp hf
  have hfub : Sum.elim ![P.u] G.b ∘ f = G.ub := funext fun i => by
    cases i using Fin.cases <;> simp [f, ub_zero, ub_succ]
  rw [hfub] at hub
  have hc : ∀ i, 0 < (Sum.elim (fun _ => P.r) G.rb ∘ f) i := fun i => by
    cases i using Fin.cases with
    | zero => simpa [f] using hP.r_pos
    | succ j => simpa [f] using (hG.rb_mem j).1
  -- the multipliers of the pattern
  have hA : ∀ x ∈ adjoinTuple P.field a, x ∈ henselization (adjoinTuple P.field a) :=
    fun x hx => by
      rw [← coe_henselizationField]
      exact le_henselizationField _ hx
  have h1 : ∀ l, absVal (1 + a l) = 1 := fun l => by
    have h := (haF.mul_add (ε := 1) (e := 1) (fun _ => by simp) fun _ => by simp).absVal_eq l
    simpa [add_comm] using h
  have hid : IsGenericFlow IsIsometric P.field a (RingEquiv.refl _) :=
    ⟨fun _ => rfl, fun _ => rfl, by simp⟩
  obtain ⟨-, g, hg, hgF, hgb⟩ := hid.exists_extend hk hF (fun _ h => h)
    (fun _ _ hg hτ _ x => (hg _).trans (hτ x)) haF hc hub
    (ε := fun i => (pat i).elim 1 fun l => 1 + a l)
    (fun i => by
      show (pat i).elim 1 (fun l => 1 + a l) ∈ _
      cases pat i with
      | none => exact hA _ (one_mem _)
      | some l => exact hA _ (add_mem (one_mem _) (mem_adjoinTuple _ a l)))
    fun i => by
      show absVal ((pat i).elim 1 fun l => 1 + a l) = 1
      cases pat i with
      | none => exact map_one _
      | some l => exact h1 l
  have hgub : ∀ i, g (G.ub i) = G.ub i * (pat i).elim 1 fun l => 1 + a l :=
    fun i => (hgb i).trans (mul_comm _ _)
  refine ⟨g, ⟨hg.1, hg.2.1, fun x hx => hgF x (hA x (le_adjoinTuple _ a hx)), fun i => ?_⟩, hgub⟩
  rw [hgub i]
  cases pat i with
  | none => exact Or.inl (mul_one _)
  | some l => exact Or.inr ⟨l, rfl⟩

end LaterGauss

end Descent

end

end Singularity.Charts
