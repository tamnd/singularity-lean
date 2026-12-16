/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisEnrich
import Singularity.Charts.Proof.PairSymmetry
import Singularity.Charts.Proof.PolynomialPush

/-!
# The enriched configuration is a configuration

Item SC14 of the proof of Statement C (Volume 10, Section 21.3). Let `X` be a configuration and
`X⁺` the configuration of an enrichment of `X` by the new variables `b`
(`Charts.Enrichment.toConfiguration`). This file shows that `X⁺` satisfies the hypotheses of a
configuration when `K(b)` is full, that it has polynomial models when `X` has, and that the axis
block gives axis data of `X⁺`.

## The proof

The hypotheses pass from `X` to `X⁺` field by field.

* `(T, b)` is algebraically independent over `K₀`, because `b` is independent over `K₀(T)`.
* `a` stays a Gauss tuple of radius `1` over `K(b)`, because the order of the Gauss tuple `(a, b)`
  over `K` can be swapped.
* The torus clause holds for each old variable `T_i`: the old block agrees with `X` on `K` and fixes
  `b`. It holds for each new variable `b_l` by the torus block.
* The polynomial models of the `α_l` give polynomial models of their extensions with the extra
  generators `b` (`Charts.FormalFlow.IsPolynomialModel.adjoinTuple`), since the extensions fix `b`.

The axis data of `X⁺` (`Charts.Enrichment.axisData`) are over the base field `K` with the formal
flows `α_l`: the variable of `α_l` is `b_l` and its flow is the `l`-th flow of the axis block.
Fullness of `K(b)` is a hypothesis here.

## Main results

* `Charts.Enrichment.isConfiguration`: `X⁺` is a configuration when `K(b)` is full.
* `Charts.Enrichment.hasPolynomialModels`: `X⁺` has polynomial models when `X` has.
* `Charts.Enrichment.axisData`: the axis data of `X⁺`.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- A formal flow that extends to `F` extends to a formal flow of a configuration that is the cast
of `F`. -/
theorem Configuration.extendsTo_of_eq_cast {Y : Configuration k κ} {L M : IntermediateField k Ω}
    (h : L = Y.field) {F : FormalFlow L} {l : Fin Y.m} (hα : Y.α l = F.cast h)
    {β : FormalFlow M} (hβ : β.ExtendsTo F) : β.ExtendsTo (Y.α l) := by
  rw [hα]
  exact FormalFlow.ExtendsTo.cast h hβ

/-- A formal flow of a configuration that is the cast of `F` has a polynomial model when the cast
of `F` has one. -/
theorem Configuration.hasPolynomialModel_of_eq_cast {Y : Configuration k κ}
    {L : IntermediateField k Ω} (h : L = Y.field) {F : FormalFlow L} {l : Fin Y.m}
    (hα : Y.α l = F.cast h) (hF : (F.cast h).HasPolynomialModel) :
    (Y.α l).HasPolynomialModel := by
  rw [hα]
  exact hF

namespace Enrichment

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {X : Configuration k κ}
  {n : ℕ} (E : Enrichment G X) (hind : AlgebraicIndependent X.field E.b)

/-- Each variable of `(T, b)` has a torus flow over `K₀` among the flows of `X⁺`: the old block
for `T_i`, the torus block for `b_l`. -/
theorem torus_toConfiguration (hX : X.IsConfiguration G n) :
    ∀ i, ∃ t, IsTorusFlow (E.toConfiguration hind).K₀ (E.toConfiguration hind).T i
      (E.toConfiguration hind).a ((E.toConfiguration hind).g t) := by
  have hE : ∀ f ∈ X.field, f ∈ henselization (adjoinTuple X.field X.a) := fun f hf => by
    rw [← coe_henselizationField]
    exact le_henselizationField _ (le_adjoinTuple _ _ hf)
  have hK₀ : ∀ f ∈ X.K₀, f ∈ X.field := fun f hf => le_adjoinTuple X.K₀ X.T hf
  have hT : ∀ i, X.T i ∈ X.field := mem_adjoinTuple X.K₀ X.T
  show ∀ i : Fin (X.j + X.m), ∃ t : Fin (X.q + (X.m + X.m)), IsTorusFlow X.K₀
    (Fin.append X.T E.b) i X.a (Fin.append E.gOld (Fin.append E.gAx E.gTor) t)
  intro i
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨t, ht⟩ := hX.torus i
    obtain ⟨l, hl⟩ := ht.2.1
    refine ⟨Fin.castAdd _ t, fun f hf => ?_, ⟨l, ?_⟩, fun i' hi' => ?_⟩
    · rw [Fin.append_left, E.old_eq t f (hE f (hK₀ f hf))]
      exact ht.1 f hf
    · simp only [Fin.append_left]
      rw [E.old_eq t _ (hE _ (hT i))]
      exact hl
    · rw [Fin.append_left]
      induction i' using Fin.addCases with
      | left i' =>
        rw [Fin.append_left, E.old_eq t _ (hE _ (hT i'))]
        exact ht.2.2 i' fun h => hi' (by rw [h])
      | right l' => rw [Fin.append_right]; exact E.old_fix t l'
  | right l =>
    obtain ⟨l', hl'⟩ := (E.tor_torus l).2.1
    refine ⟨Fin.natAdd _ (Fin.natAdd _ l), fun f hf => ?_, ⟨l', ?_⟩, fun i' hi' => ?_⟩
    · simp only [Fin.append_right]
      exact (E.tor_torus l).1 f (hK₀ f hf)
    · simp only [Fin.append_right]
      exact hl'
    · simp only [Fin.append_right]
      induction i' using Fin.addCases with
      | left i' => rw [Fin.append_left]; exact (E.tor_torus l).1 _ (hT i')
      | right l'' =>
        rw [Fin.append_right]
        exact (E.tor_torus l).2.2 l'' fun h => hi' (by rw [h])

/-- **`X⁺` is a configuration** when `X` is one and `K(b)` is full. -/
theorem isConfiguration (hX : X.IsConfiguration G n) (hfull : IsFull (adjoinTuple X.field E.b)) :
    (E.toConfiguration hind).IsConfiguration G n where
  fg := hX.fg
  trdeg_le := hX.trdeg_le
  lm := hX.lm
  algebraicIndependent := algebraicIndependent_finAppend hX.algebraicIndependent hind
  full := by rw [field_toConfiguration]; exact hfull
  N_pos := hX.N_pos
  gauss := by
    rw [field_toConfiguration]
    exact (hX.gauss.sumElim E.gauss).sumElim_swap.of_sumElim
  flow := fun t => by
    rw [field_toConfiguration]
    exact E.forall_g hind (P := IsGenericFlow G (adjoinTuple X.field E.b) X.a) E.old_flow
      E.ax_flow E.tor_flow t
  groupLaw := fun t => by
    rw [field_toConfiguration]
    exact E.forall_g hind (P := HasGroupLaw (adjoinTuple X.field E.b) X.a) E.old_law E.ax_law
      E.tor_law t
  torus := E.torus_toConfiguration hind hX
  radius_pos := fun l => by
    rw [radius_toConfiguration E hind hX l]
    exact hX.radius_pos l
  one_lt_γ := hX.one_lt_γ
  model := by
    rw [field_toConfiguration]
    refine isAffineModelIn_adjoinTuple hX.model fun l => ?_
    rw [E.gaussK.absVal_eq l]
    exact (X.α l).radius_lt_one.le
  Ψ_mem := by
    rw [field_toConfiguration]
    intro ψ hψ
    simp only [toConfiguration, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hψ
    rcases hψ with h | ⟨l, rfl⟩
    · exact ⟨le_adjoinTuple _ _ (hX.Ψ_mem ψ h).1, (hX.Ψ_mem ψ h).2⟩
    · refine ⟨mem_adjoinTuple _ _ l, fun h0 => (hX.radius_pos l).ne' ?_⟩
      rw [← E.gaussK.absVal_eq l, h0, map_zero]

/-- A polynomial model `(t, θ, P)` of `α_l` gives the polynomial model `(t ⊕ b, θ, P)` of its
extension to `K(b)`, which fixes `b`. -/
theorem hasPolynomialModel_toConfiguration (hpoly : X.HasPolynomialModels) (l : Fin X.m) :
    ((E.toConfiguration hind).α l).HasPolynomialModel := by
  obtain ⟨D, t, θ, P, hF⟩ := hpoly l
  refine Configuration.hasPolynomialModel_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) ⟨_, _, _, _, (hF.adjoinTuple E.gaussK
      (fun i => (X.α i).radius_lt_one.le) (F' := (X.α l).extendTuple hind)
      (fun f hf e => (X.α l).seriesCoeff_extendTuple hind hf e)
      fun j => ⟨fun e => ?_, 0, fun e he => ?_⟩).cast (field_toConfiguration E hind).symm⟩
  · rw [FormalFlow.seriesCoeff_extendTuple_self]
    split_ifs
    · exact mem_localRing_of_mem (Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ ⟨Fin.natAdd D j, Fin.append_right t E.b j⟩))
    · exact zero_mem _
  · rw [FormalFlow.seriesCoeff_extendTuple_self, if_neg he.ne']

/-- **Polynomial models of `X⁺`.** `X⁺` has polynomial models when `X` has. -/
theorem hasPolynomialModels (hpoly : X.HasPolynomialModels) :
    (E.toConfiguration hind).HasPolynomialModels :=
  fun l => E.hasPolynomialModel_toConfiguration hind hpoly l

/-- The variable `T_{j + l}` of `X⁺` is `b_l`. -/
theorem T_toConfiguration_natAdd (l : Fin (E.toConfiguration hind).m) :
    (E.toConfiguration hind).T (Fin.natAdd X.j l) = E.b l :=
  Fin.append_right X.T E.b l

/-- The flow `g_{q + l}` of `X⁺` is the `l`-th flow of the axis block. -/
theorem g_toConfiguration_natAdd_castAdd (l : Fin (E.toConfiguration hind).m) :
    (E.toConfiguration hind).g (Fin.natAdd X.q (Fin.castAdd X.m l)) = E.gAx l :=
  (Fin.append_right E.gOld (Fin.append E.gAx E.gTor) (Fin.castAdd X.m l)).trans
    (Fin.append_left E.gAx E.gTor l)

/-- The `l`-th flow of the axis block is an axis family for `α_l` at `b_l` on `R_l`. -/
theorem axis_toConfiguration (hX : X.IsConfiguration G n) (l : Fin X.m) :
    IsAxisFamily X.field (X.α l).toAlgHom (E.R l) ((E.toConfiguration hind).T (Fin.natAdd X.j l))
      (E.toConfiguration hind).a ⟨0, hX.N_pos⟩
      ((E.toConfiguration hind).g (Fin.natAdd X.q (Fin.castAdd X.m l))) := by
  have h := E.ax_axis l hX.N_pos
  rw [← T_toConfiguration_natAdd E hind l, ← g_toConfiguration_natAdd_castAdd E hind l] at h
  exact h

/-- The variable `b_l` of `α_l` in `X⁺` has norm the radius of `α_l`. -/
theorem var_norm_toConfiguration (hX : X.IsConfiguration G n) (l : Fin X.m) :
    absVal ((E.toConfiguration hind).T (Fin.natAdd X.j l)) =
      ((E.toConfiguration hind).α l).radius :=
  (congrArg absVal (T_toConfiguration_natAdd E hind l)).trans
    ((E.gaussK.absVal_eq l).trans (radius_toConfiguration E hind hX l).symm)

/-- The formal flow `α_l` of `X⁺` fixes its variable `b_l`. -/
theorem var_fix_toConfiguration (l : Fin X.m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field
        ((E.toConfiguration hind).T (Fin.natAdd X.j l))) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field
        ((E.toConfiguration hind).T (Fin.natAdd X.j l))) := by
  have h := E.toConfiguration_fix hind l l
  rw [← T_toConfiguration_natAdd E hind l] at h
  exact h

/-- **The axis data of `X⁺`**, over the base field `K` with the formal flows `α_l`: the variable
of `α_l` is `b_l`, its flow is the `l`-th flow of the axis block, and the parameter is `a_0`. -/
def axisData (hX : X.IsConfiguration G n) : (E.toConfiguration hind).AxisData where
  L := X.field
  le := by
    show X.field ≤ (E.toConfiguration hind).field
    rw [field_toConfiguration]
    exact le_adjoinTuple X.field E.b
  β := X.α
  extendsTo l := Configuration.extendsTo_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) ((X.α l).extendsTo_extendTuple hind)
  var l := Fin.natAdd X.j l
  var_injective := Fin.natAdd_injective X.m X.j
  fam l := Fin.natAdd X.q (Fin.castAdd X.m l)
  par := ⟨0, hX.N_pos⟩
  R := E.R
  A := E.A
  model := E.model
  model_le := E.model_le
  axis l := E.axis_toConfiguration hind hX l
  var_norm l := E.var_norm_toConfiguration hind hX l
  var_fix l := E.var_fix_toConfiguration hind l

end Enrichment

end

end Singularity.Charts
