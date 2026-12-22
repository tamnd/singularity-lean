/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisData
import Singularity.Charts.Proof.FormalFlowExtension
import Singularity.Charts.Proof.SeparationBlock

/-!
# The enrichment of a configuration by axis variables

Item SC14 of the proof of Statement C (Volume 10, Section 21.3). In the corank step a configuration
`X` with field `K = K₀(T)` and formal flows `α_1, …, α_m` gains one new variable `b_l` for
each formal flow: `b` is a Gauss tuple over `K(a)` whose radii are the radii of the `α_l`. An
enrichment (`Charts.Enrichment`) records `b` together with three blocks of flows of `Ω` on `K(b)`:

* the old block `g⁺_t`, which agrees with `g_t` on `K(a)^h` and fixes `b`;
* the axis block, in which the flow of `α_l` is the axis family of `α_l` at `b_l a_0`
  (`Charts.IsAxisFamily`) on a set `R_l` that holds an affine model of `K`;
* the torus block, where the flow of `l` is a torus flow for `b_l` over `K`.

The enriched configuration `X⁺ = Charts.Enrichment.toConfiguration` keeps `K₀`, `a` and `γ`.
Its elements are `(T, b)`, so its field is `K(b)`. Its flows are the three blocks, and its formal
flows are the extensions of the `α_l` to `K(b)` that fix `b`, moved along `K₀(T)(b) = K₀(T, b)`
(`Charts.FormalFlow.cast`). Its model is `A[b]` and its finite set is `Ψ ∪ {b_l}`. On `K` its
formal flows are those of `X`, they fix `b`, and they keep their radii, since `b` is a Gauss tuple
of positive radii over `K`. That `X⁺` is a configuration is `Charts.Enrichment.isConfiguration`.

## Main definitions and results

* `Charts.algebraicIndependent_finAppend`: independence of `(T, b)` over `K₀` in a tower.
* `Charts.Enrichment`: an enrichment of a configuration.
* `Charts.Enrichment.toConfiguration`: the enriched configuration `X⁺`.
* `Charts.Enrichment.radius_toConfiguration`: the formal flows of `X⁺` keep their radii.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- A tuple `T` that is algebraically independent over `K₀`, followed by a tuple `b` that is
algebraically independent over `K₀(T)`, is algebraically independent over `K₀`. -/
theorem algebraicIndependent_finAppend {K₀ : IntermediateField k Ω} {j m : ℕ}
    {T : Fin j → Ω} {b : Fin m → Ω} (hT : AlgebraicIndependent K₀ T)
    (hb : AlgebraicIndependent (adjoinTuple K₀ T) b) :
    AlgebraicIndependent K₀ (Fin.append T b) := by
  have hle : ∀ x ∈ Algebra.adjoin K₀ (Set.range T), x ∈ adjoinTuple K₀ T := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact mem_adjoinTuple K₀ T i
    | algebraMap r => exact le_adjoinTuple K₀ T r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  -- `b` stays independent over the smaller ring `K₀[T]`.
  let f : Algebra.adjoin K₀ (Set.range T) →+* adjoinTuple K₀ T :=
    { toFun := fun x => ⟨x, hle x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hb' : AlgebraicIndependent (Algebra.adjoin K₀ (Set.range T)) b :=
    AlgebraicIndependent.of_ringHom_of_comp_eq (x := b) f (RingHom.id Ω) hb
      (fun x y h => Subtype.ext (congrArg Subtype.val h :)) (RingHom.ext fun _ => rfl)
  have hs := (AlgebraicIndependent.sumElim_iff.2 ⟨hT, hb'⟩).comp
    (Sum.swap ∘ finSumFinEquiv.symm)
    (Sum.swap_leftInverse.injective.comp finSumFinEquiv.symm.injective)
  convert hs using 1
  funext x
  induction x using Fin.addCases with
  | left i => simp
  | right i => simp

/-- The extension of a formal flow to `L(a)` fixes each `a_i`, coefficient by coefficient. -/
theorem FormalFlow.seriesCoeff_extendTuple_self {L : IntermediateField k Ω} {ι : Type*}
    {a : ι → Ω} (F : FormalFlow L) (hind : AlgebraicIndependent L a) (i : ι) (e : ℕ) :
    seriesCoeff (adjoinTuple L a) (F.extendTuple hind).toAlgHom e (a i) =
      if e = 0 then a i else 0 := by
  rw [seriesCoeff, F.extendTuple_fix hind i, PowerSeries.coeff_C,
    ofAmbient_of_mem (mem_adjoinTuple L a i)]
  split_ifs <;> rfl

/-- A formal flow of a configuration that is the cast of a flow `F` fixes every element that `F`
fixes. -/
theorem Configuration.fix_of_eq_cast {Y : Configuration k κ} {L : IntermediateField k Ω}
    (h : L = Y.field) {F : FormalFlow L} {l : Fin Y.m} (hα : Y.α l = F.cast h) {x : Ω}
    (hx : F.toAlgHom (ofAmbient L x) = PowerSeries.C (ofAmbient L x)) :
    (Y.α l).toAlgHom (ofAmbient Y.field x) = PowerSeries.C (ofAmbient Y.field x) := by
  rw [hα]
  exact FormalFlow.cast_fix h F hx

/-- **An enrichment** of the configuration `X`, for the class `G`: a Gauss tuple `b` over `K(a)`
with radii the radii of the formal flows, and three blocks of flows over `(K(b), a)`. The old block
extends the flows of `X` and fixes `b`, the flow of `α_l` in the axis block is its axis family at
`b_l a_0` on `R_l`, and the flow of `l` in the torus block is a torus flow for `b_l` over `K`. -/
structure Enrichment (G : (Ω ≃+* Ω) → Prop) (X : Configuration k κ) where
  /-- The new variables `b_l`. -/
  b : Fin X.m → Ω
  gauss : IsGaussTuple (adjoinTuple X.field X.a) b fun l => (X.α l).radius
  gaussK : IsGaussTuple X.field b fun l => (X.α l).radius
  /-- The old block of flows. -/
  gOld : Fin X.q → Ω ≃+* Ω
  /-- The axis block of flows. -/
  gAx : Fin X.m → Ω ≃+* Ω
  /-- The torus block of flows. -/
  gTor : Fin X.m → Ω ≃+* Ω
  /-- The sets on which the axis block are axis families. -/
  R : Fin X.m → Subalgebra k Ω
  /-- The affine models of `K` inside the `R_l`. -/
  A : Fin X.m → Subalgebra k Ω
  old_flow : ∀ t, IsGenericFlow G (adjoinTuple X.field b) X.a (gOld t)
  old_law : ∀ t, HasGroupLaw (adjoinTuple X.field b) X.a (gOld t)
  old_eq : ∀ t, ∀ x ∈ henselization (adjoinTuple X.field X.a), gOld t x = X.g t x
  old_fix : ∀ t l, gOld t (b l) = b l
  ax_flow : ∀ l, IsGenericFlow G (adjoinTuple X.field b) X.a (gAx l)
  ax_law : ∀ l, HasGroupLaw (adjoinTuple X.field b) X.a (gAx l)
  ax_axis : ∀ (l) (hN : 0 < X.N),
    IsAxisFamily X.field (X.α l).toAlgHom (R l) (b l) X.a ⟨0, hN⟩ (gAx l)
  ax_fix : ∀ l l', gAx l (b l') = b l'
  model : ∀ l, IsAffineModelIn X.field (A l)
  model_le : ∀ l, A l ≤ R l
  /-- The sets `R_l` lie in `K`. -/
  R_le : ∀ l, (R l : Set Ω) ⊆ X.field
  tor_flow : ∀ l, IsGenericFlow G (adjoinTuple X.field b) X.a (gTor l)
  tor_law : ∀ l, HasGroupLaw (adjoinTuple X.field b) X.a (gTor l)
  tor_torus : ∀ l, IsTorusFlow X.field b l X.a (gTor l)

namespace Enrichment

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
  {X : Configuration k κ} {n : ℕ}

/-- The new variables are algebraically independent over `K`. -/
theorem algebraicIndependent (E : Enrichment G X) (hX : X.IsConfiguration G n) :
    AlgebraicIndependent X.field E.b :=
  E.gaussK.algebraicIndependent hX.radius_pos

open Classical in
/-- **The enriched configuration `X⁺`.** The field `K₀`, the tuple `a` and the constant `γ` of
`X`; the elements `(T, b)`; the flows of the old, axis and torus blocks; as formal flows the
extensions of the `α_l` to `K(b)` that fix `b`; the model `A[b]` and the set `Ψ ∪ {b_l}`. -/
def toConfiguration (E : Enrichment G X) (hind : AlgebraicIndependent X.field E.b) :
    Configuration k κ where
  K₀ := X.K₀
  j := X.j + X.m
  T := Fin.append X.T E.b
  N := X.N
  a := X.a
  q := X.q + (X.m + X.m)
  g := Fin.append E.gOld (Fin.append E.gAx E.gTor)
  m := X.m
  α l := ((X.α l).extendTuple hind).cast (adjoinTuple_adjoinTuple_append X.K₀ X.T E.b)
  γ := X.γ
  A := Algebra.adjoin k ((X.A : Set Ω) ∪ Set.range E.b)
  Ψ := X.Ψ ∪ Finset.univ.image E.b

variable (E : Enrichment G X) (hind : AlgebraicIndependent X.field E.b)

/-- The field of `X⁺` is `K(b)`. -/
theorem field_toConfiguration : (E.toConfiguration hind).field = adjoinTuple X.field E.b :=
  (adjoinTuple_adjoinTuple_append X.K₀ X.T E.b).symm

/-- The formal flows of `X⁺`, unfolded. -/
theorem α_toConfiguration (l : Fin X.m) :
    (E.toConfiguration hind).α l =
      ((X.α l).extendTuple hind).cast (adjoinTuple_adjoinTuple_append X.K₀ X.T E.b) :=
  rfl

/-- The formal flows of `X⁺`, as casts to the field of `X⁺` along `K(b) = K₀(T, b)`. -/
theorem α_toConfiguration_eq_cast (l : Fin X.m) :
    (E.toConfiguration hind).α l =
      ((X.α l).extendTuple hind).cast (field_toConfiguration E hind).symm :=
  rfl

/-- On `K`, the formal flows of `X⁺` are those of `X`. -/
theorem seriesCoeff_toConfiguration (l : Fin X.m) {f : Ω} (hf : f ∈ X.field) (e : ℕ) :
    seriesCoeff (E.toConfiguration hind).field ((E.toConfiguration hind).α l).toAlgHom e f =
      seriesCoeff X.field (X.α l).toAlgHom e f :=
  (FormalFlow.seriesCoeff_cast (adjoinTuple_adjoinTuple_append X.K₀ X.T E.b)
    ((X.α l).extendTuple hind) e f).trans ((X.α l).seriesCoeff_extendTuple hind hf e)

/-- The formal flows of `X⁺` fix the new variables. -/
theorem toConfiguration_fix (l i : Fin X.m) :
    ((E.toConfiguration hind).α l).toAlgHom (ofAmbient (E.toConfiguration hind).field (E.b i)) =
      PowerSeries.C (ofAmbient (E.toConfiguration hind).field (E.b i)) :=
  Configuration.fix_of_eq_cast (field_toConfiguration E hind).symm
    (α_toConfiguration_eq_cast E hind l) ((X.α l).extendTuple_fix hind i)

/-- The formal flows of `X⁺` have the radii of those of `X`. -/
theorem radius_toConfiguration (hX : X.IsConfiguration G n) (l : Fin X.m) :
    ((E.toConfiguration hind).α l).radius = (X.α l).radius :=
  (FormalFlow.radius_cast (adjoinTuple_adjoinTuple_append X.K₀ X.T E.b)
    ((X.α l).extendTuple hind)).trans ((X.α l).radius_extendTuple E.gaussK hX.radius_pos)

/-- A property of all three blocks of flows is a property of every flow of `X⁺`. -/
theorem forall_g {P : (Ω ≃+* Ω) → Prop} (hold : ∀ t, P (E.gOld t))
    (hax : ∀ l, P (E.gAx l)) (htor : ∀ l, P (E.gTor l)) :
    ∀ t, P ((E.toConfiguration hind).g t) := by
  have h : ∀ t : Fin (X.q + (X.m + X.m)), P (Fin.append E.gOld (Fin.append E.gAx E.gTor) t) := by
    intro t
    induction t using Fin.addCases with
    | left t => rw [Fin.append_left]; exact hold t
    | right t =>
      rw [Fin.append_right]
      induction t using Fin.addCases with
      | left l => rw [Fin.append_left]; exact hax l
      | right l => rw [Fin.append_right]; exact htor l
  exact h

end Enrichment

end

end Singularity.Charts
