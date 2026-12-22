/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Equivariant.Compose
import Singularity.Charts.Letter.Equivariant.Constants
import Singularity.Charts.Letter.Equivariant.FlowClauses
import Singularity.Charts.Letter.Equivariant.NearLipschitz
import Singularity.Charts.Letter.Equivariant.Points
import Singularity.Charts.Letter.Equivariant.Realise
import Singularity.Charts.Letter.Flow.OneParameter
import Singularity.Charts.Letter.FlowLetter
import Singularity.Charts.Letter.Lipschitz.Fold
import Singularity.Charts.Letter.Spec.Specialization
import Singularity.Charts.Letter.System.Families

/-!
# The equivariant flow letter from the specialization

Block B3.5b of round R1 of Statement C (issue #1435). Given the specialization of a shape word at
a semi-invariant and the Henselian generation of the Gauss family of an isometric family, this
file builds the equivariant flow letter. The Gauss families of the `FF t` give an attached move
system on the classes of points; the additive action data give an additive family; the flow of
value words at the constants `k(ω)` is realised at each constant by a pair of inverse letters,
which fold into `Θ` and `Θi`. The clauses of the flow on classes then give the clauses of `Θ` on
points.

## Main results

* `existsEquivariantFlowLetter_of`: the specialization and the Henselian generation give
  `ExistsEquivariantFlowLetter`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Cardinal

universe u

namespace Singularity.Charts.Letter

/-- **EQ6.1.** The equivariant flow letter, from the specialization of a shape word at a
semi-invariant and the Henselian generation of the Gauss family of every isometric family. The
attached system of the Gauss families of the `FF t` is connected nilpotent with composable moves,
and the additive action data give an additive family at `(t₀, j₀)`. The flow of value words at
constants in `k(ω)` is realised at each constant by a pair of inverse letters fixing the
semi-invariants fixed by `FF t₀`; the letters fold into `Θ` and `Θi`, whose classes move by the
flow at the residues of the parameters, and the clauses of the flow give the clauses on points. -/
theorem existsEquivariantFlowLetter_of (h4b : SpecWordAtSemiInvariant.{u, 0})
    (hHens : ∀ (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
      (K : IntermediateField k (HahnSeries ℝ κ)) (N : ℕ) (a : Fin N → HahnSeries ℝ κ)
      (Φ : Bridge.IsometricFamily K a) (ha : IsGaussTuple K a 1),
        (Φ.toGaussFamily ha).IsHenselianGenerated) :
    ExistsEquivariantFlowLetter.{u} := by
  intro k κ p _ _ _ _ _ _ _ h0 h1 K hK N a ha n FF hFF t₀ j₀ D ω hω hωF hω₀
  have hL : IsLarge k κ := isLarge_model h0 h1
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  have : Algebra.EssFiniteType k K := IntermediateField.essFiniteType_iff.2 hK.1
  obtain ⟨m, hm⟩ := lt_aleph0.1 (Monomialization.trdeg_lt_aleph0_of_fg hK.1)
  obtain ⟨S, hS, hSN⟩ := existsSystemOfFamilies k κ p h0 h1 K m hm.le (Fin n) N _
    fun t => (FF t).toGaussFamily ha
  have hP₀ : IsPt (K.val : K →ₐ[k] HahnSeries ℝ κ) := fun _ => rfl
  have : Nonempty (PointClassOver K) := ⟨mkPointClassOver ⟨K.val, hP₀⟩⟩
  have hinf := not_isRkFinite_matroid (k := k) (κ := κ) h0
  obtain ⟨R⟩ := nonemptyRhoOfAdditive k κ _ _ _ (Fin n) N m S hinf t₀ j₀
    (D.movePreservesIndex hL hK.1 ha hS) (D.mv_mv_eq_mv hL hK.1 ha hS)
    (D.exists_mv_ne hL hK.1 ha hS)
  have hfixT : ∀ f : K, (FF t₀).g f = f →
      ((FF t₀).toGaussFamily ha).Φ (((FF t₀).toGaussFamily ha).ι f) =
        ((FF t₀).toGaussFamily ha).ι f :=
    fun f hf => Subtype.ext hf
  let ι : ∀ y : PointClassOver K, RatFunc k →+* S.defField (S.grade y) :=
    fun y => (ratFuncToDefField hω hS y).toRingHom
  have hι : Words.ConstantsCompatible S ι := constantsCompatible_ratFuncToDefField hω hS
  obtain ⟨M, sh, u, h, hE, e, α, ΘY, hX, he, hflow, hconj⟩ :=
    existsOneParameterFlowOfWords k κ _ _ _ (Fin n) p N m S (RatFunc k) ι hι hinf
      (fun t => hS.movesCompose_of_isGroupLaw hL hK.1 ha (hFF t)) hSN t₀ j₀ R
      (fun M _ u h => WordAtAdjoinConstantsPointwise (fun t => (FF t).toGaussFamily ha) t₀ S M
        u h ω)
      fun M sh hbal hgood => h4b k κ p h0 h1 K (exists_absVal_lt_one_of_isFunctionFieldIn hK)
        (Fin n) N m _ _ S hS (fun t => hHens k κ K N a (FF t) ha) t₀ j₀ R D.ℓ D.ℓi D.gr
        (D.gr.of_isInverseAction D.inv) (D.realisedBy hL hK.1 ha) M sh hbal hgood ω
        (isSemiInvariant_of_mulByParameterField ha FF hωF) (hfixT ω hω₀)
  -- The constants of `α` read at a point are the flow constants at its class.
  have hcz : ∀ P (hP : IsPt P) j, (fun i => (P (ratFuncEval hω (α j i))).coeff 0) =
      Words.flowConstants S ι α (mkPointClassOver ⟨P, hP⟩) j :=
    fun P hP j => funext fun i => coeff_zero_ratFuncEval hω hS ⟨P, hP⟩ (α j i)
  have hlet := fun j => hX (fun i => ratFuncEval hω (α j i))
    (fun i => ratFuncEval_mem_adjoin hω (α j i)) (fun i => absVal_ratFuncEval_le_one hω (α j i))
    fun P hP => by
      have hne := hflow.ne_zero (mkPointClassOver ⟨P, hP⟩) j
      rwa [← hcz P hP j] at hne
  choose ℓ ℓi hgr hgri hinv hmv hfx using hlet
  obtain ⟨Θ, Θi, hΘ, hΘi, hinvΘ, hfold⟩ :=
    exists_fold_of_isInverseAction K e ℓ ℓi fun j => ⟨hgr j, hgri j, hinv j⟩
  have hcls : ∀ P (hP : IsPt P) s (hs : ∀ i, absVal (s i) ≤ 1),
      mkPointClassOver ⟨Θ.act P s, Θ.isPt_act hP hs⟩ =
        ΘY (residue ∘ s) (mkPointClassOver ⟨P, hP⟩) :=
    fun P hP s hs => mkPointClassOver_act_of_fold hE hι hflow ℓ
      (fun P s hP hs => (hfold P s hP hs).1)
      (fun j P hP s hs => by rw [← hcz P hP j]; exact hmv j P hP s hs) hP hs
  refine ⟨e, Θ, Θi, he, hΘ, hΘi, hinvΘ, Θ.isAutEquivariant, Θi.isAutEquivariant,
    Θ.isNearLipschitz, Θi.isNearLipschitz, isNearAdditive_of_flow hcls hflow.map_add,
    exists_not_isNear_act_of_flow hcls hflow.exists_ne,
    fun t ht => commutesWithMovesUpToNear_of_flow hcls hL hK.1 ha hS hflow ht, ?_, ?_⟩
  · -- Each letter fixes `f` at every point, so both folds do.
    intro f hf hf₀ P s hP hs
    have hs1 : ∀ j, ∀ i, absVal (![s j] i) ≤ 1 := fun j i => by
      rw [Matrix.cons_val_fin_one]
      exact hs j
    have h1 := fun j Q (hQ : IsPt Q) => hfx j f (isSemiInvariant_of_mulByParameterField ha FF hf)
      (hfixT f hf₀) Q hQ ![s j] (hs1 j)
    have hr : ∀ l : List (Fin e), IsPt (l.foldr (fun i Q => (ℓ i).act Q ![s i]) P) ∧
        (l.foldr (fun i Q => (ℓ i).act Q ![s i]) P) f = P f := by
      intro l
      induction l with
      | nil => exact ⟨hP, rfl⟩
      | cons j l ih => exact ⟨(ℓ j).isPt_act ih.1 (hs1 j), (h1 j _ ih.1).1.trans ih.2⟩
    have hl : ∀ (l : List (Fin e)) Q, IsPt Q → Q f = P f →
        (l.foldl (fun Q i => (ℓi i).act Q ![s i]) Q) f = P f := by
      intro l
      induction l with
      | nil => exact fun Q _ hQf => hQf
      | cons j l ih =>
        exact fun Q hQ hQf => ih _ ((ℓi j).isPt_act hQ (hs1 j)) ((h1 j Q hQ).2.trans hQf)
    rw [(hfold P s hP hs).1, (hfold P s hP hs).2]
    exact ⟨(hr _).2, hl _ P hP rfl⟩
  · -- A common degree bound for the moves of all `FF t`.
    choose D₀ hD₀ using fun t => conjugatesMovesOnZeroLocus_of_flow hcls p hL hK.1 ha hS hconj t
    exact ⟨Finset.univ.sup D₀, fun t => hD₀ t _ (Finset.le_sup (Finset.mem_univ t))⟩

end Singularity.Charts.Letter
