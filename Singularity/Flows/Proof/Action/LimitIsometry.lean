/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.StabiliseDefs
import Singularity.Flows.Proof.Large.Realize
import Singularity.Flows.Proof.Large.Ultra

/-!
# The limit isometry along an ultrafilter

Item F38L of the plan for Statement F (issue #1434) proves the first large field step of the uniform stabilisation, `Singularity.Arc.ExistsLimitIsometry k p`, stated in `Action/StabiliseDefs.lean`.

Let `H n` be isometric `k`-automorphisms of the large valued field `(P, w)` fixing `F`, and `U` an ultrafilter on `ℕ`. The sequences bounded along `U` modulo those tending to `0` along `U` form an algebraically closed valued field `(Q, μ)` containing `P` (`Singularity.LargeField.Ultra.Q`), and `x ↦ (H n x)_n` is an isometric `k`-embedding `σ₀ : P → Q` that is the identity on `F` (`Singularity.LargeField.Ultra.seqHom`). By construction `|H_n(x) - y| → μ(σ₀ x - y)` along `U`. Let `M = F(a)`, of countable transcendence degree. Inside `Q`, the inverse of the inclusion `P → Q` is an isometric embedding of `M`, and it extends to an isometric embedding `τ` of a field containing `σ₀(M)` (`Singularity.LargeField.exists_realize`). Then `τ ∘ σ₀` is an isometric `k`-embedding of `M` into `P` fixing `F`, and Theorem 5.2.5 (`Singularity.LargeField.exists_algEquiv_extends`) extends it to an isometric automorphism `h`. Since `τ` is isometric and is the identity on `P ∩ M`, `|h(a_j) - a_j| = μ(σ₀(a_j) - a_j)`, the limit of `|H_n(a_j) - a_j|`.

## Main results

* `Singularity.Arc.existsLimitIsometry`: the limit isometry along an ultrafilter.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal Filter Topology

universe u

namespace Singularity

namespace Arc

open Hull LargeField LargeField.Ultra

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

/-- **The limit isometry.** Part 4 of item F38 of the plan for Statement F: along any ultrafilter, isometric automorphisms of a large valued field fixing a field of countable transcendence degree have a limit isometry. -/
theorem existsLimitIsometry : ExistsLimitIsometry k p := by
  intro P _ _ _ w hP F hF a H hH U
  have := hP.isAlgClosed
  let H' : ℕ → P →+* P := fun n => (H n : P →+* P)
  have hH' : ∀ n x, w (H' n x) = w x := fun n x => (hH n).1 x
  let σ0 : P →ₐ[k] Q w U :=
    { seqHom U H' hH' with
      commutes' := fun c => by
        show Ideal.Quotient.mk _ (seqLift U H' hH' (algebraMap k P c)) =
          Ideal.Quotient.mk _ (algebraMap k (bdd w U) c)
        exact congrArg _ (Subtype.ext (funext fun n => (H n).commutes c)) }
  have hσ0 : ∀ x, σ0 x = seqHom U H' hH' x := fun _ => rfl
  let ι : P →ₐ[k] Q w U := IsScalarTower.toAlgHom k P (Q w U)
  have hσ0F : ∀ x ∈ F, σ0 x = ι x := fun x hx => by
    show Ideal.Quotient.mk _ (seqLift U H' hH' x) = Ideal.Quotient.mk _ (algebraMap P (bdd w U) x)
    exact congrArg _ (Subtype.ext (funext fun n => (hH n).2 x hx))
  -- The field `M = F(a)` and its copy inside `Q`.
  set M0 := (IntermediateField.adjoin F (Set.range a)).restrictScalars k
  have hFM0 : F ≤ M0 := fun x hx => (IntermediateField.adjoin F _).algebraMap_mem ⟨x, hx⟩
  have haM0 : ∀ j, a j ∈ M0 := fun j => IntermediateField.subset_adjoin F _ ⟨j, rfl⟩
  have hM0 : Algebra.trdeg k M0 ≤ ℵ₀ :=
    (trdeg_le_add_of_le_adjoin hFM0 (fun y hy => IntermediateField.subset_adjoin F _ hy)
      fun y hy => hy).trans
      (add_le_aleph0.2 ⟨hF, le_aleph0_iff_set_countable.2 (Set.countable_range _)⟩)
  set M := M0.map ι
  have hM : Algebra.trdeg k M ≤ ℵ₀ := by
    rw [← (IntermediateField.equivMap M0 ι).trdeg_eq]
    exact hM0
  let σM : M →ₐ[k] P := M0.val.comp (IntermediateField.equivMap M0 ι).symm.toAlgHom
  have hσM0 : ∀ y : M0, σM (IntermediateField.equivMap M0 ι y) = y := fun y =>
    congrArg Subtype.val ((IntermediateField.equivMap M0 ι).symm_apply_apply y)
  have hσM : ∀ x, w (σM x) = mu w U x := fun x => by
    obtain ⟨y, rfl⟩ := (IntermediateField.equivMap M0 ι).surjective x
    rw [hσM0]
    exact (mu_algebraMap w U (y : P)).symm
  -- Realize the images of the `a j` inside `P`.
  obtain ⟨T, hMT, τ, hsT, hτ, hτM⟩ :=
    exists_realize (mu w U) hP M hM σM hσM fun j => σ0 (a j)
  have hτι : ∀ (q : Q w U) (hq : q ∈ T) (y : M0), q = ι y → τ ⟨q, hq⟩ = y := by
    rintro q hq y rfl
    exact (hτM (IntermediateField.equivMap M0 ι y)).trans (hσM0 y)
  have hιT : ∀ y : M0, ι y ∈ T := fun y => hMT (IntermediateField.equivMap M0 ι y).2
  have hmem : ∀ x ∈ M0, σ0 x ∈ T := by
    have hle : M0 ≤ T.comap σ0 := by
      show (IntermediateField.adjoin F (Set.range a)).restrictScalars k ≤ T.comap σ0
      rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
      rintro x (hx | ⟨j, rfl⟩)
      · show σ0 x ∈ T
        rw [hσ0F x hx]
        exact hιT ⟨x, hFM0 hx⟩
      · exact hsT j
    exact fun x hx => hle hx
  -- The isometric embedding `τ ∘ σ₀` of `M` into `P`, and its extension.
  let ρ : M0 →ₐ[k] T :=
    { toFun := fun x => ⟨σ0 x, hmem x x.2⟩
      map_one' := Subtype.ext (σ0.map_one)
      map_mul' := fun x y => Subtype.ext (σ0.map_mul x y)
      map_zero' := Subtype.ext σ0.map_zero
      map_add' := fun x y => Subtype.ext (σ0.map_add x y)
      commutes' := fun c => Subtype.ext (σ0.commutes c) }
  have hσ : ∀ x : M0, w (τ.comp ρ x) = w x := fun x =>
    (hτ _).trans (mu_seqHom U H' hH' x)
  obtain ⟨g, hg, hgσ⟩ := exists_algEquiv_extends hP p hM0 (τ.comp ρ) hσ
  refine ⟨g, ⟨hg, fun x hx => ?_⟩, fun j => ?_⟩
  · exact (hgσ ⟨x, hFM0 hx⟩).trans (hτι _ _ ⟨x, hFM0 hx⟩ (hσ0F x hx))
  · have h1 : Tendsto (fun n => w (H n (a j) - a j)) U (𝓝 (mu w U (σ0 (a j) - ι (a j)))) :=
      tendsto_seqHom_sub U H' hH' (a j) (a j)
    have e1 : g (a j) = τ ⟨σ0 (a j), hmem _ (haM0 j)⟩ := hgσ ⟨a j, haM0 j⟩
    have e2 : τ ⟨ι (a j), hιT ⟨a j, haM0 j⟩⟩ = a j := hτι _ _ ⟨a j, haM0 j⟩ rfl
    have e3 : w (g (a j) - a j) = mu w U (σ0 (a j) - ι (a j)) := by
      calc w (g (a j) - a j)
          = w (τ ⟨σ0 (a j), hmem _ (haM0 j)⟩ - τ ⟨ι (a j), hιT ⟨a j, haM0 j⟩⟩) := by
            rw [e1, e2]
        _ = w (τ (⟨σ0 (a j), hmem _ (haM0 j)⟩ - ⟨ι (a j), hιT ⟨a j, haM0 j⟩⟩)) := by
            rw [map_sub τ]
        _ = mu w U (σ0 (a j) - ι (a j)) := hτ _
    rw [e3]
    exact h1

end Arc

end Singularity
