/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Singularity.Scheme.StalkIdeal
import Singularity.Statements.Codim

/-!
# More flows give a larger orbit rank

Let `A` be a link frame and `θ`, `θ'` two families of flows such that every flow of `θ` is a flow of `θ'`. A closed subset that is invariant under `θ'` is invariant under `θ`, so the invariant hull `Y_z` for `θ` lies in the one for `θ'`. The orbit dimension and the orbit rank of Definition 11.1.10 of Volume 10 of the handbook can therefore only grow when flows are added, and the codimension can only drop. This is item PC.9c-1 of the plan for Statement P (issue #1432), the first step of the codimension drop in Question 11.4.6, step 3.

The codimension `codimWith A θ z = max(0, trdeg_k K - ω_θ(z))` is the codimension of Definition 11.1.10 computed with the flows `θ` in place of the chain of `A`. For the chain of `A` it is `codim A z`, the codimension of Definition 11.1.10 at `z`. The clause `CodimLEAt` measures the codimension at a point of the link by scaled expansions at its centre (`Statements/LinkCodim.lean`), and is not this quantity.

## Main definitions

* `LinkFrame.codimWith A θ z`: the codimension at `z` for the flows `θ`.

## Main results

* `LinkFrame.IsInvariantClosed.mono`: invariance under `θ'` gives invariance under `θ`.
* `LinkFrame.invariantHull_mono`: `Y_z` for `θ` lies in `Y_z` for `θ'`.
* `LinkFrame.orbitDim_mono`, `LinkFrame.orbitRank_mono`: the orbit dimension and the orbit rank grow.
* `LinkFrame.codimWith_antitone`: the codimension drops.
* `LinkFrame.codimWith_append_le_codim`, `LinkFrame.codimWith_snoc_le_codim`: appending flows to the chain of `A` does not raise the codimension.
* `LinkFrame.codimWith_snoc_le_codim_sub_one`: if a new flow raises the orbit rank at `z`, as in clause (R3), the codimension at `z` drops by one.

## Implementation notes

Dimensions are natural numbers in `Statements/Codim.lean`, with an infinite dimension counted as `0`, so the monotonicity of `orbitDim` needs the finiteness of the Krull dimension of the local rings of `X`. They are Noetherian, since `X` is of finite type over `k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- Truncating a Krull dimension to a natural number is monotone below a finite dimension. -/
theorem toNat_unbotD_le_toNat_unbotD {a b : WithBot ℕ∞} (h : a ≤ b) (hb : b < ⊤) :
    (a.unbotD 0).toNat ≤ (b.unbotD 0).toNat := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => exact absurd h (by simp)
    | coe b =>
      simp only [WithBot.unbotD_coe]
      exact ENat.toNat_le_toNat (WithBot.coe_le_coe.mp h)
        (fun hb' => by simp [hb'] at hb)

variable {A}

/-- A closed subset invariant under the flows `θ'` is invariant under the flows `θ` when every flow of `θ` is a flow of `θ'`. -/
theorem IsInvariantClosed.mono {q q' : ℕ}
    {θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField)}
    {θ' : Fin q' → (A.X.functionField →+* PowerSeries A.X.functionField)}
    (hθ : ∀ i, ∃ j, θ' j = θ i) {Y : Closeds A.X} (h : A.IsInvariantClosed θ' Y) :
    A.IsInvariantClosed θ Y := by
  refine ⟨h.1, fun y hy f hf i m hm => ?_⟩
  obtain ⟨j, hj⟩ := hθ i
  rw [← hj]
  exact h.2 y hy f hf j m hm

variable (A)

/-- The invariant hull `Y_z` for the flows `θ` lies in the hull for `θ'` when every flow of `θ` is a flow of `θ'`. -/
theorem invariantHull_mono {q q' : ℕ}
    {θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField)}
    {θ' : Fin q' → (A.X.functionField →+* PowerSeries A.X.functionField)}
    (hθ : ∀ i, ∃ j, θ' j = θ i) (z : A.X) :
    A.invariantHull θ z ≤ A.invariantHull θ' z :=
  sInf_le_sInf fun _ hY => ⟨hY.1.mono hθ, hY.2⟩

/-- The orbit dimension `o(z) = dim 𝒪_{Y_z,z}` grows when flows are added. -/
theorem orbitDim_mono {q q' : ℕ}
    {θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField)}
    {θ' : Fin q' → (A.X.functionField →+* PowerSeries A.X.functionField)}
    (hθ : ∀ i, ∃ j, θ' j = θ i) (z : A.X) :
    A.orbitDim θ z ≤ A.orbitDim θ' z := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  set R := A.X.presheaf.stalk z
  set I := stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (A.invariantHull θ z)) z
  set I' := stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (A.invariantHull θ' z)) z
  have hle : I' ≤ I := stalkIdeal_mono
    (Scheme.IdealSheafData.vanishingIdeal_antimono (A.invariantHull_mono hθ z)) z
  have h₁ : ringKrullDim (R ⧸ I) ≤ ringKrullDim (R ⧸ I') :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
  have h₂ : ringKrullDim (R ⧸ I') < ⊤ :=
    (ringKrullDim_le_of_surjective (Ideal.Quotient.mk I') Ideal.Quotient.mk_surjective).trans_lt
      ringKrullDim_lt_top
  exact toNat_unbotD_le_toNat_unbotD h₁ h₂

/-- The orbit rank `ω(z) = dim {z}‾ + o(z) + b(z)` grows when flows are added. -/
theorem orbitRank_mono {q q' : ℕ}
    {θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField)}
    {θ' : Fin q' → (A.X.functionField →+* PowerSeries A.X.functionField)}
    (hθ : ∀ i, ∃ j, θ' j = θ i) (z : A.X) :
    A.orbitRank θ z ≤ A.orbitRank θ' z := by
  unfold orbitRank
  have := A.orbitDim_mono hθ z
  omega

/-- The codimension `max(0, trdeg_k K - ω_θ(z))` of Definition 11.1.10 for the flows `θ` in place of the chain of `A`. -/
noncomputable def codimWith {q : ℕ}
    (θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField)) (z : A.X) : ℕ :=
  letI := A.algebraFunctionField
  (Algebra.trdeg k A.X.functionField).toNat - A.orbitRank θ z

/-- For the chain of `A`, `codimWith` is the codimension of `A`. -/
@[simp]
theorem codimWith_flow (z : A.X) : A.codimWith A.flow z = A.codim z :=
  rfl

/-- The codimension drops when flows are added. -/
theorem codimWith_antitone {q q' : ℕ}
    {θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField)}
    {θ' : Fin q' → (A.X.functionField →+* PowerSeries A.X.functionField)}
    (hθ : ∀ i, ∃ j, θ' j = θ i) (z : A.X) :
    A.codimWith θ' z ≤ A.codimWith θ z :=
  Nat.sub_le_sub_left (A.orbitRank_mono hθ z) _

/-- Appending flows to the chain of `A` does not raise the codimension. -/
theorem codimWith_append_le_codim {r : ℕ}
    (θ : Fin r → (A.X.functionField →+* PowerSeries A.X.functionField)) (z : A.X) :
    A.codimWith (Fin.append A.flow θ) z ≤ A.codim z :=
  A.codimWith_antitone (fun i => ⟨Fin.castAdd r i, Fin.append_left _ _ i⟩) z

/-- Adding one flow to the chain of `A` does not raise the codimension. -/
theorem codimWith_snoc_le_codim (θ : A.X.functionField →+* PowerSeries A.X.functionField)
    (z : A.X) : A.codimWith (Fin.snoc (α := fun _ => _) A.flow θ) z ≤ A.codim z :=
  A.codimWith_antitone (fun i => ⟨Fin.castSucc i, Fin.snoc_castSucc (α := fun _ => _) _ _ _⟩) z

/-- If a new flow `θ` raises the orbit rank at `z`, as clause (R3) asks, then the codimension at `z` for the chain extended by `θ` is at most the codimension of `A` at `z` minus one. -/
theorem codimWith_snoc_le_codim_sub_one (θ : A.X.functionField →+* PowerSeries A.X.functionField)
    {z : A.X} (h : A.orbitRank A.flow z < A.orbitRank (Fin.snoc (α := fun _ => _) A.flow θ) z) :
    A.codimWith (Fin.snoc (α := fun _ => _) A.flow θ) z ≤ A.codim z - 1 := by
  unfold codimWith codim
  omega

end LinkFrame

end Singularity
