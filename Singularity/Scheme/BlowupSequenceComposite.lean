/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.BlowupCompositeBlowup

/-!
# Corollary 6.1.8: a sequence of blowups is one blowup

Corollary 6.1.8 of Volume 10 of the handbook. Let `X` be a Noetherian scheme, `S` a subset of `X` and `X_r ⟶ ⋯ ⟶ X_0 = X` a sequence of blowups `X_{i+1} = Bl_{J_i} X_i` such that the image of `V(J_i)` in `X` lies in `S` for every `i`. Then there is an ideal sheaf `K` on `X` with `V(K) ⊆ S` such that `X_r ⟶ X` is the blowup of `X` along `K`.

A blowup is `Singularity.IsBlowup`, the blowup characterized by its universal property, so the statement "`X_r ≅ Bl_K X` over `X`" is `IsBlowup π K` for the composite `π : X_r ⟶ X`.

## The proof

The book argues by induction on `r` and splits off the first blowup `X_1 ⟶ X`. Here the induction splits off the last blowup, which needs Proposition 6.1.7 only over `X` itself. If `π : Y ⟶ X` is the blowup along `K` with `V(K) ⊆ S` and `q : Z ⟶ Y` is the blowup along `J` with `π(V(J)) ⊆ S`, Proposition 6.1.7(2) (`Singularity.IsBlowup.exists_isBlowup_comp`) shows that `q ≫ π` is the blowup along `K K_d` for large `d`, with `V(K K_d) ⊆ V(K) ∪ π(V(J)) ⊆ S`. The empty sequence is the blowup along the unit ideal (`Singularity.isBlowup_id_top`), whose support is empty; so `r = 0` is allowed. The set `S` need not be closed.

## Main results

* `Singularity.IsBlowupSequenceIn`: `π : Y ⟶ X` is a composite of finitely many blowups whose centers have image in `S`.
* `Singularity.IsBlowupSequenceIn.exists_isBlowup`: Corollary 6.1.8.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- `π : Y ⟶ X` is the composite of a sequence of blowups `Y = X_r ⟶ ⋯ ⟶ X_0 = X` with `X_{i+1}` the blowup of `X_i` along an ideal sheaf `J_i` whose support has image in `S` (Corollary 6.1.8 of Volume 10).

* `refl`: the empty sequence.
* `blowup`: one more blowup `q : Z ⟶ Y` along `J`, with `π(V(J)) ⊆ S`. -/
inductive IsBlowupSequenceIn {X : Scheme.{u}} (S : Set X) : {Y : Scheme.{u}} → (Y ⟶ X) → Prop
  | refl : IsBlowupSequenceIn S (𝟙 X)
  | blowup {Y Z : Scheme.{u}} {π : Y ⟶ X} (h : IsBlowupSequenceIn S π) (J : Y.IdealSheafData)
      (hJ : π '' (J.support : Set Y) ⊆ S) (q : Z ⟶ Y) (hq : IsBlowup q J) :
      IsBlowupSequenceIn S (q ≫ π)

/-- **Corollary 6.1.8 of Volume 10.** Let `X` be a Noetherian scheme and `π : Y ⟶ X` the composite of a sequence of blowups whose centers have image in `S`. Then `π` is the blowup of `X` along one ideal sheaf `K` with `V(K) ⊆ S`. -/
theorem IsBlowupSequenceIn.exists_isBlowup {X : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] {S : Set X} {Y : Scheme.{u}} {π : Y ⟶ X} (h : IsBlowupSequenceIn S π) :
    ∃ K : X.IdealSheafData, (K.support : Set X) ⊆ S ∧ IsBlowup π K := by
  induction h with
  | refl => exact ⟨⊤, by simp [Scheme.IdealSheafData.support_top], isBlowup_id_top⟩
  | blowup _ J hJ _ hq ih =>
    obtain ⟨K, hKS, hK⟩ := ih
    obtain ⟨d₀, hd₀⟩ := hK.exists_isBlowup_comp J
    exact ⟨_, (hd₀ d₀ le_rfl).2.trans (Set.union_subset hKS hJ), (hd₀ d₀ le_rfl).1 hq⟩

end Singularity
