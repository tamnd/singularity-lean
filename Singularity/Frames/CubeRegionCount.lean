/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeInvariants
import Singularity.Frames.CubeRegionFrame

/-!
# The torus and the transcendence degree of the cube region frame

This file is part of item PC.9 of Statement P on issue #1432. The characters `ℤ^(r + |S|)` of the cube frame `A_S` split as the characters `ℤ^r` of `A`, in the first block, and the coordinates `ℤ^S`, in the second block in the order of `S`. The transcendence degree of the function field of the cube region frame over `k` is at most `trdeg_k K + |S|`.

## The proof

The identification of the characters of `A_S` sends `(ℓ, a)` to the concatenation of `ℓ` and `a`, which is `ℓ` extended by zero along the first block plus `a` extended by zero along the second. For the count, `trdeg_k K = n + j` for every link frame (Lemma 11.1.2(4)), `n` and `j` do not change under normalized blowups and restrictions to torus stable open sets, and `n(A_S) = n(A)`, `j(A_S) = j(A) + |S|` (Proposition 11.2.3(1)).

## Main results

* `LinkFrame.cubeFrame_weightEquiv_symm`: the identification of the characters of the cube frame, split along the two blocks.
* `LinkFrame.exists_cubeFrame_weightEquiv_symm`: the same with disjoint embeddings of the two blocks.
* `LinkFrame.CubeFrame.trdeg_regionFrame_le`: `trdeg_k K(region frame) ≤ trdeg_k K + |S|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) (S : Finset Patching.Var)

/-- The coordinates of `ℤ^S` among the characters `ℤ^(r + |S|)` of the cube frame: the second block, in the order of `S`. -/
noncomputable def cubeCoordEmb : S ↪ Fin (A.rank + S.card) :=
  S.equivFin.toEmbedding.trans (Fin.natAddEmb A.rank)

/-- The two blocks of the characters of the cube frame are disjoint. -/
theorem disjoint_range_cubeCoordEmb :
    Disjoint (Set.range (Fin.castAddEmb S.card : Fin A.rank ↪ Fin (A.rank + S.card)))
      (Set.range (A.cubeCoordEmb S)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨i, rfl⟩ ⟨v, hv⟩
  have h : (i : ℕ) = A.rank + (S.equivFin v : ℕ) := (congrArg Fin.val hv).symm
  have hi := i.isLt
  omega

/-- **The characters of the cube frame.** The identification sends `(ℓ, a)` to `ℓ` extended by zero along the first block plus `a` extended by zero along the second. -/
theorem cubeFrame_weightEquiv_symm (ℓ : Fin A.rank → ℤ) (a : S → ℤ) :
    (A.cubeFrame S).weightEquiv.symm (ℓ, a) =
      Function.extend (Fin.castAddEmb S.card) ℓ 0 + Function.extend (A.cubeCoordEmb S) a 0 := by
  have h : (A.cubeFrame S).weightEquiv.symm (ℓ, a) = Fin.append ℓ fun j => a (S.equivFin.symm j) :=
    rfl
  rw [h]
  funext j
  refine Fin.addCases (fun i => ?_) (fun m => ?_) j
  · rw [Fin.append_left, Pi.add_apply,
      show Fin.castAdd S.card i = Fin.castAddEmb S.card i from rfl, (Fin.castAddEmb S.card).injective.extend_apply,
      Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => (A.disjoint_range_cubeCoordEmb S).ne_of_mem
        ⟨i, rfl⟩ ⟨v, rfl⟩ hv.symm, Pi.zero_apply, add_zero]
  · have hm : A.cubeCoordEmb S (S.equivFin.symm m) = Fin.natAdd A.rank m := by
      simp [cubeCoordEmb]
    rw [Fin.append_right, Pi.add_apply, ← hm, (A.cubeCoordEmb S).injective.extend_apply,
      Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => (A.disjoint_range_cubeCoordEmb S).ne_of_mem
        ⟨i, rfl⟩ ⟨_, rfl⟩ hi, Pi.zero_apply, zero_add]

/-- The cube frame splits its characters along disjoint embeddings of the characters of `A` and of the coordinates. This is the hypothesis of the count on the cube region frame. -/
theorem exists_cubeFrame_weightEquiv_symm :
    ∃ (eT : Fin A.rank ↪ Fin (A.cubeFrame S).frame.rank) (eS : S ↪ Fin (A.cubeFrame S).frame.rank),
      Disjoint (Set.range eT) (Set.range eS) ∧
        ∀ ℓ a, (A.cubeFrame S).weightEquiv.symm (ℓ, a) =
          Function.extend eT ℓ 0 + Function.extend eS a 0 :=
  ⟨Fin.castAddEmb S.card, A.cubeCoordEmb S, A.disjoint_range_cubeCoordEmb S,
    A.cubeFrame_weightEquiv_symm S⟩

namespace CubeFrame

variable {A} {S} (C : A.CubeFrame S) {Y : Scheme.{u}} {f : Y ⟶ C.frame.X} [IsIntegral Y]
  (hint : ∀ i, ∃ N, C.frame.IsIntegralFlow i N) (hf : IsNormalizedBlowup f C.regionIdeal)

/-- **The count on the cube region frame.** `trdeg_k K(region frame) ≤ trdeg_k K + |S|`. -/
theorem trdeg_regionFrame_le :
    (@Algebra.trdeg k (C.regionFrame hint hf).X.functionField _ _
        (C.regionFrame hint hf).algebraFunctionField).toNat ≤
      (@Algebra.trdeg k A.X.functionField _ _ A.algebraFunctionField).toNat + S.card := by
  rw [(C.regionFrame hint hf).trdeg_eq, A.trdeg_eq, regionFrame, n_restrictOpen, j_restrictOpen,
    n_blowupFrame, j_blowupFrame, C.n_eq, C.j_eq, ← Nat.cast_add, ← Nat.cast_add,
    Cardinal.toNat_natCast, Cardinal.toNat_natCast, Nat.add_assoc]

end CubeFrame

end LinkFrame

end Singularity
