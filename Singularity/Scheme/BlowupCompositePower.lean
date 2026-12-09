/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.BlowupCompositeCharts

/-!
# Proposition 6.2.10(1): the ideal `J''_d` for a blowup along a power

Proposition 6.2.10 of Volume 10 applies Proposition 6.1.7 to the normalized blowup
`p : X_J ⟶ X` along `J`, which by Proposition 6.2.9(3) is the blowup of `X` along an ideal
`L = (J^e)⁻` with `L 𝒪_{X_J} = J^e 𝒪_{X_J}`. This file proves the part of the argument that
uses only these two facts about `p`. Let `p : Y ⟶ X` be the blowup of a Noetherian scheme `X`
along `L`, let `e ≥ 1` with `L 𝒪_Y = (J 𝒪_Y)^e`, and let `J'` be an ideal sheaf on `Y`. Then
there is `d₀` such that the ideal `J''_d = K_d`, the push forward of `(J 𝒪_Y)^d J'`, satisfies
`J''_d 𝒪_Y = (J 𝒪_Y)^d J'` for all `d ≥ d₀`. The proof is the one of the book: for
`r = 0, ..., e - 1` apply Proposition 6.1.7(1) to `L` and `(J 𝒪_Y)^r J'`, which gives `m_r`, and
take `d₀ = e max_r m_r`. For `d = m e + r` the ideal `K_d` for `J` is the ideal `K_m` for `L` and
`(J 𝒪_Y)^r J'`.

The book identifies `J''_d` with `p_*((J 𝒪_Y)^d J')` through `p_* 𝒪_Y = 𝒪_X`. We do not need
this: `J''_d` is defined directly as the push forward of the ideal sheaf `(J 𝒪_Y)^d J'` in the
sense of Mathlib (`Singularity.compositeIdeal`), the kernel of `𝒪_X → p_*(𝒪_Y / J^d J')`.

The support statement of Proposition 6.2.10(1), `V(J''_d) ⊆ V(J) ∪ p(V(J'))`, holds for every
closed morphism `p`, since the support of a push forward is the closure of the image of the
support.

## Main results

* `Singularity.support_compositeIdeal_subset`: `V(K_d) ⊆ V(J) ∪ p(V(J'))` for a closed `p`.
* `Singularity.IsBlowup.exists_comap_compositeIdeal_eq_of_comap_eq_pow`: Proposition 6.2.10(1)
  for a blowup `p` along `L` with `L 𝒪_Y = (J 𝒪_Y)^e`.
* `Singularity.pullbackIdealAt_eq_of_comap_eq`: the same statement at each point of `Y`.
* `Singularity.comap_eq_of_pullbackIdealAt_eq`: its converse.
-/

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

universe u

namespace Singularity

variable {X Y : Scheme.{u}}

/-- The support of a power of an ideal sheaf lies in the support of the ideal sheaf. -/
theorem support_pow_subset (I : X.IdealSheafData) (n : ℕ) :
    ((I ^ n).support : Set X) ⊆ I.support := by
  cases n with
  | zero =>
    intro x hx
    rw [pow_zero, show (1 : X.IdealSheafData) = ⊤ from rfl, support_top] at hx
    simp at hx
  | succ n => rw [support_pow_succ]

/-- Proposition 6.2.10(1) of Volume 10, the support. Let `p : Y ⟶ X` be quasi-compact and
closed. Then the ideal `K_d` of Proposition 6.1.7, the push forward of `(J 𝒪_Y)^d J'`, satisfies
`V(K_d) ⊆ V(J) ∪ p(V(J'))`. -/
theorem support_compositeIdeal_subset (p : Y ⟶ X) [QuasiCompact p] (hp : IsClosedMap p)
    (J : X.IdealSheafData) (J' : Y.IdealSheafData) (d : ℕ) :
    ((compositeIdeal p J J' d).support : Set X) ⊆ (J.support : Set X) ∪ p '' J'.support := by
  have hc : IsClosed ((J.support : Set X) ∪ p '' J'.support) :=
    J.support.isClosed.union (hp _ J'.support.isClosed)
  rw [compositeIdeal, support_map, TopologicalSpace.Closeds.coe_closure]
  refine closure_minimal ?_ hc
  rintro _ ⟨y, hy, rfl⟩
  rw [support_mul, TopologicalSpace.Closeds.coe_sup] at hy
  rcases hy with hy | hy
  · left
    have := support_pow_subset (J.comap p) d hy
    rw [support_comap] at this
    exact this
  · exact Or.inr ⟨y, hy, rfl⟩

/-- Proposition 6.2.10(1) of Volume 10 for a blowup along a power. Let `X` be a Noetherian
scheme, `p : Y ⟶ X` the blowup of `X` along `L`, and `e ≥ 1` with `L 𝒪_Y = (J 𝒪_Y)^e`. For an
ideal sheaf `J'` on `Y` there is `d₀` such that the push forward `K_d` of `(J 𝒪_Y)^d J'`
satisfies `K_d 𝒪_Y = (J 𝒪_Y)^d J'` for all `d ≥ d₀`. -/
theorem IsBlowup.exists_comap_compositeIdeal_eq_of_comap_eq_pow [IsLocallyNoetherian X]
    [CompactSpace X] {p : Y ⟶ X} {L : X.IdealSheafData} (hp : IsBlowup p L)
    (J : X.IdealSheafData) {e : ℕ} (he : 0 < e) (hL : L.comap p = J.comap p ^ e)
    (J' : Y.IdealSheafData) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, (compositeIdeal p J J' d).comap p = J.comap p ^ d * J' := by
  choose m hm using fun r : Fin e =>
    hp.exists_comap_compositeIdeal_eq (J.comap p ^ (r : ℕ) * J')
  refine ⟨e * Finset.univ.sup m, fun d hd => ?_⟩
  have hr : d % e < e := Nat.mod_lt d he
  have hM : Finset.univ.sup m ≤ d / e := (Nat.le_div_iff_mul_le he).mpr (by linarith [hd])
  have key : compositeIdeal p J J' d = compositeIdeal p L (J.comap p ^ (d % e) * J') (d / e) := by
    rw [compositeIdeal, compositeIdeal, hL, ← mul_assoc, ← pow_mul, ← pow_add,
      Nat.div_add_mod]
  rw [key, hm ⟨d % e, hr⟩ (d / e) ((Finset.le_sup (Finset.mem_univ _)).trans hM), hL,
    ← mul_assoc, ← pow_mul, ← pow_add, Nat.div_add_mod]

/-- The pointwise form of an equality `J'' 𝒪_Y = (J 𝒪_Y)^d J'` of ideal sheaves on `Y`, as in
Proposition 6.2.10(1) of Volume 10: at each point `y` of `Y`, the ideal `J'' 𝒪_{Y,y}` is
`(J 𝒪_{Y,y})^d J'_y`. -/
theorem pullbackIdealAt_eq_of_comap_eq {p : Y ⟶ X} {J J'' : X.IdealSheafData}
    {J' : Y.IdealSheafData} {d : ℕ} (h : J''.comap p = J.comap p ^ d * J') (y : Y) :
    pullbackIdealAt p J'' y = pullbackIdealAt p J y ^ d * stalkIdeal J' y := by
  rw [← stalkIdeal_comap, h, stalkIdeal_mul, stalkIdeal_pow, stalkIdeal_comap]

/-- The converse of `pullbackIdealAt_eq_of_comap_eq`: if `J'' 𝒪_{Y,y} = (J 𝒪_{Y,y})^d J'_y` at
each point `y` of `Y`, then `J'' 𝒪_Y = (J 𝒪_Y)^d J'`, since an ideal sheaf is determined by its
stalks. -/
theorem comap_eq_of_pullbackIdealAt_eq {p : Y ⟶ X} {J J'' : X.IdealSheafData}
    {J' : Y.IdealSheafData} {d : ℕ}
    (h : ∀ y, pullbackIdealAt p J'' y = pullbackIdealAt p J y ^ d * stalkIdeal J' y) :
    J''.comap p = J.comap p ^ d * J' := by
  have h' : ∀ y, stalkIdeal (J''.comap p) y = stalkIdeal (J.comap p ^ d * J') y := fun y => by
    rw [stalkIdeal_comap, h, stalkIdeal_mul, stalkIdeal_pow, stalkIdeal_comap]
  exact le_antisymm (le_of_stalkIdeal_le fun y => (h' y).le)
    (le_of_stalkIdeal_le fun y => (h' y).ge)

end Singularity
