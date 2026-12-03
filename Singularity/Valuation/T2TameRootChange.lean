/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2TieRational
import Singularity.Valuation.T2ChainExists
import Singularity.Valuation.T1ChainTameDescent

/-!
# The tame root change of the base

This file is a step to Target T2 of the milestone HR2 (issue #580, hypothesis B6) and to Target T1 (issue #509). It proves the named hypotheses `Singularity.T2TieRational.UnionTameRootChange` and `Singularity.T2TieRational.TameRootChange` of `Singularity/Valuation/T2TieRational.lean`. These are Volume 9, Lemma 4.3.1, part 1, and Lemma 4.3.4 of the handbook, for the base that we get when we adjoin the `d`-th roots of all the monomials.

## The setting

Let `G` be a commutative group, and let `ψ, ψ' : G → Ωˣ` be homomorphisms with `ψ'(u) ^ d = ψ(u)` for each `u`, with `d > 0`. Let a root monomial of value `1` be `1`. Let `B` be a field that contains the monomials `ψ(u)`, and let each value of `B` be the value of a monomial. Let `B ⊆ B'`, let `B'` contain the root monomials `ψ'(u)`, and let `B' ⊆ B(ψ'(G))`. In Target T2, `B` is the union base of `ψ` and `B'` is the union base of `ψ'`. In Target T1, `B = k(z)^h` and `B' = k(y)^h` with `y_i ^ d = z_i`, and the monomials are the Laurent monomials.

Let `L/B` be immediate, let `θ₀ ∈ L`, and let `L(θ)/L` be a defect step. Let `L ⊆ L'`, `B' ⊆ L'` and `L' ⊆ L(ψ'(G))`.

## Main results

* `exists_valuation_sub_ne`: let each value of `F` be the value of a monomial `ψ(u)`. Then each `z ∈ F(ψ'(G))` has some `c ∈ F` such that the value of `z - c` is not the value of a monomial. This is the coset decomposition of the proof of Lemma 4.3.1 (1): `c` is the term of the trivial coset.
* `exists_valuation_eq_root`: each nonzero value of `F(ψ'(G))` is the value of a root monomial `ψ'(c)`.
* `le_valuation_sub`: a lower bound of the values `w(θ₀ - b)` with `b ∈ B` is a lower bound of the values `w(θ₀ - b')` with `b' ∈ B'` (Lemma 4.3.1 (1)).
* `isGLB_of_le_sup`: the greatest lower bound of the values `w(θ₀ - b)` does not change from `B` to `B'`.
* `transcendental_of_le_sup`: if `θ₀` is transcendental over `B`, then it is transcendental over `B'`.
* `tameRootChange_core`: the field `L'` is immediate over `B'`, and `L'(θ)/L'` is a defect step (Lemma 4.3.4).
* `unionTameRootChange_holds`: `UnionTameRootChange p r` holds for each `p` and `r`.
* `tameRootChange_holds`: `TameRootChange p r` holds for each `p` and `r`.
* `unionTieRational_holds` and `tieRational_holds`: so `Singularity.T2CaseOneRational.UnionTieRational p r` and `Singularity.T2CaseOneRational.TieRational p r` hold.

## The proof

Let `z ∈ F(ψ'(G))`. By `Singularity.T2ChainExists.exists_sum_of_mem_sup`, `z = ∑ e_a ψ'(a)` with `e_a ∈ F`, where the `a` are representatives of distinct cosets of `G ^ d`, and `1` is the representative of `G ^ d`. Put `c = e_1`. By `Singularity.T2ChainExists.exists_max`, the value of `z - c` is the value of one term `e_a ψ'(a)` with `a ≠ 1`, or `z - c = 0`. If this value is the value of a monomial `ψ(u) = ψ'(u ^ d)`, then `a` is in the coset `G ^ d`, which is false.

1. The distance. Let `b' ∈ B'` and take `c ∈ B` for `b'`. The value of `θ₀ - c` is a value of `L`, so it is the value of a monomial, and the value of `b' - c` is not. So `w(θ₀ - b')` is the larger of the two values, and it is at least `w(θ₀ - c)`.
2. The values and the residues of `L'`. Each value of `L' ⊆ L(ψ'(G))` is the value of a root monomial, which lies in `B'`. Let `w(u) = 1` and take `c ∈ L` for `u`. The value `1` is the value of a monomial, so `w(u - c) < 1` and `w(c) = 1`. The residue of `c` is a residue of `B`.
3. The defect step. The field `L'(θ)` lies in `L(θ)(ψ'(G))`, and each value of `L(θ)` is a value of `L`. So step 2 with `L(θ)` in the place of `L` gives the values and the residues of `L'(θ)`. If `θ ∈ L'`, then take `c ∈ L` for `θ`. The value of `θ - c ∈ L(θ)` is the value of a monomial, and it is not. This is false.
4. The transcendence. The field `B(ψ'(G))` is algebraic over `B`, because `ψ'(u) ^ d ∈ B`.

The proof does not use the condition that `d` is prime to `p`. The handbook makes the same remark after Lemma 4.3.4. The proof of `Singularity.T2TieRational.unionTieRational_of_unionTameRootChange` needs this condition for Lemma 4.3.3, and it has it.

The proof of Lemma 4.3.4 in the handbook uses the degrees `[F^h(x^ϖ) : F^h] = d`. The proof here uses only the values: the value of `θ - c` decides whether `θ` lies in `L'`.

## What is not proved

* `Singularity.FrobeniusDescentRational` and `Singularity.UnionFrobeniusDescentRational` are not proved here.
* Targets T1 and T2 are not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Lemma 4.3.1, part 1, Lemma 4.3.4, Lemma 5.4.5 and Theorem 4.4.2 (Step 0).
-/

open Polynomial IntermediateField

namespace Singularity.T2TameRootChange

open T1DescentAssembly T2Assembly T2ChainExists T2TieRational T1DominanceAtValue

universe u

/-! ### The coset decomposition -/

section Decomposition

variable {k Ω G : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommGroup G] {W : ValuationSubring Ω}
  {ψ ψ' : G →* Ωˣ} {d : ℕ} {F : IntermediateField k Ω}

/-- **The term of the trivial coset** (Volume 9, Lemma 4.3.1 (1) of the handbook, the decomposition `K' = ⊕ x^{iϖ} K`). Let `F` contain the monomials `ψ(u)`, and let each nonzero value of `F` be the value of a monomial. Let `ψ'(u) ^ d = ψ(u)`, and let a root monomial of value `1` be `1`. Then each `z ∈ F(ψ'(G))` has some `c ∈ F` such that the value of `z - c` is not the value of a monomial `ψ(u)`. -/
theorem exists_valuation_sub_ne (hd : 0 < d) (hψ : ∀ u, ψ' u ^ d = ψ u)
    (h1 : ∀ u, W.valuation (ψ' u : Ω) = 1 → u = 1) (hψF : ∀ u, (ψ u : Ω) ∈ F)
    (hF : ∀ x ∈ F, x ≠ 0 → ∃ u, W.valuation (ψ u : Ω) = W.valuation x) {z : Ω}
    (hz : z ∈ F ⊔ adjoin k (Set.range fun u => (ψ' u : Ω))) :
    ∃ c ∈ F, ∀ u, W.valuation (z - c) ≠ W.valuation (ψ u : Ω) := by
  classical
  obtain ⟨S, e, heF, h1S, hrep, rfl⟩ := exists_sum_of_mem_sup hψF hd hψ hz
  refine ⟨e 1, heF 1, fun u hu => ?_⟩
  have hsum : ∑ a ∈ S, e a * (ψ' a : Ω) - e 1 = ∑ a ∈ S.erase 1, e a * (ψ' a : Ω) := by
    rw [← Finset.add_sum_erase S _ h1S, map_one, Units.val_one, mul_one, add_sub_cancel_left]
  rw [hsum] at hu
  have hψu0 : W.valuation (ψ u : Ω) ≠ 0 := (Valuation.ne_zero_iff _).2 (ψ u).ne_zero
  rcases (S.erase 1).eq_empty_or_nonempty with hE | hE
  · rw [hE, Finset.sum_empty, map_zero] at hu
    exact hψu0 hu.symm
  have hf : ∀ a ∈ S.erase 1, e a ≠ 0 → ∃ w, W.valuation (e a) = W.valuation (ψ w : Ω) :=
    fun a _ ha => (hF _ (heF a) ha).imp fun _ hw => hw.symm
  obtain ⟨a₀, ha₀, hv, -⟩ :=
    exists_max h1 hψ (fun a ha => hrep a (Finset.mem_of_mem_erase ha)) hE hf
  rw [hv] at hu
  have he0 : e a₀ ≠ 0 := by
    rintro h
    rw [h, zero_mul, map_zero] at hu
    exact hψu0 hu.symm
  obtain ⟨w, hw⟩ := hf a₀ ha₀ he0
  rw [Valuation.map_mul, hw, ← Valuation.map_mul, valuation_mul_eq hψ] at hu
  have h2 : (ψ u : Ω) = (ψ' (u ^ d * 1) : Ω) := by rw [mul_one, map_pow, hψ]
  rw [h2] at hu
  have h4 := rep_eq_of_mk_eq _ (mk_eq_of_pow_mul_eq (eq_of_valuation_eq h1 hu))
  rw [hrep a₀ (Finset.mem_of_mem_erase ha₀), rep_one] at h4
  exact Finset.ne_of_mem_erase ha₀ h4

/-- **The values of `F(ψ'(G))`** (Volume 9, Lemma 5.4.5 of the handbook). In the setting of `exists_valuation_sub_ne`, each nonzero value of `F(ψ'(G))` is the value of a root monomial `ψ'(c)`. -/
theorem exists_valuation_eq_root (hd : 0 < d) (hψ : ∀ u, ψ' u ^ d = ψ u)
    (h1 : ∀ u, W.valuation (ψ' u : Ω) = 1 → u = 1) (hψF : ∀ u, (ψ u : Ω) ∈ F)
    (hF : ∀ x ∈ F, x ≠ 0 → ∃ u, W.valuation (ψ u : Ω) = W.valuation x) {z : Ω}
    (hz : z ∈ F ⊔ adjoin k (Set.range fun u => (ψ' u : Ω))) (hz0 : z ≠ 0) :
    ∃ c, W.valuation (ψ' c : Ω) = W.valuation z := by
  classical
  obtain ⟨S, e, heF, h1S, hrep, rfl⟩ := exists_sum_of_mem_sup hψF hd hψ hz
  have hf : ∀ a ∈ S, e a ≠ 0 → ∃ w, W.valuation (e a) = W.valuation (ψ w : Ω) :=
    fun a _ ha => (hF _ (heF a) ha).imp fun _ hw => hw.symm
  obtain ⟨a₀, ha₀, hv, -⟩ := exists_max h1 hψ hrep ⟨1, h1S⟩ hf
  have he0 : e a₀ ≠ 0 := by
    rintro h
    rw [h, zero_mul, map_zero, Valuation.zero_iff] at hv
    exact hz0 hv
  obtain ⟨w, hw⟩ := hf a₀ ha₀ he0
  have h2 : W.valuation (e a₀ * (ψ' a₀ : Ω)) = W.valuation (ψ' (w ^ d * a₀) : Ω) := by
    rw [Valuation.map_mul, hw, ← Valuation.map_mul, valuation_mul_eq hψ]
  exact ⟨w ^ d * a₀, (hv.trans h2).symm⟩

/-- **The residues of `F(ψ'(G))`.** In the setting of `exists_valuation_sub_ne`, each `z ∈ F(ψ'(G))` of value `1` has some `c ∈ F` with `w(z - c) < 1`. -/
theorem exists_valuation_sub_lt_one (hd : 0 < d) (hψ : ∀ u, ψ' u ^ d = ψ u)
    (h1 : ∀ u, W.valuation (ψ' u : Ω) = 1 → u = 1) (hψF : ∀ u, (ψ u : Ω) ∈ F)
    (hF : ∀ x ∈ F, x ≠ 0 → ∃ u, W.valuation (ψ u : Ω) = W.valuation x) {z : Ω}
    (hz : z ∈ F ⊔ adjoin k (Set.range fun u => (ψ' u : Ω))) (hz1 : W.valuation z = 1) :
    ∃ c ∈ F, W.valuation (z - c) < 1 := by
  obtain ⟨c, hc, hne⟩ := exists_valuation_sub_ne hd hψ h1 hψF hF hz
  have hne1 : W.valuation (z - c) ≠ 1 := by
    have h := hne 1
    rwa [map_one, Units.val_one, map_one] at h
  refine ⟨c, hc, ?_⟩
  by_cases hc0 : c = 0
  · rw [hc0, sub_zero] at hne1
    exact absurd hz1 hne1
  obtain ⟨u, hu⟩ := hF c hc hc0
  have hdist : W.valuation c ≠ W.valuation (z - c) := fun h => hne u (hu.trans h).symm
  have hsum : W.valuation z = max (W.valuation c) (W.valuation (z - c)) := by
    have hz' : z = c + (z - c) := by ring
    conv_lhs => rw [hz']
    exact Valuation.map_add_of_distinct_val _ hdist
  rw [hz1] at hsum
  rcases le_total (W.valuation c) (W.valuation (z - c)) with h | h
  · rw [max_eq_right h] at hsum
    exact absurd hsum.symm hne1
  · rw [max_eq_left h] at hsum
    exact lt_of_le_of_ne (h.trans hsum.symm.le) hne1

end Decomposition

/-! ### The distance -/

section Distance

variable {k Ω G : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommGroup G] {W : ValuationSubring Ω}
  {ψ ψ' : G →* Ωˣ} {d : ℕ} {B B' L : IntermediateField k Ω}

/-- The values of an immediate extension `L` of `B` are values of monomials, if the values of `B` are. -/
theorem valuation_root_of_immediate
    (hBv : ∀ b ∈ B, b ≠ 0 → ∃ u, W.valuation (ψ u : Ω) = W.valuation b)
    (hLv : ∀ x ∈ L, x ≠ 0 → ∃ b ∈ B, W.valuation x = W.valuation b) :
    ∀ x ∈ L, x ≠ 0 → ∃ u, W.valuation (ψ u : Ω) = W.valuation x := by
  intro x hx hx0
  obtain ⟨b, hb, hxb⟩ := hLv x hx hx0
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.zero_iff] at hxb
    exact hx0 hxb
  obtain ⟨u, hu⟩ := hBv b hb hb0
  exact ⟨u, hu.trans hxb.symm⟩

/-- **A base change keeps the lower bounds** (Volume 9, Lemma 4.3.1 (1) of the handbook). Let `B ⊆ L`, let the values of `B` and `L` be values of monomials `ψ(u)`, let `θ₀ ∈ L`, and let `B' ⊆ B(ψ'(G))`. If `y` is at most each value `w(θ₀ - b)` with `b ∈ B`, then `y` is at most each value `w(θ₀ - b')` with `b' ∈ B'`. -/
theorem le_valuation_sub (hd : 0 < d) (hψ : ∀ u, ψ' u ^ d = ψ u)
    (h1 : ∀ u, W.valuation (ψ' u : Ω) = 1 → u = 1) (hψB : ∀ u, (ψ u : Ω) ∈ B)
    (hBv : ∀ b ∈ B, b ≠ 0 → ∃ u, W.valuation (ψ u : Ω) = W.valuation b) (hBL : B ≤ L)
    (hLv : ∀ x ∈ L, x ≠ 0 → ∃ u, W.valuation (ψ u : Ω) = W.valuation x)
    (hB' : B' ≤ B ⊔ adjoin k (Set.range fun u => (ψ' u : Ω))) {θ₀ : Ω} (hθ₀ : θ₀ ∈ L)
    {y : W.ValueGroup} (hy : ∀ b ∈ B, y ≤ W.valuation (θ₀ - b)) {b' : Ω} (hb' : b' ∈ B') :
    y ≤ W.valuation (θ₀ - b') := by
  obtain ⟨c, hc, hne⟩ := exists_valuation_sub_ne hd hψ h1 hψB hBv (hB' hb')
  have hyc := hy c hc
  by_cases h0 : θ₀ - c = 0
  · rw [h0, map_zero] at hyc
    have hy0 : y = 0 := le_antisymm hyc zero_le
    rw [hy0]
    exact zero_le
  obtain ⟨u, hu⟩ := hLv _ (sub_mem hθ₀ (hBL hc)) h0
  have hdist : W.valuation (θ₀ - c) ≠ W.valuation (-(b' - c)) := by
    rw [Valuation.map_neg]
    exact fun h => hne u (h.symm.trans hu.symm)
  have hθ : θ₀ - b' = (θ₀ - c) + -(b' - c) := by ring
  rw [hθ, Valuation.map_add_of_distinct_val _ hdist]
  exact hyc.trans (le_max_left _ _)

/-- **A base change keeps the distance** (Volume 9, Lemma 4.3.1 (1) of the handbook). In the setting of `le_valuation_sub`, let `B ⊆ B'`. Then the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B` is the greatest lower bound of the values `w(θ₀ - b')` with `b' ∈ B'`. -/
theorem isGLB_of_le_sup (hd : 0 < d) (hψ : ∀ u, ψ' u ^ d = ψ u)
    (h1 : ∀ u, W.valuation (ψ' u : Ω) = 1 → u = 1) (hψB : ∀ u, (ψ u : Ω) ∈ B)
    (hBv : ∀ b ∈ B, b ≠ 0 → ∃ u, W.valuation (ψ u : Ω) = W.valuation b) (hBL : B ≤ L)
    (hLv : ∀ x ∈ L, x ≠ 0 → ∃ u, W.valuation (ψ u : Ω) = W.valuation x)
    (hBB' : B ≤ B') (hB' : B' ≤ B ⊔ adjoin k (Set.range fun u => (ψ' u : Ω))) {θ₀ : Ω}
    (hθ₀ : θ₀ ∈ L) {ℓ : W.ValueGroup}
    (hglb : IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap B Ω b)) ℓ) :
    IsGLB (Set.range fun b : B' => W.valuation (θ₀ - algebraMap B' Ω b)) ℓ := by
  refine ⟨?_, fun m hm => hglb.2 ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact le_valuation_sub hd hψ h1 hψB hBv hBL hLv hB' hθ₀
      (fun c hc => hglb.1 ⟨⟨c, hc⟩, rfl⟩) b.2
  · rintro _ ⟨b, rfl⟩
    exact hm ⟨⟨b, hBB' b.2⟩, rfl⟩

/-- **The transcendence over the larger base.** Let `B` contain the monomials `ψ(u)`, let `ψ'(u) ^ d = ψ(u)` with `d > 0`, and let `B' ⊆ B(ψ'(G))`. If `θ₀` is transcendental over `B`, then it is transcendental over `B'`. The field `B(ψ'(G))` is algebraic over `B`. -/
theorem transcendental_of_le_sup (hd : 0 < d) (hψ : ∀ u, ψ' u ^ d = ψ u)
    (hψB : ∀ u, (ψ u : Ω) ∈ B) (hB' : B' ≤ B ⊔ adjoin k (Set.range fun u => (ψ' u : Ω)))
    {θ₀ : Ω} (h : Transcendental B θ₀) : Transcendental B' θ₀ := by
  intro halg
  have : Algebra.IsAlgebraic B (adjoin B (Set.range fun u => (ψ' u : Ω))) := by
    refine isAlgebraic_adjoin fun z hz => ?_
    obtain ⟨u, rfl⟩ := hz
    refine IsAlgebraic.isIntegral ⟨X ^ d - C ⟨ψ u, hψB u⟩, X_pow_sub_C_ne_zero hd _, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C]
    show (ψ' u : Ω) ^ d - (ψ u : Ω) = 0
    rw [← Units.val_pow_eq_pow_val, hψ, sub_self]
  have hle : ∀ x ∈ B', x ∈ adjoin B (Set.range fun u => (ψ' u : Ω)) := fun x hx => by
    have h' := hB' hx
    rwa [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h'
  let f : B' →+* adjoin B (Set.range fun u => (ψ' u : Ω)) :=
    { toFun := fun x => ⟨x, hle x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra B' (adjoin B (Set.range fun u => (ψ' u : Ω))) := f.toAlgebra
  haveI : IsScalarTower B' (adjoin B (Set.range fun u => (ψ' u : Ω))) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : IsAlgebraic (adjoin B (Set.range fun u => (ψ' u : Ω))) θ₀ :=
    halg.extendScalars fun a b hab => Subtype.ext (congrArg Subtype.val hab)
  exact h (h2.restrictScalars (R := B))

end Distance

/-! ### The tame base change -/

section Core

variable {k Ω G : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommGroup G] {W : ValuationSubring Ω}
  {ψ ψ' : G →* Ωˣ} {d p : ℕ}

/-- **The tame base change** (Volume 9, Lemma 4.3.4 of the handbook, for the roots of all the monomials). Let `ψ'(u) ^ d = ψ(u)` with `d > 0`, and let a root monomial of value `1` be `1`. Let `B` contain the monomials, let each value of `B` be the value of a monomial, let `B ⊆ B'`, and let `B'` contain the root monomials. Let `L/B` be immediate, and let `L(θ)/L` be a defect step. Let `L ⊆ L'`, `B' ⊆ L'` and `L' ⊆ L(ψ'(G))`. Then `L'/B'` is immediate, and `L'(θ)/L'` is a defect step. -/
theorem tameRootChange_core (hd : 0 < d) (hψ : ∀ u, ψ' u ^ d = ψ u)
    (h1 : ∀ u, W.valuation (ψ' u : Ω) = 1 → u = 1) {B B' L L' : IntermediateField k Ω}
    (hψB : ∀ u, (ψ u : Ω) ∈ B)
    (hBv : ∀ b ∈ B, b ≠ 0 → ∃ u, W.valuation (ψ u : Ω) = W.valuation b) (hBB' : B ≤ B')
    (hψ'B' : ∀ u, (ψ' u : Ω) ∈ B') (hBL : B ≤ L)
    (hLv : ∀ x ∈ L, x ≠ 0 → ∃ b ∈ B, W.valuation x = W.valuation b)
    (hLres : ∀ x ∈ L, W.valuation x = 1 → ∃ b ∈ B, W.valuation (x - b) < 1) {θ : Ω}
    (hD : IsDefectStep p k W L θ) (hLL' : L ≤ L') (hB'L' : B' ≤ L')
    (hL'Y : L' ≤ L ⊔ adjoin k (Set.range fun u => (ψ' u : Ω))) :
    (∀ x ∈ L', x ≠ 0 → ∃ b ∈ B', W.valuation x = W.valuation b) ∧
      (∀ x ∈ L', W.valuation x = 1 → ∃ b ∈ B', W.valuation (x - b) < 1) ∧
      IsDefectStep p k W L' θ := by
  have hψL : ∀ u, (ψ u : Ω) ∈ L := fun u => hBL (hψB u)
  have hLv' := valuation_root_of_immediate hBv hLv
  have hψF : ∀ u, (ψ u : Ω) ∈ L ⊔ adjoin k {θ} := fun u =>
    (le_sup_left : L ≤ L ⊔ adjoin k {θ}) (hψL u)
  have hFv := valuation_root_of_immediate hLv' hD.value
  have hθF : θ ∈ L ⊔ adjoin k {θ} :=
    (le_sup_right : adjoin k {θ} ≤ L ⊔ adjoin k {θ}) (mem_adjoin_simple_self k θ)
  have hFY : L' ⊔ adjoin k {θ} ≤
      (L ⊔ adjoin k {θ}) ⊔ adjoin k (Set.range fun u => (ψ' u : Ω)) :=
    sup_le (hL'Y.trans (sup_le_sup_right le_sup_left _)) (le_sup_right.trans le_sup_left)
  -- An element of value `1` near an element of value `1`.
  have hres : ∀ {x c : Ω}, W.valuation x = 1 → W.valuation (x - c) < 1 → W.valuation c = 1 :=
    fun {x c} hx1 hlt => by
      have h := Valuation.map_eq_of_sub_lt W.valuation
        (show W.valuation (c - x) < W.valuation x by rw [Valuation.map_sub_swap, hx1]; exact hlt)
      exact h.trans hx1
  refine ⟨fun x hx hx0 => ?_, fun x hx hx1 => ?_, ⟨hLL' hD.artinSchreier, fun hθ => ?_,
    fun x hx hx0 => ?_, fun x hx hx1 => ?_⟩⟩
  · obtain ⟨c, hc⟩ := exists_valuation_eq_root hd hψ h1 hψL hLv' (hL'Y hx) hx0
    exact ⟨_, hψ'B' c, hc.symm⟩
  · obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_one hd hψ h1 hψL hLv' (hL'Y hx) hx1
    obtain ⟨b, hb, hb1⟩ := hLres c hc (hres hx1 hlt)
    refine ⟨b, hBB' hb, ?_⟩
    have hxb : x - b = (x - c) + (c - b) := by ring
    rw [hxb]
    exact Valuation.map_add_lt _ hlt hb1
  · obtain ⟨c, hc, hne⟩ := exists_valuation_sub_ne hd hψ h1 hψL hLv' (hL'Y hθ)
    have hθc : θ - c ∈ L ⊔ adjoin k {θ} := sub_mem hθF ((le_sup_left : L ≤ L ⊔ adjoin k {θ}) hc)
    have hθc0 : θ - c ≠ 0 := fun h => hD.not_mem (by rw [sub_eq_zero.1 h]; exact hc)
    obtain ⟨u, hu⟩ := hFv _ hθc hθc0
    exact hne u hu.symm
  · obtain ⟨c, hc⟩ := exists_valuation_eq_root hd hψ h1 hψF hFv (hFY hx) hx0
    exact ⟨_, hB'L' (hψ'B' c), hc.symm⟩
  · obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_one hd hψ h1 hψF hFv (hFY hx) hx1
    obtain ⟨b, hb, hb1⟩ := hD.residue c hc (hres hx1 hlt)
    refine ⟨b, hLL' hb, ?_⟩
    have hxb : x - b = (x - c) + (c - b) := by ring
    rw [hxb]
    exact Valuation.map_add_lt _ hlt hb1

end Core

/-! ### The two named hypotheses -/

section Hypotheses

variable {p r : ℕ}

/-- **The tame base change over the union base** (Volume 9, Lemma 4.3.1 (1) and Lemma 4.3.4 of the handbook, for the root base of `(n₀ d)⁻¹G`). The named hypothesis `Singularity.T2TieRational.UnionTameRootChange p r` holds. The field `L'` is `B'(θ₀)^h`. -/
theorem unionTameRootChange_holds : UnionTameRootChange.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ _ hφ _ _ hψ hC hD ϖ _ hglb
    d hd0 _ ψ' hψ'
  classical
  have hψ'u : ∀ u, ψ' u ^ d = ψ u := fun u =>
    Units.ext (by rw [Units.val_pow_eq_pow_val, hψ'])
  have hψ'φ : ∀ u, ψ' u ^ (n₀ * d) = φ u := fun u => by rw [mul_comm, pow_mul, hψ'u, hψ]
  have h1ψ : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1 := fun _ hu =>
    T2DefectStep.eq_one_of_valuation_root_eq_one hS hφ hψ hu
  have h1ψ' : ∀ u : V.ValueGroupˣ, W.valuation (ψ' u : Ω) = 1 → u = 1 := fun _ hu =>
    T2DefectStep.eq_one_of_valuation_root_eq_one hS hφ hψ'φ hu
  have hBv : ∀ b ∈ unionBase k W ψ, b ≠ 0 → ∃ u, W.valuation (ψ u : Ω) = W.valuation b :=
    fun b hb hb0 => T2DefectStep.exists_valuation_root_eq g hS h1ψ hb hb0
  have hψB : ∀ u, (ψ u : Ω) ∈ unionBase k W ψ := fun u => mem_unionBase ψ u
  have hψ'B' : ∀ u, (ψ' u : Ω) ∈ unionBase k W ψ' := fun u => mem_unionBase ψ' u
  have hψE : ∀ E : IntermediateField k Ω, (∀ u, (ψ u : Ω) ∈ E) → ∀ u, (ψ' u : Ω) ^ d ∈ E :=
    fun E hE u => by rw [hψ' u]; exact hE u
  have hBhens : IsHenselianIn W.valuation (unionBase k W ψ) :=
    (isHenselizationIn_henselization _ _).isHenselianIn
  have hLhens : IsHenselianIn W.valuation L := T2DefectStep.isHenselianIn_of_isCoordinateOver hC
  have hBL : unionBase k W ψ ≤ L := T2Perturbation.IsCoordinateOver.base_le hC
  have hθ₀L : θ₀ ∈ L := by
    rw [← hC.henselization_eq]
    exact (isHenselizationIn_henselization W.valuation _).le
      ((le_sup_right : adjoin k {θ₀} ≤ unionBase k W ψ ⊔ adjoin k {θ₀})
        (mem_adjoin_simple_self k θ₀))
  have hBB' : unionBase k W ψ ≤ unionBase k W ψ' := T2DominanceAtValue.unionBase_le_of_pow hψ'
  have hB'Y : unionBase k W ψ' ≤
      unionBase k W ψ ⊔ adjoin k (Set.range fun u => (ψ' u : Ω)) :=
    (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
      (isHenselianIn_sup_range hBhens hd0 (hψE _ hψB)) le_sup_right
  set L' := henselization W.valuation (unionBase k W ψ' ⊔ adjoin k {θ₀}) with hL'
  have hB'L' : unionBase k W ψ' ≤ L' :=
    le_sup_left.trans (isHenselizationIn_henselization W.valuation _).le
  have hθ₀L' : θ₀ ∈ L' := (isHenselizationIn_henselization W.valuation _).le
    ((le_sup_right : adjoin k {θ₀} ≤ unionBase k W ψ' ⊔ adjoin k {θ₀})
      (mem_adjoin_simple_self k θ₀))
  have hLL' : L ≤ L' := by
    rw [← hC.henselization_eq]
    exact (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
      (isHenselizationIn_henselization _ _).isHenselianIn
      (sup_le (hBB'.trans hB'L') (adjoin_simple_le_iff.2 hθ₀L'))
  have hL'Y : L' ≤ L ⊔ adjoin k (Set.range fun u => (ψ' u : Ω)) :=
    (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
      (isHenselianIn_sup_range hLhens hd0 (hψE _ fun u => hBL (hψB u)))
      (sup_le (hB'Y.trans (sup_le_sup_right hBL _))
        (adjoin_simple_le_iff.2 ((le_sup_left : L ≤ L ⊔ _) hθ₀L)))
  have hLv' := valuation_root_of_immediate hBv hC.value
  obtain ⟨hval, hres, hD'⟩ := tameRootChange_core hd0 hψ'u h1ψ' hψB hBv hBB' hψ'B' hBL
    hC.value hC.residue hD hLL' hB'L' hL'Y
  obtain ⟨y, hy0, hy⟩ := hC.distance
  refine ⟨L', hLL', ⟨transcendental_of_le_sup hd0 hψ'u hψB hB'Y hC.transcendental, rfl, hval,
    hres, ⟨y, hy0, fun b hb => ?_⟩⟩, hD', ?_⟩
  · exact le_valuation_sub hd0 hψ'u h1ψ' hψB hBv hBL hLv' hB'Y hθ₀L hy hb
  · exact isGLB_of_le_sup hd0 hψ'u h1ψ' hψB hBv hBL hLv' hBB' hB'Y hθ₀L hglb

/-- The henselization of `F^h(θ)` is the henselization of `F(θ)`. -/
theorem henselization_sup_eq {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (W : ValuationSubring Ω) (S : Set Ω) (θ : Ω) :
    henselization W.valuation (henselization W.valuation (adjoin k S) ⊔ adjoin k {θ}) =
      henselization W.valuation (adjoin k (insert θ S)) := by
  apply le_antisymm
  · refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
      (isHenselizationIn_henselization _ _).isHenselianIn (sup_le ?_ ?_)
    · exact (isHenselizationIn_henselization _ _).mono (adjoin.mono k _ _ (Set.subset_insert θ S))
        (isHenselizationIn_henselization _ _)
    · exact adjoin_simple_le_iff.2 ((isHenselizationIn_henselization W.valuation _).le
        (subset_adjoin k _ (Set.mem_insert θ S)))
  · refine (isHenselizationIn_henselization _ _).mono ?_ (isHenselizationIn_henselization _ _)
    rw [adjoin_le_iff]
    rintro z (rfl | hz)
    · exact (le_sup_right : adjoin k {z} ≤ _) (mem_adjoin_simple_self k z)
    · exact (le_sup_left : henselization W.valuation (adjoin k S) ≤ _)
        ((isHenselizationIn_henselization W.valuation _).le (subset_adjoin k S hz))

/-- **The tame base change over the T1 base** (Volume 9, Lemma 4.3.1 (1) and Lemma 4.3.4 of the handbook, for the roots `y_i ^ d = z_i`). The named hypothesis `Singularity.T2TieRational.TameRootChange p r` holds. The field `L'` is `k(y, θ₀)^h`. The proof applies `tameRootChange_core` to the Laurent monomials in `z` and in `y`. -/
theorem tameRootChange_holds : TameRootChange.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD ϖ _ hglb d hd0 _ y hy
  classical
  have hz0 : ∀ i, z i ≠ 0 := fun i =>
    (T1DominanceInputs.algebraicIndependent_of_isCoordinate hC).ne_zero i
  have hy0 : ∀ i, y i ≠ 0 := fun i h => hz0 i (by rw [← hy i, h, zero_pow hd0.ne'])
  have hyfree : HasFreeValues W y := hasFreeValues_of_pow_eq_self hz hy
  set ψ := T1OddPart.monomialHom z hz0 with hψdef
  set ψ' := T1OddPart.monomialHom y hy0 with hψ'def
  have hψ'u : ∀ u, ψ' u ^ d = ψ u := fun u => Units.ext (by
    rw [Units.val_pow_eq_pow_val, hψ'def, hψdef, T1OddPart.coe_monomialHom,
      T1OddPart.coe_monomialHom]
    simpa using laurentMonomial_pow_eq (RingHom.id Ω) hy (Multiplicative.toAdd u))
  have h1ψ' : ∀ u, W.valuation (ψ' u : Ω) = 1 → u = 1 := fun u hu => by
    rw [hψ'def, T1OddPart.coe_monomialHom] at hu
    exact Multiplicative.toAdd.injective ((hyfree _ hu).trans toAdd_one.symm)
  set B := henselization W.valuation (adjoin k (Set.range z)) with hB
  set B' := henselization W.valuation (adjoin k (Set.range y)) with hB'
  have hψB : ∀ u, (ψ u : Ω) ∈ B := fun u => by
    rw [hψdef, T1OddPart.coe_monomialHom]
    exact T1OddPart.laurentMonomial_mem (fun i =>
      (isHenselizationIn_henselization W.valuation _).le (subset_adjoin k _ ⟨i, rfl⟩)) _
  have hψ'B' : ∀ u, (ψ' u : Ω) ∈ B' := fun u => by
    rw [hψ'def, T1OddPart.coe_monomialHom]
    exact T1OddPart.laurentMonomial_mem (fun i =>
      (isHenselizationIn_henselization W.valuation _).le (subset_adjoin k _ ⟨i, rfl⟩)) _
  have hBv : ∀ b ∈ B, b ≠ 0 → ∃ u, W.valuation (ψ u : Ω) = W.valuation b := by
    intro b hb hb0
    obtain ⟨m, hm⟩ :=
      T1DominanceInputs.baseValues_holds p r k K Ω V W hS z L θ₀ θ hz hC hD b hb hb0
    refine ⟨Multiplicative.ofAdd m, ?_⟩
    rw [hψdef, T1OddPart.coe_monomialHom, toAdd_ofAdd]
    exact hm.symm
  have hψE : ∀ E : IntermediateField k Ω, (∀ u, (ψ u : Ω) ∈ E) → ∀ u, (ψ' u : Ω) ^ d ∈ E :=
    fun E hE u => by rw [← Units.val_pow_eq_pow_val, hψ'u]; exact hE u
  have hyY : ∀ i, y i ∈ adjoin k (Set.range fun u => (ψ' u : Ω)) := fun i => by
    rw [hψ'def, T1OddPart.adjoin_range_monomialHom hy0]
    exact subset_adjoin k _ ⟨i, rfl⟩
  have hBhens : IsHenselianIn W.valuation B := (isHenselizationIn_henselization _ _).isHenselianIn
  have hLhens : IsHenselianIn W.valuation L := T1DefectStep.isHenselianIn_of_isCoordinate hC
  have hBL : B ≤ L := T1DefectStep.base_le_of_isCoordinate hC
  have hθ₀L : θ₀ ∈ L := hC.mem
  have hBB' : B ≤ B' := by
    refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
      (isHenselizationIn_henselization W.valuation _).isHenselianIn ?_
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [← hy i]
    exact (isHenselizationIn_henselization W.valuation _).le
      (pow_mem (subset_adjoin k (Set.range y) ⟨i, rfl⟩) d)
  have hB'Y : B' ≤ B ⊔ adjoin k (Set.range fun u => (ψ' u : Ω)) := by
    refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
      (isHenselianIn_sup_range hBhens hd0 (hψE _ hψB)) ?_
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (le_sup_right : adjoin k _ ≤ B ⊔ _) (hyY i)
  set L' := henselization W.valuation (adjoin k (insert θ₀ (Set.range y))) with hL'
  have hL'hens : IsHenselianIn W.valuation L' :=
    (isHenselizationIn_henselization _ _).isHenselianIn
  have hθ₀L' : θ₀ ∈ L' :=
    (isHenselizationIn_henselization W.valuation _).le (subset_adjoin k _ (Set.mem_insert _ _))
  have hyL' : ∀ i, y i ∈ L' := fun i => (isHenselizationIn_henselization W.valuation _).le
    (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hB'L' : B' ≤ L' :=
    (isHenselizationIn_henselization _ _).mono (adjoin.mono k _ _ (Set.subset_insert _ _))
      (isHenselizationIn_henselization _ _)
  have hLL' : L ≤ L' := by
    rw [← hC.henselization_eq]
    refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hL'hens ?_
    rw [adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hθ₀L'
    · rw [← hy i]
      exact pow_mem (hyL' i) d
  have hL'Y : L' ≤ L ⊔ adjoin k (Set.range fun u => (ψ' u : Ω)) := by
    refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
      (isHenselianIn_sup_range hLhens hd0 (hψE _ fun u => hBL (hψB u))) ?_
    rw [adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact (le_sup_left : L ≤ L ⊔ _) hθ₀L
    · exact (le_sup_right : adjoin k _ ≤ L ⊔ _) (hyY i)
  have hLv' := valuation_root_of_immediate hBv hC.value
  obtain ⟨hval, hres, hD'⟩ := tameRootChange_core hd0 hψ'u h1ψ' hψB hBv hBB' hψ'B' hBL
    hC.value hC.residue hD hLL' hB'L' hL'Y
  -- The algebraic independence of `θ₀, y_1, ..., y_r`.
  have hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim θ₀ y) := by
    refine T1ChainTameDescent.algebraicIndependent_of_isAlgebraic hC.algebraicIndependent ?_
    rintro (_ | i)
    · exact T1ChainTameDescent.isAlgebraic_of_mem (Algebra.subset_adjoin ⟨none, rfl⟩)
    · show IsAlgebraic _ (z i)
      rw [← hy i]
      exact T1ChainTameDescent.isAlgebraic_of_mem
        (pow_mem (Algebra.subset_adjoin ⟨some i, rfl⟩) d)
  obtain ⟨w, hw0, hw⟩ := hC.distance
  refine ⟨L', hLL', ⟨hind, rfl, hval, hres, ⟨w, hw0, fun b hb => ?_⟩⟩, hD', ?_⟩
  · exact le_valuation_sub hd0 hψ'u h1ψ' hψB hBv hBL hLv' hB'Y hθ₀L hw hb
  · exact isGLB_of_le_sup hd0 hψ'u h1ψ' hψB hBv hBL hLv' hBB' hB'Y hθ₀L hglb

/-- **The tie theorem in the rational case for Target T2** (Volume 9, Theorem 5.3.7 of the handbook, in the top form, with Step 0 of Theorem 4.4.2). The named hypothesis `Singularity.T2CaseOneRational.UnionTieRational p r` holds. -/
theorem unionTieRational_holds : T2CaseOneRational.UnionTieRational.{u} p r :=
  unionTieRational_of_unionTameRootChange unionTameRootChange_holds

/-- **The tie theorem in the rational case for Target T1** (Volume 9, Theorem 4.4.2 of the handbook, in the top form, with Step 0). The named hypothesis `Singularity.T2CaseOneRational.TieRational p r` holds. -/
theorem tieRational_holds : T2CaseOneRational.TieRational.{u} p r :=
  tieRational_of_tameRootChange tameRootChange_holds

end Hypotheses

end Singularity.T2TameRootChange
