/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DescentAssembly
import Singularity.Valuation.T1ZeroDistanceData

/-!
# One defect step of the chain for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). It reduces the hypothesis `Singularity.T1DescentAssembly.DefectStep` of `Singularity.Valuation.T1DescentAssembly` (Volume 9, Proposition 4.5.12 of the handbook) to the conclusion of the dominant index theorem (Theorem 4.4.4) and proves the rest of the proposition.

## The setting

Let `B = k(z)^h` be a henselian monomial base in an algebraically closed field `Ω` with a valuation `w`. Let `θ₀` be a coordinate of `L` over `B` (`Singularity.T1DescentAssembly.IsCoordinate`), and let `L(θ)/L` be an Artin-Schreier defect step (`Singularity.T1DescentAssembly.IsDefectStep`). Proposition 4.5.12 gives `c ∈ L` and `f₁ ∈ B[X]` with `θ^p - θ - ℘(c) = f₁(θ₀)` and the dominant index `J(f₁) = 1`. Then `θ - c` is a coordinate of `L(θ)` over `B`.

The dominant index is defined at the distance `δ` of `θ₀` to `B`, a real number. Write `β_j = w(f_j(θ₀))` for the Hasse derivatives `f_j` of `f₁`. In multiplicative notation, `J(f₁) = 1` says that `β_j δ^(j - 1) < β_1` for each `j ≥ 2`. There are finitely many `j`, and the values `w(θ₀ - a)` with `a ∈ B` decrease to `δ`. So `J(f₁) = 1` holds if and only if there is `a ∈ B` with

`w(f_j(θ₀)) * w(θ₀ - a)^(j - 1) < w(f_1(θ₀))` for each `2 ≤ j ≤ deg f₁`.

This is the point form of the dominance. It is the hypothesis of the swap `Singularity.mem_of_isHenselianIn_of_dominantIndex_one`, with `ρ = w(θ₀ - a)`.

## Main definitions

* `DominantRepresentative p r`: the first part of Proposition 4.5.12. There are `c ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)`, `g_1(θ₀) ≠ 0` and the dominance in point form.
* `DominanceAtValue p r`: the same statement, in the form of the conclusion of kernel 13 (`Singularity.exists_dominantIndex_one_of_descent_of_radical_of_artinSchreierRep`), for the instances where the greatest lower bound `ℓ` of the values `w(θ₀ - b)` with `b ∈ B` exists and is a value of `B`. These are the conditions `hglb` and `hval` of the kernel.
* `DominanceOffValue p r`: the point form for the other instances.

## Main results

* `isCoordinate_sup_of_dominant`: the second part of Proposition 4.5.12. If `c` and `g` are as in `DominantRepresentative`, then `θ - c` is a coordinate of `L(θ)` over `B`.
* `exists_isLinearlyDominant_map_of_artinSchreierRep`: the conclusion of kernel 13 for a field `N` in `Ω` gives the conclusion of `DominanceAtValue`.
* `exists_point_of_isGLB`: if `ℓ ≠ 0` is the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B`, then strict linear dominance at `ℓ` (`Singularity.IsLinearlyDominant`, the conclusion of kernel 13) gives the dominance in point form.
* `defectStep_of_dominantRepresentative`: `DominantRepresentative p r` implies `DefectStep p r`.
* `dominantRepresentative_of_dominance`: `DominanceAtValue p r` and `DominanceOffValue p r` imply `DominantRepresentative p r`.
* `defectStep_of_dominance`: `DominanceAtValue p r` and `DominanceOffValue p r` imply `DefectStep p r`.

## The proof

Put `θ' = θ - c` and `u = ℘(θ')`, so `u = g(θ₀) ∈ L`.

* The henselization. The field `L(θ)` contains `θ'` and `z`. It is henselian, because it is algebraic over the henselian field `L` (`Singularity.isHenselianIn_sup_adjoin`). Let `E` be a henselian field that contains `θ'` and `z`. Then `E` contains `B`, and `g(θ₀) = ℘(θ') ∈ E`. The swap gives `θ₀ ∈ E`. So `E` contains `L = k(z, θ₀)^h` and `θ = θ' + c`. Thus `L(θ)` is the henselization of `k(z, θ')`.
* The values and the residues. `L(θ)/L` and `L/B` are immediate, so `L(θ)/B` is immediate.
* The distance. The element `θ'` is not in `L`, and `℘(θ') ∈ L`. The field `L` is henselian, so `θ'` has a conjugate `θ'' ≠ θ'` over `L`, and `d = θ'' - θ'` satisfies `d^p = d`. So `w(d) = 1`. Conjugates over a henselian field have the same values (`Singularity.valuation_aeval_eq_of_isConjRoot`), so `w(θ'' - b) = w(θ' - b)` for `b ∈ L`. Then `1 = w(d) ≤ max (w(θ'' - b), w(θ' - b)) = w(θ' - b)`. So the distance of `θ'` to `L`, and to `B ⊆ L`, is finite, with the bound `y = 1`.
* The algebraic independence. Suppose that `θ'` is algebraic over `k(z)`. Let `C` be the algebraic closure of `k(z)` in `Ω`. Then `k(z, θ') ⊆ C`. The element `θ₀ ∈ L(θ)` is separable over `k(z, θ')`, because the henselization is in the separable closure. So `θ₀` is algebraic over `C`, and so over `k(z)`. This is not true, because `z, θ₀` are algebraically independent over `k`.

For the reduction to kernel 13: let `ℓ ≠ 0` be the greatest lower bound of the values `w(θ₀ - b)`. Strict linear dominance at `ℓ` says `β_j ℓ^j < β_1 ℓ` for `j ≥ 2`. Let `m < β_1` be the largest of the numbers `β_j ℓ^(j - 1)` with `2 ≤ j ≤ D`. The normalized values `w(θ₀ - b) / ℓ` are at least `1` and come near `1`. So there is `b` with `(w(θ₀ - b) / ℓ)^(2^D) < β_1 / m` (`Singularity.exists_pow_two_pow_lt`). Then `β_j w(θ₀ - b)^(j - 1) ≤ m (w(θ₀ - b) / ℓ)^(2^D) < β_1`.

## What is not proved

* `DominantRepresentative` is the content of Theorem 4.4.4 (the dominant index theorem) over the henselian monomial base `B`, transported by steps (a) to (d) and (f) of the proof of Proposition 4.5.12. This file does not prove it.
* The split into `DominanceAtValue` and `DominanceOffValue` is a case split, and both parts are hypotheses. Kernel 13 gives the conclusion of `DominanceAtValue` from its own hypotheses. These are not proved here. The distance `δ` need not be a value of `Ω` (Volume 9, Section 4.2, the coordinate, the example with `δ = √3`). Then the greatest lower bound `ℓ` does not exist in the value group, and kernel 13 does not apply. This is why `hglb` and `hval` are preconditions of `DominanceAtValue` and not separate hypotheses.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Proposition 4.5.12, Theorem 4.4.4, Definition 4.2.3 and Lemma 4.5.10.
* The transcript of Target T1, Section 11 (the henselian coordinate swap).
-/

namespace Singularity.T1DefectStep

open Polynomial IntermediateField T1DescentAssembly

universe u

section Coordinate

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {W : ValuationSubring Ω} {n : ℕ} {z : Fin n → Ω} {L : IntermediateField k Ω} {θ₀ θ : Ω}
  {p : ℕ}

/-- The field of a coordinate is henselian. -/
theorem isHenselianIn_of_isCoordinate (hC : IsCoordinate k W z L θ₀) :
    IsHenselianIn W.valuation L := by
  rw [← hC.henselization_eq]
  exact (isHenselizationIn_henselization W.valuation _).isHenselianIn

/-- The elements `z_i` lie in the base `B = k(z)^h`. -/
theorem mem_base (i : Fin n) : z i ∈ henselization W.valuation (adjoin k (Set.range z)) :=
  (isHenselizationIn_henselization W.valuation _).le (subset_adjoin k _ ⟨i, rfl⟩)

/-- The base `B = k(z)^h` lies in the field `L` of a coordinate. -/
theorem base_le_of_isCoordinate (hC : IsCoordinate k W z L θ₀) :
    henselization W.valuation (adjoin k (Set.range z)) ≤ L := by
  refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn L
    (isHenselianIn_of_isCoordinate hC) ?_
  rw [← hC.henselization_eq]
  refine (adjoin_le_iff.2 fun x hx => ?_).trans (isHenselizationIn_henselization W.valuation _).le
  exact subset_adjoin k _ (Set.mem_insert_of_mem θ₀ hx)

omit [IsAlgClosed Ω] in
/-- The characteristic `p` of a defect step is a prime number. If `p = 0`, then `θ^p - θ = 1 - θ`, and `θ ∈ L`. -/
theorem prime_of_isDefectStep [CharP k p] {L : IntermediateField k Ω}
    (hD : IsDefectStep p k W L θ) : p.Prime := by
  rcases CharP.char_is_prime_or_zero k p with hp | hp
  · exact hp
  · subst hp
    refine absurd ?_ hD.not_mem
    have h := sub_mem (one_mem L) hD.artinSchreier
    rwa [pow_zero, sub_sub_cancel] at h

omit [IsAlgClosed Ω] in
/-- **The values.** Let `θ₀` be a coordinate of `L` over `B` and let `L(θ)/L` be a defect step. Then each value of `L(θ)` is a value of `B`. -/
theorem value_of_isDefectStep (hC : IsCoordinate k W z L θ₀) (hD : IsDefectStep p k W L θ) :
    ∀ u ∈ L ⊔ adjoin k {θ}, u ≠ 0 →
      ∃ b ∈ henselization W.valuation (adjoin k (Set.range z)),
        W.valuation u = W.valuation b := by
  intro u hu hu0
  obtain ⟨b₁, hb₁, h₁⟩ := hD.value u hu hu0
  have hb₁0 : b₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.zero_iff] at h₁
    exact hu0 h₁
  obtain ⟨b, hb, h⟩ := hC.value b₁ hb₁ hb₁0
  exact ⟨b, hb, h₁.trans h⟩

omit [IsAlgClosed Ω] in
/-- **The residues.** Let `θ₀` be a coordinate of `L` over `B` and let `L(θ)/L` be a defect step. Then each residue of `L(θ)` is a residue of `B`. -/
theorem residue_of_isDefectStep (hC : IsCoordinate k W z L θ₀) (hD : IsDefectStep p k W L θ) :
    ∀ u ∈ L ⊔ adjoin k {θ}, W.valuation u = 1 →
      ∃ b ∈ henselization W.valuation (adjoin k (Set.range z)),
        W.valuation (u - b) < 1 := by
  intro u hu hu1
  obtain ⟨b₁, hb₁, h₁⟩ := hD.residue u hu hu1
  have hb₁1 : W.valuation b₁ = 1 := by
    rw [← hu1]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rwa [Valuation.map_sub_swap, hu1]
  obtain ⟨b, hb, h⟩ := hC.residue b₁ hb₁ hb₁1
  refine ⟨b, hb, ?_⟩
  have he : u - b = (u - b₁) + (b₁ - b) := by ring
  rw [he]
  exact Valuation.map_add_lt _ h₁ h

/-- **The distance of an Artin-Schreier generator.** Let `L` be henselian, let `θ' ∉ L` with `θ'^p - θ' ∈ L`, in characteristic `p`. Then `w(θ' - b) ≥ 1` for each `b ∈ L`. In additive notation, `v(θ' - b) ≤ 0`. The proof uses a conjugate `θ'' ≠ θ'` of `θ'` over `L`: the difference `θ'' - θ'` has the value `1`, and `θ'' - b` and `θ' - b` have the same value. -/
theorem one_le_valuation_sub [CharP k p] (hp : p.Prime) (hL : IsHenselianIn W.valuation L)
    {θ' : Ω} (hAS : θ' ^ p - θ' ∈ L) (hnot : θ' ∉ L) :
    ∀ b ∈ L, 1 ≤ W.valuation (θ' - b) := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : Fact p.Prime := ⟨hp⟩
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap L Ω)) := hL
  set u : L := ⟨θ' ^ p - θ', hAS⟩ with hu
  have hc : aeval θ' (X ^ p - X : L[X]) = algebraMap L Ω u := by simp [u]
  have hder : aeval θ' (derivative (X ^ p - X : L[X])) ≠ 0 := by
    simp [derivative_X_pow, CharP.cast_eq_zero]
  have hsep : IsSeparable L θ' := isSeparable_of_aeval_eq_algebraMap _ hc hder
  have hbot : θ' ∉ (⊥ : Subalgebra L Ω) := by
    intro hm
    obtain ⟨x, hx⟩ := Algebra.mem_bot.1 hm
    exact hnot (hx ▸ x.2)
  obtain ⟨y, hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hsep (IsAlgClosed.splits _)).1 hbot
  have hy : y ^ p - y = θ' ^ p - θ' := by
    have h0 : aeval θ' (X ^ p - X - C u : L[X]) = 0 := by simp [u]
    obtain ⟨q, hq⟩ := minpoly.dvd L θ' h0
    have h1 : aeval y (X ^ p - X - C u : L[X]) = 0 := by
      rw [hq, map_mul, hconj.aeval_eq_zero, zero_mul]
    simpa [u, sub_eq_zero] using h1
  set d := y - θ' with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hdp : d ^ p = d := by
    rw [hd, sub_pow_char]
    linear_combination hy
  have hdp1 : d ^ (p - 1) = 1 := by
    have h : d ^ (p - 1) * d = 1 * d := by
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp.one_lt.le, hdp]
    exact mul_right_cancel₀ hd0 h
  have hwd : W.valuation d = 1 := by
    have h := congrArg W.valuation hdp1
    rw [map_pow, map_one] at h
    have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
    rcases lt_trichotomy (W.valuation d) 1 with h1 | h1 | h1
    · exact absurd h (pow_lt_one₀ zero_le h1 hp1).ne
    · exact h1
    · exact absurd h (one_lt_pow₀ h1 hp1).ne'
  intro b hb
  have heq : W.valuation (y - b) = W.valuation (θ' - b) := by
    have h := valuation_aeval_eq_of_isConjRoot W.valuation hsep (IsAlgClosed.splits _) hconj
      (X - C (⟨b, hb⟩ : L))
    simpa using h
  calc (1 : W.ValueGroup) = W.valuation d := hwd.symm
    _ = W.valuation ((y - b) - (θ' - b)) := by rw [hd]; ring_nf
    _ ≤ max (W.valuation (y - b)) (W.valuation (θ' - b)) := Valuation.map_sub _ _ _
    _ = W.valuation (θ' - b) := by rw [heq, max_self]

/-- **The henselization.** Let `θ₀` be a coordinate of `L` over `B`, let `L(θ)/L` be a defect step, let `c ∈ L`, and let `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` and the dominance in point form. Then `L(θ)` is the henselization of `k(z, θ - c)`. -/
theorem henselization_eq_sup_of_dominant (hC : IsCoordinate k W z L θ₀)
    (hD : IsDefectStep p k W L θ) (hp : 2 ≤ p) {c : Ω} (hc : c ∈ L)
    {g : (henselization W.valuation (adjoin k (Set.range z)))[X]}
    (hg : aeval θ₀ g = (θ - c) ^ p - (θ - c)) (hB : aeval θ₀ (hasseDeriv 1 g) ≠ 0)
    {a : henselization W.valuation (adjoin k (Set.range z))}
    (hdom : ∀ j ∈ Finset.Icc 2 g.natDegree,
      W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - a) ^ (j - 1) <
        W.valuation (aeval θ₀ (hasseDeriv 1 g))) :
    henselization W.valuation (adjoin k (insert (θ - c) (Set.range z))) = L ⊔ adjoin k {θ} := by
  have hL := isHenselianIn_of_isCoordinate hC
  have hBL := base_le_of_isCoordinate hC
  rw [henselization_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [adjoin_le_iff]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact sub_mem ((le_sup_right : adjoin k {θ} ≤ L ⊔ adjoin k {θ}) (mem_adjoin_simple_self k θ))
        ((le_sup_left : L ≤ L ⊔ adjoin k {θ}) hc)
    · exact (le_sup_left : L ≤ L ⊔ adjoin k {θ}) (hBL (mem_base i))
  · refine isHenselianIn_sup_adjoin W.valuation hL ?_
    refine isAlgebraic_of_aeval_eq_mem (X ^ p - X : k[X]) ?_ hD.artinSchreier (by simp)
    rw [natDegree_X_pow_sub_X hp]
    omega
  · intro E hE hFE
    have hθ'E : θ - c ∈ E := hFE (subset_adjoin k _ (Set.mem_insert _ _))
    have hzE : adjoin k (Set.range z) ≤ E :=
      (adjoin_le_iff.2 fun x hx => subset_adjoin k _ (Set.mem_insert_of_mem _ hx)).trans hFE
    have hBE : henselization W.valuation (adjoin k (Set.range z)) ≤ E :=
      (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn E hE hzE
    have hE' : IsHenselianIn W.valuation (extendScalars hBE) := hE
    have hθ₀E : θ₀ ∈ E := by
      refine mem_of_isHenselianIn_of_dominantIndex_one W.valuation g hB hdom (le_of_eq rfl) hE' ?_
      change aeval θ₀ g ∈ E
      rw [hg]
      exact sub_mem (pow_mem hθ'E p) hθ'E
    have hLE : L ≤ E := by
      rw [← hC.henselization_eq]
      refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn E hE ?_
      rw [adjoin_le_iff]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact hθ₀E
      · exact hBE (mem_base i)
    refine sup_le hLE (adjoin_simple_le_iff.2 ?_)
    have h := add_mem hθ'E (hLE hc)
    rwa [sub_add_cancel] at h

omit [IsAlgClosed Ω] in
/-- **The algebraic independence.** Let `θ₀` be a coordinate of `L` over `B`. If `θ₀` lies in the henselization of `k(z, θ')`, then `z, θ'` are algebraically independent over `k`. -/
theorem algebraicIndependent_of_mem_henselization (hC : IsCoordinate k W z L θ₀) {θ' : Ω}
    (hθ₀ : θ₀ ∈ henselization W.valuation (adjoin k (insert θ' (Set.range z)))) :
    AlgebraicIndependent k (fun o : Option (Fin n) => o.elim θ' z) := by
  have h0 := AlgebraicIndependent.option_iff.1 hC.algebraicIndependent
  refine AlgebraicIndependent.option_iff.2 ⟨h0.1, ?_⟩
  rw [← IntermediateField.transcendental_adjoin_iff]
  intro halg
  apply IntermediateField.transcendental_adjoin_iff.2 h0.2
  set F₀ := adjoin k (Set.range z) with hF₀
  set F := adjoin k (insert θ' (Set.range z)) with hF
  set A := algebraicClosure F₀ Ω with hA
  have hle : ∀ x ∈ F, x ∈ A := by
    have h : F ≤ A.restrictScalars k := by
      rw [hF, adjoin_le_iff]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact mem_algebraicClosure_iff.2 halg
      · exact mem_algebraicClosure_iff.2
          (isAlgebraic_algebraMap (⟨z i, subset_adjoin k _ ⟨i, rfl⟩⟩ : F₀))
    exact fun x hx => h hx
  have hsep : IsAlgebraic F θ₀ :=
    (mem_separableClosure_iff.1
      (henselizationOver_le_separableClosure (F := F) W.valuation.valuationSubring hθ₀)).isIntegral.isAlgebraic
  let φ : F →+* A :=
    { toFun := fun x => ⟨x, hle x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra F A := φ.toAlgebra
  have : IsScalarTower F A Ω := .of_algebraMap_eq fun _ => rfl
  have hφ : Function.Injective (algebraMap F A) := fun x y h =>
    Subtype.ext (congrArg (fun a : A => (a : Ω)) h)
  have hA' : IsAlgebraic A θ₀ := hsep.extendScalars hφ
  have hmem : θ₀ ∈ algebraicClosure A Ω := mem_algebraicClosure_iff.2 hA'
  rw [algebraicClosure.algebraicClosure_eq_bot, mem_bot] at hmem
  obtain ⟨x, rfl⟩ := hmem
  exact mem_algebraicClosure_iff.1 x.2

/-- **One defect step from a dominant representative** (Volume 9, Proposition 4.5.12, the second part). Let `θ₀` be a coordinate of `L` over `B = k(z)^h`, and let `L(θ)/L` be a defect step. Let `c ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)`, `g_1(θ₀) ≠ 0`, and `w(g_j(θ₀)) w(θ₀ - a)^(j - 1) < w(g_1(θ₀))` for `2 ≤ j ≤ deg g` and some `a ∈ B`. Then `θ - c` is a coordinate of `L(θ)` over `B`. -/
theorem isCoordinate_sup_of_dominant [CharP k p] (hC : IsCoordinate k W z L θ₀)
    (hD : IsDefectStep p k W L θ) {c : Ω} (hc : c ∈ L)
    {g : (henselization W.valuation (adjoin k (Set.range z)))[X]}
    (hg : aeval θ₀ g = (θ - c) ^ p - (θ - c)) (hB : aeval θ₀ (hasseDeriv 1 g) ≠ 0)
    {a : henselization W.valuation (adjoin k (Set.range z))}
    (hdom : ∀ j ∈ Finset.Icc 2 g.natDegree,
      W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - a) ^ (j - 1) <
        W.valuation (aeval θ₀ (hasseDeriv 1 g))) :
    IsCoordinate k W z (L ⊔ adjoin k {θ}) (θ - c) := by
  have hp := prime_of_isDefectStep hD
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hH := henselization_eq_sup_of_dominant hC hD hp.two_le hc hg hB hdom
  have hAS : (θ - c) ^ p - (θ - c) ∈ L := by
    have h := sub_mem hD.artinSchreier (sub_mem (pow_mem hc p) hc)
    rw [sub_pow_char]
    convert h using 1
    ring
  have hnot : θ - c ∉ L := fun h => hD.not_mem (by simpa using add_mem h hc)
  refine ⟨?_, hH, value_of_isDefectStep hC hD, residue_of_isDefectStep hC hD, ?_⟩
  · refine algebraicIndependent_of_mem_henselization hC ?_
    rw [hH]
    exact (le_sup_left : L ≤ L ⊔ adjoin k {θ}) hC.mem
  · refine ⟨1, one_ne_zero, fun b hb => ?_⟩
    rw [map_one]
    exact one_le_valuation_sub hp (isHenselianIn_of_isCoordinate hC) hAS hnot b
      (base_le_of_isCoordinate hC hb)

end Coordinate

section Point

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- **From the greatest lower bound to a point.** Let `ℓ ≠ 0` be the greatest lower bound of the values `w(t - a)` with `a ∈ K`, and let `g ∈ K[X]` be strictly linearly dominant at `ℓ`. Then `g_1(t) ≠ 0`, and there is `a ∈ K` with `w(g_j(t)) w(t - a)^(j - 1) < w(g_1(t))` for `2 ≤ j ≤ deg g`. -/
theorem exists_point_of_isGLB (w : Valuation Ω Γ₀) {t : Ω} {ℓ : Γ₀} (hℓ0 : ℓ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => w (t - algebraMap K Ω a)) ℓ) (g : K[X])
    (hdom : IsLinearlyDominant w t ℓ (g.map (algebraMap K Ω))) :
    aeval t (hasseDeriv 1 g) ≠ 0 ∧ ∃ a : K, ∀ j ∈ Finset.Icc 2 g.natDegree,
      w (aeval t (hasseDeriv j g)) * w (t - algebraMap K Ω a) ^ (j - 1) <
        w (aeval t (hasseDeriv 1 g)) := by
  have hℓ : 0 < ℓ := zero_lt_iff.2 hℓ0
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → Γ₀, ∀ j, w (aeval t (hasseDeriv j g)) = β j := ⟨_, fun _ => rfl⟩
  simp only [hβ]
  have hw : ∀ j, endpointWeight w t ℓ (g.map (algebraMap K Ω)) j = β j * ℓ ^ j := fun j => by
    rw [endpointWeight, hasseDeriv_map, eval_map_algebraMap, hβ]
  have hdom' : ∀ j, 2 ≤ j → β j * ℓ ^ (j - 1) < β 1 := by
    intro j hj
    have h := hdom j hj
    rw [hw, hw, pow_one] at h
    have he : ℓ ^ j = ℓ ^ (j - 1) * ℓ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
    rw [he, ← mul_assoc] at h
    exact lt_of_mul_lt_mul_right' h
  have hβ1 : β 1 ≠ 0 := by
    intro h0
    have h := hdom' 2 le_rfl
    rw [h0] at h
    exact not_lt_zero h
  refine ⟨fun h0 => hβ1 (by rw [← hβ, h0, map_zero]), ?_⟩
  by_cases hD : g.natDegree < 2
  · exact ⟨0, fun j hj => by have := Finset.mem_Icc.1 hj; omega⟩
  push Not at hD
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.Icc 2 g.natDegree)
    (fun j => β j * ℓ ^ (j - 1)) ⟨2, Finset.mem_Icc.2 ⟨le_rfl, hD⟩⟩
  set m := β j₀ * ℓ ^ (j₀ - 1) with hm
  have hm1 : m < β 1 := hdom' j₀ (Finset.mem_Icc.1 hj₀).1
  rcases eq_or_ne m 0 with hm0 | hm0
  · refine ⟨0, fun j hj => ?_⟩
    have h1 : β j * ℓ ^ (j - 1) = 0 := le_antisymm (hm0 ▸ hmax j hj) zero_le
    rw [(mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ hℓ0), zero_mul]
    exact zero_lt_iff.2 hβ1
  have hmpos : 0 < m := zero_lt_iff.2 hm0
  -- The normalized values `w(t - a) / ℓ` are at least `1`, and their infimum is `1`.
  have h1 : ∀ y ∈ Set.range fun a : K => w (t - algebraMap K Ω a) * ℓ⁻¹, 1 ≤ y := by
    rintro _ ⟨a, rfl⟩
    rw [le_mul_inv_iff₀ hℓ, one_mul]
    exact hglb.1 (Set.mem_range_self a)
  have hS : ∀ x, 1 < x →
      ∃ y ∈ Set.range fun a : K => w (t - algebraMap K Ω a) * ℓ⁻¹, y < x := by
    intro x hx
    have hlt' : ℓ < x * ℓ := by simpa only [one_mul] using mul_lt_mul_of_pos_right hx hℓ
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (isGLB_lt_iff hglb).1 hlt'
    exact ⟨_, ⟨a, rfl⟩, by rwa [mul_inv_lt_iff₀ hℓ]⟩
  have hx : 1 < β 1 * m⁻¹ := by rwa [lt_mul_inv_iff₀ hmpos, one_mul]
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_pow_two_pow_lt h1 hS g.natDegree hx
  refine ⟨a, fun j hj => ?_⟩
  obtain ⟨hj2, hjD⟩ := Finset.mem_Icc.1 hj
  have hy1 : 1 ≤ w (t - algebraMap K Ω a) * ℓ⁻¹ := h1 _ ⟨a, rfl⟩
  have hwy : w (t - algebraMap K Ω a) = w (t - algebraMap K Ω a) * ℓ⁻¹ * ℓ :=
    (inv_mul_cancel_right₀ hℓ0 _).symm
  have hle : (w (t - algebraMap K Ω a) * ℓ⁻¹) ^ (j - 1) ≤
      (w (t - algebraMap K Ω a) * ℓ⁻¹) ^ 2 ^ g.natDegree :=
    pow_le_pow_right₀ hy1 (by have := Nat.lt_two_pow_self (n := g.natDegree); omega)
  calc β j * w (t - algebraMap K Ω a) ^ (j - 1)
        = β j * ℓ ^ (j - 1) * (w (t - algebraMap K Ω a) * ℓ⁻¹) ^ (j - 1) := by
          conv_lhs => rw [hwy, mul_pow]
          ac_rfl
    _ ≤ m * (w (t - algebraMap K Ω a) * ℓ⁻¹) ^ 2 ^ g.natDegree := mul_le_mul' (hmax j hj) hle
    _ < m * (β 1 * m⁻¹) := mul_lt_mul_of_pos_left ha hmpos
    _ = β 1 := by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hm0, mul_one]

/-- **The conclusion of kernel 13 in `Ω`.** Let `f ∈ N[X]` be an Artin-Schreier representative over `K` of `z` at `t` (`Singularity.artinSchreierRep`), strictly linearly dominant at `ℓ` for the restriction of `w` to `N`. Then `f = g` for some `g ∈ K[X]`, `g(t) = z - ℘(s)` for some `s ∈ N`, and `g` is strictly linearly dominant at `ℓ` for `w`. This reads the conclusion of `Singularity.exists_dominantIndex_one_of_descent_of_radical_of_artinSchreierRep` in `Ω`, in the form of `Singularity.T1DefectStep.DominanceAtValue`. -/
theorem exists_isLinearlyDominant_map_of_artinSchreierRep {N : Type*} [Field N] [Algebra K N]
    [Algebra N Ω] [IsScalarTower K N Ω] (w : Valuation Ω Γ₀) {p : ℕ} {t z : N} {ℓ : Γ₀}
    {f : N[X]} (hf : f ∈ artinSchreierRep K p t z)
    (hdom : IsLinearlyDominant (w.comap (algebraMap N Ω)) t ℓ f) :
    ∃ s : N, ∃ g : K[X], aeval (algebraMap N Ω t) g = algebraMap N Ω (z - (s ^ p - s)) ∧
      IsLinearlyDominant w (algebraMap N Ω t) ℓ (g.map (algebraMap K Ω)) := by
  obtain ⟨⟨g, rfl⟩, s, hs⟩ := hf
  refine ⟨s, g, ?_, fun j hj => ?_⟩
  · rw [← hs, eval_map_algebraMap, aeval_algebraMap_apply]
  · have h := hdom j hj
    simp only [endpointWeight, Valuation.comap_apply, hasseDeriv_map, eval_map_algebraMap,
      aeval_algebraMap_apply] at h ⊢
    exact h

end Point

section Hypotheses

/-- **The dominant representative** (Volume 9, Proposition 4.5.12, the first part, from Theorem 4.4.4). Let `θ₀` be a coordinate of `L` over `B = k(z)^h` and let `L(θ)/L` be a defect step. Then there are `c ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` and the dominant index `J(g) = 1`, in point form: `g_1(θ₀) ≠ 0`, and there is `a ∈ B` with `w(g_j(θ₀)) w(θ₀ - a)^(j - 1) < w(g_1(θ₀))` for `2 ≤ j ≤ deg g`. The handbook writes `g - ℘(c) = f_1(W)` with `℘(θ) = g`. In characteristic `p`, `℘(θ) - ℘(c) = ℘(θ - c)`. -/
def DominantRepresentative (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        ∃ c ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
          aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧ aeval θ₀ (hasseDeriv 1 g) ≠ 0 ∧
          ∃ a : henselization W.valuation (adjoin k (Set.range z)),
            ∀ j ∈ Finset.Icc 2 g.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - a) ^ (j - 1) <
                W.valuation (aeval θ₀ (hasseDeriv 1 g))

/-- **The dominance at a value** (Volume 9, Theorem 4.4.4, in the form of kernel 13). This is `DominantRepresentative` for the instances where the greatest lower bound `ℓ` of the values `w(θ₀ - b)` with `b ∈ B` exists and is the value of some `y₀ ∈ B` (the conditions `hglb` and `hval` of kernel 13). The conclusion is strict linear dominance at `ℓ` (`Singularity.IsLinearlyDominant`). It is the conclusion of `Singularity.exists_dominantIndex_one_of_descent_of_radical_of_artinSchreierRep` for `K = B`, `N = L`, `t = θ₀` and `z = θ^p - θ`, read in `Ω`. -/
def DominanceAtValue (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        ∀ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 →
          IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀) →
          ∃ c ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
            aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧
            IsLinearlyDominant W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap _ Ω))

/-- **The dominance off the values** (Volume 9, Theorem 4.4.4, the cases that kernel 13 does not cover). This is `DominantRepresentative` for the instances where no `y₀ ∈ B` has as its value the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B`. This includes the case where the distance `δ` is not in the divisible hull of the value group of `B`. -/
def DominanceOffValue (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        (∀ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 →
          ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀)) →
        ∃ c ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
          aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧ aeval θ₀ (hasseDeriv 1 g) ≠ 0 ∧
          ∃ a : henselization W.valuation (adjoin k (Set.range z)),
            ∀ j ∈ Finset.Icc 2 g.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - a) ^ (j - 1) <
                W.valuation (aeval θ₀ (hasseDeriv 1 g))

end Hypotheses

section Reduction

variable {p r : ℕ}

/-- **Proposition 4.5.12 from the dominant representative.** `DominantRepresentative p r` implies `DefectStep p r`. -/
theorem defectStep_of_dominantRepresentative (h : DominantRepresentative.{u} p r) :
    DefectStep.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD
  obtain ⟨c, hc, g, hg, hB, a, hdom⟩ := h k K Ω V W hS z L θ₀ θ hz hC hD
  exact ⟨c, hc, isCoordinate_sup_of_dominant hC hD hc hg hB hdom⟩

/-- **The case split.** `DominanceAtValue p r` and `DominanceOffValue p r` imply `DominantRepresentative p r`. In the first case, `Singularity.T1DefectStep.exists_point_of_isGLB` turns strict linear dominance at the greatest lower bound into the point form. -/
theorem dominantRepresentative_of_dominance (h₁ : DominanceAtValue.{u} p r)
    (h₂ : DominanceOffValue.{u} p r) : DominantRepresentative.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD
  by_cases h : ∃ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 ∧
      IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
        W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀)
  · obtain ⟨y₀, hy₀, hy₀0, hglb⟩ := h
    obtain ⟨c, hc, g, hg, hdom⟩ := h₁ k K Ω V W hS z L θ₀ θ hz hC hD y₀ hy₀ hy₀0 hglb
    obtain ⟨hB, a, ha⟩ :=
      exists_point_of_isGLB W.valuation ((Valuation.ne_zero_iff _).2 hy₀0) hglb g hdom
    exact ⟨c, hc, g, hg, hB, a, ha⟩
  · push Not at h
    exact h₂ k K Ω V W hS z L θ₀ θ hz hC hD h

/-- **Proposition 4.5.12 from the two cases of Theorem 4.4.4.** `DominanceAtValue p r` and `DominanceOffValue p r` imply `DefectStep p r`. -/
theorem defectStep_of_dominance (h₁ : DominanceAtValue.{u} p r)
    (h₂ : DominanceOffValue.{u} p r) : DefectStep.{u} p r :=
  defectStep_of_dominantRepresentative (dominantRepresentative_of_dominance h₁ h₂)

end Reduction

end Singularity.T1DefectStep
