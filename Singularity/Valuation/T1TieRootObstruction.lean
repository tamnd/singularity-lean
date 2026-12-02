/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1TieValue
import Singularity.Valuation.T2DistanceKernel
import Singularity.Valuation.T1Perturbation

/-!
# The root obstruction of a tie in the T1 setting

This file is part of the Lean proof of Target T1 (milestone S10, issue #509, item B5.1). It reduces the hypothesis `Singularity.T1TieValue.TieRootObstruction` (H4a, Volume 9, Theorem 4.4.2, Steps 1, 3 and 4 of the handbook) to one smaller named hypothesis, `OddPartObstruction`. This is Step 2 of Theorem 5.7.9 (the contradiction in `N'`), read over the T1 base `B = k(z)^h` with `N' = L`. The file proves all the other steps: the shift by `℘(s)`, the sign of `μ`, the exact distance of `g(θ₀)` to `B`, and the exact distance of the shifted generator to `B`.

## The setting

Let `B = k(z)^h` be a henselian monomial base in an algebraically closed field `Ω`, let `θ₀` be a coordinate of `L = B(θ₀)^h` over `B`, and let `L(θ)/L` be a defect step. Let the distance of `θ₀` to `B` be the value of `y₀ ∈ B`. Let `s ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)`, let the weight of `g` at the index `1` be the largest weight, and let this weight be the value `M` of a Laurent monomial `z ^ μ`. Let `M` not be the `p`-th power of a value of `L`. The valuations are multiplicative: a small value is a large additive value.

## Main definitions

* `OddPartObstruction p r`: Step 2 of Theorem 5.7.9 over the T1 base. Let `θ` give a defect step over `L`, and let `κ, A ∈ B` with `w(κ) < 1`, with `w(κ)` not the `p`-th power of a value of `L`, with `1 < w(κ) w(θ - b) ^ p` for each `b ∈ B`, and such that for each `ρ > 1` some `b ∈ B` has `w(κ) w(θ - b) ^ p < ρ`. Then the equation `X ^ p - X = κ (θ ^ p - θ - A)` has no root `X ∈ L`. In additive notation: `v(κ) = -μ > 0`, `-μ ∉ pΓ` and `dist(θ, B) = μ / p`, not attained.

## Main results

* `isDefectStep_sub`: if `L(θ)/L` is a defect step and `s ∈ L`, then `L(θ - s)/L` is a defect step.
* `exists_pow_sub_self_eq_of_isCoordinate`: each element of `L` of value at most `1` is in `℘(L)` (Volume 9, Lemma 4.2.19). The field `L` is henselian with the residue field `k`.
* `tieRootObstruction_of_oddPartObstruction`: `OddPartObstruction p r` implies `TieRootObstruction p r`.
* `tieValue_of_oddPartObstruction`: `OddPartObstruction p r` implies `Singularity.T1DominanceAtValue.TieValue p r` (H4).
* `dominanceAtValue_of_oddPartObstruction`: `OddPartObstruction p r` implies `Singularity.T1DefectStep.DominanceAtValue p r` (Theorem 4.4.4).

## The proof

Let `X ∈ L` with `X ^ p - X = (c z ^ μ)⁻¹ (g(θ₀) - A)`. Put `θ' = θ - s`. Then `℘(θ') = g(θ₀)`, and `L(θ')/L` is a defect step.

1. The distance of `g(θ₀)` to `B` is `M`, in cut form (Lemma 4.2.26). For each `b ∈ B` some `a ∈ B` has `taylorMax(w(θ₀ - a)) < w(g(θ₀) - b)` (`Singularity.IsTranscendentalPseudoLimit.exists_taylorMax_lt`, with the sequence of H2). The term of index `1` gives `M ≤ taylorMax(w(θ₀ - a))`, so `M < w(g(θ₀) - b)`. Conversely, let `ρ > M`. The values near `1` are dense, so there is `y > 1` with `y ^ d < ρ M⁻¹`, `d = deg g`. Take `a ∈ B` with `w(θ₀ - a) < w(y₀) y`. Each term of index `j` of the Taylor expansion of `g(a) - g(θ₀)` is at most `M y ^ j ≤ M y ^ d < ρ`, because the weight of index `j` is at most `M`.
2. The distance of `θ'` to `B` is not attained. The extension `L(θ)/B` is immediate, so for `b ∈ B` some `b'' ∈ B` has `w(θ' - b - b'') < w(θ' - b)`.
3. Each element of `L` of value at most `1` is in `℘(L)`: the residue field is `k`, which is algebraically closed, and `L` is henselian. So `w(θ' - b) > 1` for each `b ∈ B` (Theorem 5.7.5, part 3). The base `B` is algebraically maximal, so each element algebraic over `B` has a best approximation in `B`, and with step 2 each such element is farther from `θ'` than some element of `B` (K2).
4. The sign of `μ`. By step 3, `w(g(θ₀) - a) > 1` for each `a ∈ B`. Since `M` is not a `p`-th power, `M ≠ 1`. If `M < 1`, then step 1 gives `a` with `w(g(θ₀) - a) < 1`, a contradiction. So `M > 1`.
5. Put `κ = (c z ^ μ)⁻¹ ∈ B`. Then `w(κ) = M⁻¹ < 1`, and `w(κ)` is not the `p`-th power of a value of `L`. For `b ∈ B`, `w(g(θ₀) - ℘(b)) = w(θ' - b) ^ p`, and step 1 gives `M < w(θ' - b) ^ p`. For `ρ > 1`, step 1 gives `a ∈ B` with `w(g(θ₀) - a) < ρ M`, and K4 gives `b ∈ B` with `w(θ' - b) ^ p < w(g(θ₀) - a)`. So the hypotheses of `OddPartObstruction` hold for `θ'`, `κ` and `A`, and the root `X` contradicts it.

Steps 4 and 5 follow the sign argument of Theorem 5.7.9 of the handbook. Here the distance of `g(θ₀)` and the hypotheses on `B` and `L` are proved in the T1 setting, and the constant `A` is any element of `B`.

## What is not proved

* `OddPartObstruction p r` is a hypothesis. It is Step 2 of Theorem 5.7.9 of the handbook, over the T1 base `B` with `N' = L`. The handbook proves it with the embedding `ι` of Proposition 5.7.4 into a Hahn field, the map `R` of Lemma 5.3.2 and Corollary 4.2.37. Its body is the body of `Singularity.TieOddPartObstruction B L W.valuation p θ` of the work on Target T2 (file `Singularity/Valuation/T2TieObstruction.lean`, not yet on main), with `K = B`, `N = L` and `F = Ω`, written with the membership in `B` and `L`. The hypothesis of that statement that `L` has the value group of `B` is `IsCoordinate.value` here, so it is left out. A general proof of `TieOddPartObstruction` over an algebraically maximal base of rank one closes `OddPartObstruction p r` directly.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Theorem 4.4.2, Theorem 5.7.5, Theorem 5.7.9, Lemma 4.2.19 and Lemma 4.2.26.
-/

open Polynomial IntermediateField Finset

namespace Singularity.T1TieRootObstruction

open T1DescentAssembly T1DefectStep T1DominanceAtValue T1TieValue

universe u

/-! ### The shift and the Artin-Schreier closure of `L` -/

section Shift

variable {Ω : Type*} [Field Ω] {k : Type*} [Field k] [Algebra k Ω] {W : ValuationSubring Ω}
  {L : IntermediateField k Ω} {θ s : Ω} {p : ℕ}

/-- **The shift of a defect step.** Let `L(θ)/L` be a defect step in characteristic `p`, and let `s ∈ L`. Then `L(θ - s)/L` is a defect step. The field `L(θ - s)` lies in `L(θ)`, and `℘(θ - s) = ℘(θ) - ℘(s)`. -/
theorem isDefectStep_sub [Fact p.Prime] [CharP Ω p] (hD : IsDefectStep p k W L θ) (hs : s ∈ L) :
    IsDefectStep p k W L (θ - s) := by
  have hθ : θ ∈ L ⊔ adjoin k {θ} := (le_sup_right : adjoin k {θ} ≤ L ⊔ adjoin k {θ})
    (mem_adjoin_simple_self k θ)
  have hle : L ⊔ adjoin k {θ - s} ≤ L ⊔ adjoin k {θ} :=
    sup_le le_sup_left (adjoin_simple_le_iff.2 (sub_mem hθ (le_sup_left (b := adjoin k {θ}) hs)))
  refine ⟨?_, fun h => hD.not_mem ?_, fun u hu hu0 => hD.value u (hle hu) hu0,
    fun u hu hu1 => hD.residue u (hle hu) hu1⟩
  · rw [sub_pow_char, show θ ^ p - s ^ p - (θ - s) = (θ ^ p - θ) - (s ^ p - s) by ring]
    exact sub_mem hD.artinSchreier (sub_mem (pow_mem hs p) hs)
  · rw [← sub_add_cancel θ s]
    exact add_mem h hs

variable {r : ℕ} {K : Type*} [Field K] [Algebra K Ω] [Algebra k K] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {z : Fin r → Ω} {θ₀ : Ω}

/-- **The Artin-Schreier closure of `L`** (Volume 9, Lemma 4.2.19 of the handbook). In the setting of Target T1, let `θ₀` be a coordinate of `L`. Then each `u ∈ L` with `w(u) ≤ 1` is `y ^ p - y` for some `y ∈ L`. The residue field of `Ω` is `k` (`Singularity.T1TieValue.exists_valuation_sub_lt_one_of_isT1Setting`), so `w(u - e) < 1` for some `e ∈ k`. The field `k` is algebraically closed, so `e = r₀ ^ p - r₀` with `r₀ ∈ k`. The field `L` is henselian, so `u - e = y ^ p - y` with `y ∈ L`. -/
theorem exists_pow_sub_self_eq_of_isCoordinate [IsAlgClosed Ω] [IsAlgClosed k] [Algebra.IsAlgebraic K Ω]
    [Fact p.Prime] [CharP k p] (hS : IsT1Setting r k K Ω V W) (hC : IsCoordinate k W z L θ₀)
    (u : L) (hu : W.valuation (u : Ω) ≤ 1) : ∃ y : L, y ^ p - y = u := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨e, he⟩ := exists_valuation_sub_lt_one_of_isT1Setting hS hu
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : k, r₀ ^ p - r₀ = e := by
    have hdeg : (X ^ p - (X + C e) : k[X]).degree = p := by
      rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
      rw [degree_X_add_C]
      exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _
      (by rw [hdeg]; exact_mod_cast (Fact.out : p.Prime).ne_zero)
    refine ⟨r, ?_⟩
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_C] at hr
    linear_combination hr
  have : HenselianLocalRing (W.comap (algebraMap L Ω)).valuation.valuationSubring := by
    have hPh := isHenselianIn_of_isCoordinate hC
    unfold IsHenselianIn at hPh
    rw [ValuationSubring.valuationSubring_valuation] at hPh ⊢
    exact hPh
  have hlt : (W.comap (algebraMap L Ω)).valuation (u - algebraMap k L e) < 1 := by
    refine valuation_comap_lt_one ?_
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    exact he
  obtain ⟨y, hy⟩ := exists_pow_sub_self_eq_of_valuation_lt_one _ hlt
  refine ⟨y + algebraMap k L r₀, ?_⟩
  have h1 : (y + algebraMap k L r₀) ^ p = y ^ p + algebraMap k L r₀ ^ p := add_pow_char _ _ _
  have h2 := congrArg (algebraMap k L) hr₀
  rw [map_sub, map_pow] at h2
  rw [h1]
  linear_combination hy + h2

end Shift

/-! ### The named hypothesis -/

section Hypotheses

/-- **Step 2 of Theorem 5.7.9 over the T1 base** (Volume 9, Theorem 5.7.9, Step 2, with Proposition 5.7.4, Lemma 5.3.2 and Corollary 4.2.37 of the handbook). Let `B = k(z)^h`, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Let `κ, A ∈ B`, let `w(κ) < 1`, and let `w(κ)` not be the `p`-th power of a value of `L`. Let `1 < w(κ) w(θ - b) ^ p` for each `b ∈ B`, and for each `ρ > 1` let some `b ∈ B` have `w(κ) w(θ - b) ^ p < ρ`. Then the equation `X ^ p - X = κ (θ ^ p - θ - A)` has no root `X ∈ L`.

In additive notation: `v(κ) = -μ > 0`, `-μ ∉ pΓ` and `dist(θ, B) = μ / p`, not attained. This is the body of `Singularity.TieOddPartObstruction B L W.valuation p θ` of the work on Target T2, with the membership in `B` and `L` in place of the maps of a tower. The value group hypothesis of that statement is `IsCoordinate.value`. -/
def OddPartObstruction (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        ∀ κ ∈ henselization W.valuation (adjoin k (Set.range z)),
        ∀ A ∈ henselization W.valuation (adjoin k (Set.range z)),
          W.valuation κ < 1 → (∀ y ∈ L, W.valuation κ ≠ W.valuation y ^ p) →
          (∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
            1 < W.valuation κ * W.valuation (θ - b) ^ p) →
          (∀ ρ : W.ValueGroup, 1 < ρ → ∃ b ∈ henselization W.valuation (adjoin k (Set.range z)),
            W.valuation κ * W.valuation (θ - b) ^ p < ρ) →
          ∀ X ∈ L, X ^ p - X ≠ κ * (θ ^ p - θ - A)

-- The base `B = k(z)^h` in the proof of `tieRootObstruction_of_oddPartObstruction`.
set_option hygiene false in
local notation "𝔹" => henselization W.valuation (adjoin k (Set.range z))

/-- **H4a from Step 2 of Theorem 5.7.9** (Volume 9, Theorem 4.4.2, Steps 1, 3 and 4, and Theorem 5.7.9 of the handbook). The hypothesis `OddPartObstruction p r` implies `TieRootObstruction p r`. The proof applies `OddPartObstruction` to the defect step `θ - s`, with `κ = (c z ^ μ)⁻¹` and the same `A`. It proves the distance of `g(θ₀)` to `B` from H2 and the weights, and the sign of `μ` and the distance of `θ - s` from the Artin-Schreier closure of `L` and the algebraic maximality of `B`. -/
theorem tieRootObstruction_of_oddPartObstruction {p r : ℕ} (h : OddPartObstruction.{u} p r) :
    TieRootObstruction.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD y₀ hy₀ hy₀0 hglb s hs g hg hle
    μ hμ hnp c hc A hA X hX hXeq
  classical
  have hp : p.Prime := prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hBL : 𝔹 ≤ L := base_le_of_isCoordinate hC
  -- The shifted generator `θ' = θ - s`.
  have hD' : IsDefectStep p k W L (θ - s) := isDefectStep_sub hD hs
  have hθ' : (θ - s) ^ p - (θ - s) = aeval θ₀ g := by
    rw [hg, sub_pow_char]
    ring
  -- The weights.
  have hw : ∀ j, endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap 𝔹 Ω)) j =
      W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j := fun j => by
    rw [endpointWeight, hasseDeriv_map, eval_map_algebraMap]
  obtain ⟨M, hMdef⟩ : ∃ M, W.valuation (laurentMonomial z μ) = M := ⟨_, rfl⟩
  rw [hMdef] at hμ hnp
  have hM : M = W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀ := by
    rw [hμ, hw, pow_one]
  have hle' : ∀ j, 1 ≤ j →
      W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j ≤ M := fun j hj => by
    rw [hμ, ← hw]
    exact hle j hj
  have hM0 : M ≠ 0 := fun h0 => hnp 0 (zero_mem L) (by rw [h0, map_zero, zero_pow hp.ne_zero])
  have hM0' : 0 < M := zero_lt_iff.2 hM0
  have hdeg : 0 < g.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => hM0 ?_
    rw [hM, hasseDeriv_eq_zero_of_lt_natDegree g 1 (by omega), map_zero, map_zero, zero_mul]
  -- H2: a pseudo Cauchy sequence of transcendental type with the limit `θ₀`.
  obtain ⟨cs, hcs⟩ :=
    T1DominanceInputs.transcendentalLimit_holds.{u} p r k K Ω V W hS z L θ₀ θ hz hC hD
  -- Step 1: the distance of `g(θ₀)` to `B` is `M`.
  have hdist_le : ∀ b : 𝔹, M < W.valuation (aeval θ₀ g - algebraMap 𝔹 Ω b) := by
    intro b
    obtain ⟨a, ha⟩ := hcs.exists_taylorMax_lt g hdeg b
    refine lt_of_le_of_lt ?_ ha
    rw [hM]
    calc W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀
        ≤ W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation (θ₀ - algebraMap 𝔹 Ω a) ^ 1 := by
          rw [pow_one]
          exact mul_le_mul_right (hglb.1 (Set.mem_range_self a)) _
      _ ≤ taylorMax W θ₀ g (W.valuation (θ₀ - algebraMap 𝔹 Ω a)) :=
          le_taylorMax g _ (Finset.mem_Icc.2 ⟨le_rfl, hdeg⟩)
  have hdense := hcs.dense_of_isGLB hy₀0 hglb
  have hdist_ge : ∀ ρ, M < ρ → ∃ b : 𝔹, W.valuation (aeval θ₀ g - algebraMap 𝔹 Ω b) < ρ := by
    intro ρ hρ
    have hx : 1 < ρ * M⁻¹ := by
      rw [lt_mul_inv_iff₀ hM0', one_mul]
      exact hρ
    obtain ⟨y, hy1, hyd⟩ := exists_one_lt_pow_lt hdense g.natDegree hx
    have hy₀v : 0 < W.valuation y₀ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy₀0)
    have hlt : W.valuation y₀ < W.valuation y₀ * y := lt_mul_of_one_lt_right hy₀v hy1
    obtain ⟨_, ⟨a, rfl⟩, -, ha⟩ := hglb.exists_between hlt
    refine ⟨g.eval a, ?_⟩
    rw [Valuation.map_sub_swap]
    refine lt_of_le_of_lt (valuation_eval_sub_aeval_le_taylorMax g a) ?_
    rw [taylorMax, Finset.sup_lt_iff (lt_of_le_of_lt bot_le (hM0'.trans hρ))]
    intro j hj
    obtain ⟨hj1, hjd⟩ := Finset.mem_Icc.1 hj
    calc W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - algebraMap 𝔹 Ω a) ^ j
        ≤ W.valuation (aeval θ₀ (hasseDeriv j g)) * (W.valuation y₀ * y) ^ j :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le ha.le j) _
      _ = W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j * y ^ j := by
          rw [mul_pow, mul_assoc]
      _ ≤ M * y ^ g.natDegree := mul_le_mul' (hle' j hj1) (pow_le_pow_right₀ hy1.le hjd)
      _ < M * (ρ * M⁻¹) := mul_lt_mul_of_pos_left hyd hM0'
      _ = ρ := by rw [mul_comm ρ, ← mul_assoc, mul_inv_cancel₀ hM0, one_mul]
  -- Step 2: the distance of `θ - s` to `B` is not attained.
  have hnot : ∀ b : 𝔹, ∃ b' : 𝔹,
      W.valuation (θ - s - algebraMap 𝔹 Ω b') < W.valuation (θ - s - algebraMap 𝔹 Ω b) := by
    intro b
    have hθ : θ ∈ L ⊔ adjoin k {θ} := (le_sup_right : adjoin k {θ} ≤ L ⊔ adjoin k {θ})
      (mem_adjoin_simple_self k θ)
    have hmem : θ - s - (b : Ω) ∈ L ⊔ adjoin k {θ} :=
      sub_mem (sub_mem hθ (le_sup_left (b := adjoin k {θ}) hs))
        (le_sup_left (b := adjoin k {θ}) (hBL b.2))
    have hne : θ - s - (b : Ω) ≠ 0 := fun h0 => hD.not_mem (by
      rw [show θ = (θ - s - b) + s + b by ring, h0, zero_add]
      exact add_mem hs (hBL b.2))
    obtain ⟨b₁, hb₁, hlt⟩ := T1Perturbation.exists_sub_lt_of_immediate
      (hBL.trans le_sup_left) (value_of_isDefectStep hC hD) (residue_of_isDefectStep hC hD)
      hmem hne
    refine ⟨⟨(b : Ω) + b₁, add_mem b.2 hb₁⟩, ?_⟩
    show W.valuation (θ - s - ((b : Ω) + b₁)) < W.valuation (θ - s - b)
    rw [← sub_sub]
    exact hlt
  -- Step 3: best approximation, the roots of `X ^ p - X - a` and the bound `w(θ - s - b) > 1`.
  have hmax := isAlgebraicallyMaximalIn_henselization_of_isT1Setting p hS
    (T1DominanceInputs.algebraicIndependent_of_isCoordinate hC) hz
  have hbest : ∀ α : Ω, IsAlgebraic 𝔹 α → ∃ b₀ : 𝔹, ∀ b : 𝔹,
      W.valuation (α - algebraMap 𝔹 Ω b₀) ≤ W.valuation (α - algebraMap 𝔹 Ω b) :=
    fun α hα => exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hmax hα
  have hsep : ∀ α : Ω, IsAlgebraic 𝔹 α →
      ∃ b : 𝔹, W.valuation (θ - s - algebraMap 𝔹 Ω b) < W.valuation (θ - s - α) :=
    fun _ hα => exists_valuation_sub_lt_of_isAlgebraic_of_bestApprox W.valuation hnot hbest hα
  have hroot : ∀ a : 𝔹, ∃ α : Ω, α ^ p - α = algebraMap 𝔹 Ω a := by
    intro a
    have hdeg :
        (Polynomial.X ^ p - (Polynomial.X + C (algebraMap 𝔹 Ω a)) : Polynomial Ω).degree = p := by
      rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
      rw [degree_X_add_C]
      exact_mod_cast hp.one_lt
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ (by rw [hdeg]; exact_mod_cast hp.ne_zero)
    refine ⟨α, ?_⟩
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_C] at hα
    linear_combination hα
  have hfar : ∀ b : 𝔹, 1 < W.valuation (θ - s - algebraMap 𝔹 Ω b) := fun b =>
    one_lt_valuation_sub_algebraMap (K := L) (W.valuation.comap (algebraMap L Ω)) W.valuation
      (fun _ => rfl) (θ := θ - s) (a := ⟨_, hD'.artinSchreier⟩) rfl
      (fun u hu => exists_pow_sub_self_eq_of_isCoordinate hS hC u hu)
      (fun c' h' => hD'.not_mem (by rw [h']; exact c'.2)) ⟨b, hBL b.2⟩
  -- Step 4: the sign of `μ`.
  have hM1 : 1 < M := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun h1 => ?_
    · obtain ⟨a, ha⟩ := hdist_ge 1 hlt
      exact absurd (one_lt_valuation_sub_of_artinSchreier W.valuation hθ' hfar hroot hsep a)
        (not_lt.2 ha.le)
    · exact hnp 1 (one_mem L) (by rw [map_one, one_pow, h1])
  -- Step 5: the scaling `κ = (c z ^ μ)⁻¹`.
  have hcv : W.valuation (algebraMap k Ω c) = 1 := valuation_algebraMap_eq_one_of_isT1Setting hS hc
  have hzB : laurentMonomial z μ ∈ 𝔹 := prod_mem fun i _ => zpow_mem (mem_base i) _
  have hκB : (laurentMonomial z μ * algebraMap k Ω c)⁻¹ ∈ 𝔹 :=
    inv_mem (mul_mem hzB (IntermediateField.algebraMap_mem 𝔹 c))
  have hκM : W.valuation (laurentMonomial z μ * algebraMap k Ω c)⁻¹ * M = 1 := by
    rw [map_inv₀, map_mul, hcv, mul_one, hMdef, inv_mul_cancel₀ hM0]
  have hκinv : W.valuation (laurentMonomial z μ * algebraMap k Ω c)⁻¹ = M⁻¹ :=
    eq_inv_of_mul_eq_one_left hκM
  have hκ0 : 0 < W.valuation (laurentMonomial z μ * algebraMap k Ω c)⁻¹ := by
    rw [hκinv]
    exact inv_pos.2 hM0'
  refine h k K Ω V W hS z L θ₀ (θ - s) hz hC hD' _ hκB A hA ?_ ?_ ?_ ?_ X hX ?_
  · rw [hκinv]
    exact inv_lt_one_of_one_lt₀ hM1
  · intro y hy heq
    refine hnp y⁻¹ (inv_mem hy) ?_
    rw [map_inv₀, inv_pow, ← heq, hκinv, inv_inv]
  · intro b hb
    have h1 := valuation_sub_artinSchreier_eq_pow W.valuation hθ' (hfar ⟨b, hb⟩)
    have h2 := hdist_le (⟨b, hb⟩ ^ p - ⟨b, hb⟩)
    rw [h1] at h2
    exact hκM.symm.trans_lt (mul_lt_mul_of_pos_left h2 hκ0)
  · intro ρ hρ
    obtain ⟨a, ha⟩ := hdist_ge (ρ * M) (lt_mul_of_one_lt_left hM0' hρ)
    obtain ⟨b, hb⟩ := exists_valuation_pow_lt_of_artinSchreier W.valuation hθ' hfar hroot hsep a
    refine ⟨b, b.2, ?_⟩
    calc W.valuation (laurentMonomial z μ * algebraMap k Ω c)⁻¹ * W.valuation (θ - s - b) ^ p
        < W.valuation (laurentMonomial z μ * algebraMap k Ω c)⁻¹ * (ρ * M) :=
          mul_lt_mul_of_pos_left (hb.trans ha) hκ0
      _ = ρ := by rw [mul_left_comm, hκM, mul_one]
  · rw [hθ']
    exact hXeq

/-- **The value of a tie from Step 2 of Theorem 5.7.9** (Volume 9, Theorem 4.4.2 of the handbook). The hypothesis `OddPartObstruction p r` implies `TieValue p r` (H4). -/
theorem tieValue_of_oddPartObstruction {p r : ℕ} (h : OddPartObstruction.{u} p r) :
    TieValue.{u} p r :=
  tieValue_holds (tieRootObstruction_of_oddPartObstruction h)

/-- **The dominance at a value from Step 2 of Theorem 5.7.9** (Volume 9, Theorem 4.4.4 of the handbook). The hypothesis `OddPartObstruction p r` implies `DominanceAtValue p r`. -/
theorem dominanceAtValue_of_oddPartObstruction {p r : ℕ} (h : OddPartObstruction.{u} p r) :
    DominanceAtValue.{u} p r :=
  dominanceAtValue_of_tieRootObstruction (tieRootObstruction_of_oddPartObstruction h)

end Hypotheses

end Singularity.T1TieRootObstruction
