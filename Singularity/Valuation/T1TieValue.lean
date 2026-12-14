/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DominanceInputs
import Singularity.Valuation.T1ResidueField
import Singularity.Valuation.T1TieLink

/-!
# The value of a tie in the T1 setting

This file is part of the Lean proof of Target T1 (milestone S10). It reduces the hypothesis `Singularity.T1DominanceAtValue.TieValue` (H4, Volume 9, Theorem 4.4.2 of the handbook) to one new named hypothesis, `TieRootObstruction`. The hypotheses H1 and H2 of `Singularity.Valuation.T1DominanceAtValue` are proved in `Singularity.Valuation.T1DominanceInputs`. It applies the tie theorem of Level 2 (`Singularity.IsTranscendentalPseudoLimit.tie_value_mem_pGroup`) in the T1 setting and proves all its other inputs.

## The setting

Let `B = k(z)^h` be a henselian monomial base in an algebraically closed field `Ω`, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Let the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B` be the value of `y₀ ∈ B`. Let `g ∈ B[X]` and `s ∈ L` with `g(θ₀) = ℘(θ) - ℘(s)`, let the weight of `g` at the index `1` be the largest weight, and let the weight at an index `J ≥ 2` be equal to it. The tie theorem is used with `K = B`, `F = L`, the restriction of `W` to `L`, `t = θ₀`, `Λ = y₀` and `f = g`. In additive notation the distance `λ` of `θ₀` to `B` is in the value group, so Step 0 of Theorem 4.4.2 (the tame base change) is not necessary.

## Main definitions

* `TieRootObstruction p r` (H4a): let the weight of `g` at the index `1` be the largest weight and the value of a Laurent monomial `z ^ μ`. If this value is not the `p`-th power of a value of `L`, then for each `c ∈ k^×` and each `A ∈ B` the equation `X ^ p - X = (c z ^ μ)⁻¹ (g(θ₀) - A)` has no root `X ∈ L` (Theorem 4.4.2, Steps 1, 3 and 4).

## Main results

* `exists_valuation_sub_lt_one_of_isT1Setting`: the residue field of `Ω` is `k`. Each `y` with `w(y) ≤ 1` has `e ∈ k` with `w(y - e) < 1`.
* `exists_valuation_eq_pow_of_data`: the conclusion of `TieValue` for one instance, from the data of H1, H2 and H4a for this instance.
* `tieValue_of_hypotheses`: H1, H2 and H4a imply `TieValue p r`.
* `tieValue_holds`: H4a implies `TieValue p r`. The hypotheses H1 and H2 come from `Singularity.T1DominanceInputs.baseValues_holds` and `Singularity.T1DominanceInputs.transcendentalLimit_holds`.
* `dominanceAtValue_of_tieRootObstruction`: H4a implies `Singularity.T1DefectStep.DominanceAtValue p r` (Theorem 4.4.4), by `Singularity.T1DominanceInputs.dominanceAtValue_of_tieValue`.

## The proof

The inputs of `Singularity.IsTranscendentalPseudoLimit.tie_value_mem_pGroup` come from these sources.

* `h`: H2, restricted to `L` (`isTranscendentalPseudoLimit_comap`).
* `HenselianLocalRing`: `L = k(z, θ₀)^h` is henselian (`isHenselianIn_of_isCoordinate`).
* `hglb`: the hypothesis of `TieValue`, restricted to `L` (`isGLB_comap`).
* `m`: a Laurent monomial `z ^ μ`. The element `y₀ g_1(θ₀)` of `L` has the value of an element of `B`, because `L/B` is immediate. By H1 this is the value of some `z ^ μ`. If `g_1(θ₀) = 0`, then the weight at `J` is `0` too, and the conclusion holds with `b = 0`.
* `hμ`, `h1`, `hJ`: the comparison of the weights, from the hypotheses of `TieValue`.
* `hJd`: if `J > deg g`, then `g_J = 0`, and the weight at `J` is `0`. This is false, because it is equal to the weight at `1`.
* `ι`, `hι`, `hres`: the map `k → L`. The constants have value `1`, because they lie in `V` and are units there (`Singularity.valuation_algebraMap_eq_one_of_isT1Setting`). The residue field of `V` is `k`, and `Ω/K` is algebraic, so the residue field of `Ω` is `k` (`Singularity.ResidueSurjective.exists_sub_lt_one_of_isAlgebraic`). This goes down to `L`.
* `S`: the image of `B` in `L`. It contains the sequence of H2.
* `hobs`: H4a, with `A = g(a)` for `a ∈ B`.

The conclusion of the tie theorem is `y ∈ L` with `w(g_J(θ₀)) = w(y) ^ p`. Since `L/B` is immediate, `w(y)` is the value of an element of `B`.

## What is not proved

* H1 (Lemma 4.3.5 and Lemma 4.2.18) and H2 (Lemma A2 with the theorem of Kaplansky, Theorem 4.2.6) are not proved in this file. They are proved in `Singularity.Valuation.T1DominanceInputs`.
* H4a is a hypothesis. It is Theorem 4.4.2, Steps 1, 3 and 4. Step 1 embeds `B(θ)^h` into the Hahn field over `B` by Lemma 4.2.28, and it uses Lemma 4.2.26 for `λ_g = β_1 + λ`. Step 3 finds an odd part `κ ξ ^ p` with `acc = 0`. Step 4 is Corollary 4.2.37 with Lemmas 4.2.33 to 4.2.36: a root `X ∈ L` would give an element of `L` whose value is not in the value group. Step 2 of Theorem 4.4.2 (Lemma 4.4.1, the explicit root) is proved: it is part of `Singularity.tie_value_mem_pGroup`.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Theorem 4.4.2, Lemma 4.4.1, Lemmas 4.2.18, 4.2.26 and 4.2.28, Lemma 4.3.5, Theorem 4.2.6 and Corollary 4.2.37.
-/

open Polynomial IntermediateField Finset

namespace Singularity.T1TieValue

open T1DescentAssembly T1DefectStep T1DominanceAtValue

universe u

/-! ### The residue field -/

section Residue

variable {r : ℕ} {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V]
  [IsScalarTower k V K] {W : ValuationSubring Ω}

/-- **The residue field of `Ω` is `k`.** Let `Ω/K` be algebraic and let `k` be algebraically closed. Each `y ∈ Ω` with `w(y) ≤ 1` has `e ∈ k` with `w(y - e) < 1`. The residue field of `V` is `k`, and this goes up to the algebraic extension `Ω` (`Singularity.ResidueSurjective.exists_sub_lt_one_of_isAlgebraic`). -/
theorem exists_valuation_sub_lt_one_of_isT1Setting [IsAlgClosed k] [Algebra.IsAlgebraic K Ω]
    (hS : IsT1Setting r k K Ω V W) {y : Ω} (hy : W.valuation y ≤ 1) :
    ∃ e : k, W.valuation (y - algebraMap k Ω e) < 1 := by
  have hv : ∀ a : K, W.valuation (algebraMap K Ω a) =
      (W.valuation.comap (algebraMap K Ω)) a := fun a => rfl
  have hι : ∀ e : k, e ≠ 0 → (W.valuation.comap (algebraMap K Ω)) (algebraMap k K e) = 1 :=
    fun e he => by
      rw [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply]
      exact valuation_algebraMap_eq_one_of_isT1Setting hS he
  have hres : ResidueSurjective (W.valuation.comap (algebraMap K Ω)) (algebraMap k K) := by
    intro a ha
    rw [Valuation.comap_apply] at ha
    rcases ha.lt_or_eq with hlt | heq
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero, Valuation.comap_apply]
      exact hlt
    · have hV : V.valuation a = 1 := (valuation_eq_one_iff_of_comap_eq hS.comap_eq a).2 heq
      obtain ⟨e, he⟩ := T1LocalUniformization.exists_valuation_sub_lt_one
        hS.data.residue_surjective hV
      refine ⟨e, ?_⟩
      have h := (valuation_lt_iff_of_comap_eq hS.comap_eq (a - algebraMap k K e) 1).1
        (by rwa [map_one])
      rw [map_one, map_one] at h
      rw [Valuation.comap_apply]
      exact h
  obtain ⟨e, he⟩ := hres.exists_sub_lt_one_of_isAlgebraic hv hι
    (Algebra.IsAlgebraic.isAlgebraic y) hy
  refine ⟨e, ?_⟩
  rw [IsScalarTower.algebraMap_apply k K Ω]
  exact he

end Residue

/-! ### The tie in the T1 setting -/

section Core

set_option maxHeartbeats 800000 in
/-- **The tie theorem in the setting of Theorem 4.4.2.** Let `θ₀` be a coordinate of `L` over `B = k(z)^h`, let `L(θ)/L` be a defect step, and let the distance of `θ₀` to `B` be the value of `y₀ ∈ B`. Let `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)`. Let the weight of `g` at the index `1` be the largest weight, and let the weight at an index `J ≥ 2` be equal to it. Then `w(g_J(θ₀))` is the `p`-th power of a value of `B`, from the data H1, H2 and H4a for this instance.

The proof feeds `Singularity.IsTranscendentalPseudoLimit.tie_value_mem_pGroup` with `K = B`, `F = L`, the restriction of `W` to `L`, `t = θ₀`, `Λ = y₀`, `m = z ^ μ` and `ι = algebraMap k L`. -/
theorem exists_valuation_eq_pow_of_data {k K Ω : Type*} [Field k] [IsAlgClosed k] {p : ℕ}
    [CharP k p] [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K}
    [Algebra k V] [IsScalarTower k V K] {W : ValuationSubring Ω} {r : ℕ}
    (hS : IsT1Setting r k K Ω V W) {z : Fin r → Ω} {L B : IntermediateField k Ω} {θ₀ θ : Ω}
    (hBdef : henselization W.valuation (adjoin k (Set.range z)) = B)
    (hC : IsCoordinate k W z L θ₀) (hD : IsDefectStep p k W L θ)
    (h1 : ∀ b ∈ B, b ≠ 0 → ∃ m : Fin r → ℤ, W.valuation b = W.valuation (laurentMonomial z m))
    {c : ℕ → B} (hc : IsTranscendentalPseudoLimit W c θ₀)
    {y₀ : Ω} (hy₀ : y₀ ∈ B) (hy₀0 : y₀ ≠ 0)
    (hglb : IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap B Ω b)) (W.valuation y₀))
    {g : B[X]}
    (h7 : ∀ μ : Fin r → ℤ, W.valuation (laurentMonomial z μ) =
        W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀ →
      (∀ y ∈ L, W.valuation (laurentMonomial z μ) ≠ W.valuation y ^ p) →
      ∀ e : k, e ≠ 0 → ∀ A ∈ B, ∀ X ∈ L,
        X ^ p - X ≠ (laurentMonomial z μ * algebraMap k Ω e)⁻¹ * (aeval θ₀ g - A))
    {J : ℕ} (hJ : 2 ≤ J)
    (hle : ∀ j, 1 ≤ j → W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j ≤
      W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀)
    (heq : W.valuation (aeval θ₀ (hasseDeriv J g)) * W.valuation y₀ ^ J =
      W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀) :
    ∃ b ∈ B, W.valuation (aeval θ₀ (hasseDeriv J g)) = W.valuation b ^ p := by
  classical
  -- The characteristic.
  have hp : p.Prime := prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have hy₀v : W.valuation y₀ ≠ 0 := (Valuation.ne_zero_iff _).2 hy₀0
  -- The case `g_1(θ₀) = 0`.
  by_cases h10 : W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀ = 0
  · refine ⟨0, zero_mem B, ?_⟩
    rw [h10] at heq
    rw [map_zero, zero_pow hp.ne_zero]
    exact (mul_eq_zero.1 heq).resolve_right (pow_ne_zero _ hy₀v)
  -- The base and the coordinate.
  have hBL : B ≤ L := hBdef ▸ base_le_of_isCoordinate hC
  have hzB : ∀ i, z i ∈ B := fun i => hBdef ▸ mem_base i
  have hvalC := hC.value
  rw [hBdef] at hvalC
  have hθ₀L : θ₀ ∈ L := hC.mem
  -- The algebras.
  let : Algebra B L := (inclusion hBL).toRingHom.toAlgebra
  have : IsScalarTower B L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- The valuation of `L`.
  let WL := W.comap (algebraMap L Ω)
  have : HenselianLocalRing WL := by
    have hPh := isHenselianIn_of_isCoordinate hC
    unfold IsHenselianIn at hPh
    rwa [ValuationSubring.valuationSubring_valuation] at hPh
  -- The elements.
  let tL : L := ⟨θ₀, hθ₀L⟩
  let ΛL : L := ⟨y₀, hBL hy₀⟩
  have hev : ∀ P : B[X], algebraMap L Ω (aeval tL P) = aeval θ₀ P := fun P => by
    rw [← aeval_algebraMap_apply] <;> rfl
  -- The monomial `m`.
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin r → ℤ, W.valuation (laurentMonomial z μ) =
      W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀ := by
    have hu : algebraMap L Ω (aeval tL (hasseDeriv 1 g) * ΛL) ∈ L := (aeval tL _ * ΛL).2
    have hu0 : algebraMap L Ω (aeval tL (hasseDeriv 1 g) * ΛL) ≠ 0 := by
      intro h0
      apply h10
      rw [map_mul (algebraMap L Ω), hev] at h0
      rw [← W.valuation.map_mul]
      exact (Valuation.zero_iff _).2 h0
    obtain ⟨b, hb, hub⟩ := hvalC _ hu hu0
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hub
      exact hu0 hub
    obtain ⟨μ, hμ⟩ := h1 b hb hb0
    refine ⟨μ, ?_⟩
    rw [← hμ, ← hub, map_mul (algebraMap L Ω), hev, W.valuation.map_mul] <;> rfl
  have hlmB : laurentMonomial z μ ∈ B := prod_mem fun i _ => zpow_mem (hzB i) _
  let mL : L := ⟨laurentMonomial z μ, hBL hlmB⟩
  -- The comparison of the weights.
  have hprod : ∀ j, algebraMap L Ω (aeval tL (hasseDeriv j g) * ΛL ^ j) =
      aeval θ₀ (hasseDeriv j g) * y₀ ^ j := fun j => by
    rw [map_mul (algebraMap L Ω), map_pow (algebraMap L Ω), hev] <;> rfl
  have hwle : ∀ j, WL.valuation (aeval tL (hasseDeriv j g)) * WL.valuation ΛL ^ j ≤
      WL.valuation mL ↔
        W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j ≤
          W.valuation (laurentMonomial z μ) := fun j => by
    rw [← WL.valuation.map_pow, ← WL.valuation.map_mul,
      valuation_le_iff_of_comap_eq (f := algebraMap L Ω) rfl, hprod, W.valuation.map_mul,
      W.valuation.map_pow] <;> rfl
  have hweq : ∀ j, WL.valuation (aeval tL (hasseDeriv j g)) * WL.valuation ΛL ^ j =
      WL.valuation mL ↔
        W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j =
          W.valuation (laurentMonomial z μ) := fun j => by
    rw [← WL.valuation.map_pow, ← WL.valuation.map_mul,
      valuation_eq_iff_of_comap_eq (f := algebraMap L Ω) rfl, hprod, W.valuation.map_mul,
      W.valuation.map_pow] <;> rfl
  -- The inputs of the tie theorem.
  have hT : IsTranscendentalPseudoLimit WL c tL := isTranscendentalPseudoLimit_comap (t := tL) hc
  have hΛ : ΛL ≠ 0 := fun h0 => hy₀0 (congrArg Subtype.val h0)
  have hglbL : IsGLB (Set.range fun a : B => WL.valuation (tL - algebraMap B L a))
      (WL.valuation ΛL) :=
    isGLB_comap (F := L) (fun a : B => tL - algebraMap B L a) ΛL hglb
  have hμle : ∀ j ∈ Icc 1 g.natDegree,
      WL.valuation (aeval tL (hasseDeriv j g)) * WL.valuation ΛL ^ j ≤ WL.valuation mL :=
    fun j hj => (hwle j).2 ((hle j (Finset.mem_Icc.1 hj).1).trans_eq hμ.symm)
  have h1L : WL.valuation (aeval tL (hasseDeriv 1 g)) * WL.valuation ΛL = WL.valuation mL := by
    have h := (hweq 1).2 (by rw [hμ, pow_one])
    rwa [pow_one] at h
  have hJL : WL.valuation (aeval tL (hasseDeriv J g)) * WL.valuation ΛL ^ J =
      WL.valuation mL := (hweq J).2 (heq.trans hμ.symm)
  have hJd : J ≤ g.natDegree := by
    by_contra hlt
    rw [hasseDeriv_eq_zero_of_lt_natDegree g J (not_le.1 hlt), map_zero, map_zero,
      zero_mul] at heq
    exact h10 heq.symm
  have hι : ∀ e : k, e ≠ 0 → WL.valuation (algebraMap k L e) = 1 := fun e he =>
    (valuation_eq_one_iff_of_comap_eq (f := algebraMap L Ω) rfl _).2 (valuation_algebraMap_eq_one_of_isT1Setting hS he)
  have hres : ∀ y : L, WL.valuation y ≤ 1 → ∃ e : k, WL.valuation (y - algebraMap k L e) < 1 := by
    intro y hy
    have hy' := (valuation_le_iff_of_comap_eq (A := W) (f := algebraMap L Ω) rfl y 1).1 (by rwa [map_one])
    rw [map_one, map_one] at hy'
    obtain ⟨e, he⟩ := exists_valuation_sub_lt_one_of_isT1Setting hS hy'
    refine ⟨e, valuation_comap_lt_one ?_⟩
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    exact he
  have hSc : ∀ n, algebraMap B L (c n) ∈ Set.range (algebraMap B L) := fun n => ⟨c n, rfl⟩
  have hobs : TieObstruction WL.valuation (algebraMap k L) p (g.map (algebraMap B L)) tL mL
      (Set.range (algebraMap B L)) := by
    rintro hnp e he _ ⟨a, rfl⟩ X hX
    refine h7 μ hμ (fun y hy hyp => hnp ⟨y, hy⟩ ?_) e he _ (g.eval a).2 X X.2 ?_
    · rw [← WL.valuation.map_pow, valuation_eq_iff_of_comap_eq (f := algebraMap L Ω) rfl,
        map_pow (algebraMap L Ω), W.valuation.map_pow]
      exact hyp
    · have h := congrArg (algebraMap L Ω) hX
      have hevb : algebraMap L Ω ((g.map (algebraMap B L)).eval (algebraMap B L a)) =
          ((g.eval a : B) : Ω) := by
        rw [eval_map_algebraMap, ← aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply,
          aeval_algebraMap_apply, coe_aeval_eq_eval] <;> rfl
      rw [map_sub, map_pow, map_mul, map_inv₀, map_mul, map_sub, hevb, eval_map_algebraMap,
        hev, ← IsScalarTower.algebraMap_apply] at h
      exact h
  -- The tie theorem.
  obtain ⟨y, hy⟩ := hT.tie_value_mem_pGroup (k := k) g hΛ hglbL hμle h1L (by omega) hJd hJL
    (algebraMap k L) hι hres hSc hobs
  rw [← WL.valuation.map_pow, valuation_eq_iff_of_comap_eq (f := algebraMap L Ω) rfl,
    map_pow (algebraMap L Ω), W.valuation.map_pow, hev] at hy
  -- The value of `y` is a value of `B`.
  by_cases hy0 : y = 0
  · refine ⟨0, zero_mem B, ?_⟩
    rw [hy, hy0, map_zero]
  · have hyΩ : algebraMap L Ω y ≠ 0 := fun h0 => hy0 (Subtype.ext h0)
    obtain ⟨b, hb, hyb⟩ := hvalC _ y.2 hyΩ
    exact ⟨b, hb, hy.trans (congrArg (· ^ p) hyb)⟩

end Core

/-! ### The named hypothesis and the value of a tie -/

section Hypotheses

/-- **H4a: no Artin-Schreier root for an odd monomial** (Volume 9, Theorem 4.4.2, Steps 1, 3 and 4, with Lemmas 4.2.26 and 4.2.28 and Corollary 4.2.37). Let the distance of `θ₀` to `B` be the value of `y₀ ∈ B`. Let `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)` for some `s ∈ L`, and let the weight of `g` at the index `1` be the largest weight. Let this weight be the value of the Laurent monomial `z ^ μ`, and let it not be the `p`-th power of a value of `L`. Then for each `c ∈ k^×` and each `A ∈ B` the equation `X ^ p - X = (c z ^ μ)⁻¹ (g(θ₀) - A)` has no root `X ∈ L`.

In additive notation `κ = (c z ^ μ)⁻¹` is a monomial of value `-λ_g` with `λ_g = β_1 + λ` (Lemma 4.2.26), and `-λ_g` is not in `pΓ`. Step 1 embeds `B(θ - s)^h` into the Hahn field over `B` (Lemma 4.2.28). Step 3 writes `κ(℘(ξ) - A)` as an odd part `κ ξ ^ p` with `acc = 0` and a part with `acc > 0`. Step 4 applies Corollary 4.2.37: a root `X` gives `e' ∈ B` with `ν(X - e')` not in the value group, but `X - e' ∈ L` and `L/B` is immediate. The distance `λ` is the value of `y₀ ∈ B`, so Step 0 is not necessary. -/
def TieRootObstruction (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        ∀ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 →
          IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀) →
          ∀ s ∈ L, ∀ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
            aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s) →
            (∀ j, 1 ≤ j → endpointWeight W.valuation θ₀ (W.valuation y₀)
              (g.map (algebraMap _ Ω)) j ≤
                endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap _ Ω)) 1) →
            ∀ μ : Fin r → ℤ, W.valuation (laurentMonomial z μ) =
              endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap _ Ω)) 1 →
            (∀ y ∈ L, W.valuation (laurentMonomial z μ) ≠ W.valuation y ^ p) →
            ∀ c : k, c ≠ 0 → ∀ A ∈ henselization W.valuation (adjoin k (Set.range z)),
              ∀ X ∈ L, X ^ p - X ≠ (laurentMonomial z μ * algebraMap k Ω c)⁻¹ * (aeval θ₀ g - A)

/-- **The value of a tie from the named hypotheses** (Volume 9, Theorem 4.4.2). The hypotheses H1, H2 and H4a imply `TieValue p r`. -/
theorem tieValue_of_hypotheses {p r : ℕ} (h1 : BaseValues.{u} p r)
    (h2 : TranscendentalLimit.{u} p r) (h7 : TieRootObstruction.{u} p r) : TieValue.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD y₀ hy₀ hy₀0 hglb s hs g hg J hJ
    hle heq
  have hw : ∀ j, endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap _ Ω)) j =
      W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j := fun j => by
    rw [endpointWeight, hasseDeriv_map, eval_map_algebraMap]
  obtain ⟨c, hc⟩ := h2 k K Ω V W hS z L θ₀ θ hz hC hD
  refine exists_valuation_eq_pow_of_data hS rfl hC hD (h1 k K Ω V W hS z L θ₀ θ hz hC hD) hc
    hy₀ hy₀0 hglb (fun μ hμ => ?_) hJ (fun j hj => ?_) ?_
  · refine h7 k K Ω V W hS z L θ₀ θ hz hC hD y₀ hy₀ hy₀0 hglb s hs g hg hle μ ?_
    rw [hμ, hw, pow_one]
  · have h := hle j hj
    rwa [hw, hw, pow_one] at h
  · have h := heq
    rwa [hw, hw, pow_one] at h

/-- **The value of a tie** (Volume 9, Theorem 4.4.2). The hypothesis H4a implies `TieValue p r`. The hypotheses H1 and H2 are proved in `Singularity.Valuation.T1DominanceInputs`. -/
theorem tieValue_holds {p r : ℕ} (h7 : TieRootObstruction.{u} p r) : TieValue.{u} p r :=
  tieValue_of_hypotheses (T1DominanceInputs.baseValues_holds.{u} p r)
    (T1DominanceInputs.transcendentalLimit_holds.{u} p r) h7

/-- **The dominance at a value from H4a** (Volume 9, Theorem 4.4.4). The hypothesis H4a implies `DominanceAtValue p r`. -/
theorem dominanceAtValue_of_tieRootObstruction {p r : ℕ} (h7 : TieRootObstruction.{u} p r) :
    DominanceAtValue.{u} p r :=
  T1DominanceInputs.dominanceAtValue_of_tieValue (tieValue_holds h7)

end Hypotheses

end Singularity.T1TieValue
