/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DescentAssembly
import Singularity.Valuation.ExtensionComparable

/-!
# The density of a field in its henselization

This file is part of the Lean proof of Target T1 (milestone S10). It proves the hypothesis `Singularity.T1DescentAssembly.HenselizationDense` of `Singularity.Valuation.T1DescentAssembly`. This is Lemma 4.5.1 of the handbook (Volume 9), with Section 3.45, fact (b): in the setting of Target T1, each intermediate field `F` of `Ω/k` is dense in its henselization `F^h`.

## The proof

The handbook uses the completion of `F`. The completion is henselian because the valuation has rank 1, and `F^h` embeds in it. This file does not use the completion. It uses the closure of `F` in `Ω` instead.

1. Let `C` be the set of the `z ∈ Ω` that are limits of elements of `F`: for each `y ≠ 0` there is `c ∈ F` with `w(z - c) < w(y)` (`Singularity.IsValuationLimit`). The set `C` is a field that contains `F` (`Singularity.valuationClosure`). This does not use the rank.
2. Let the value group of `Ω` be archimedean: for `w(e) < 1` and `y ≠ 0` there is `n` with `w(e) ^ n < w(y)`. Then `C` is henselian (`Singularity.henselianLocalRing_valuationClosure`). Let `g` be a monic polynomial over the valuation ring of `C`, and let `a₀` be a simple root of `g` modulo the maximal ideal. In `Ω` there is a root `α` of `g` with `w(α - a₀) < 1`, and `w(g'(α)) = 1`. The Newton step `x ↦ x - g(x) / g'(x)` keeps `C`, and the Taylor expansion of `g` at `x` gives `w(x' - α) ≤ w(x - α) ^ 2`. So there are `x_n ∈ C` with `w(x_n - α) ≤ w(a₀ - α) ^ (n + 1)`. The group is archimedean, so `α` is a limit of elements of `C`, and so of elements of `F`. Thus `α ∈ C`.
3. The henselization is in each henselian intermediate field (`Singularity.henselizationOver_le`). So `F^h ⊆ C`. This is the density.
4. In the setting of Target T1, the valuation subring `V` of `K` has dimension 1. Then the value group of `V` is archimedean (`Singularity.exists_valuation_pow_lt_of_ringKrullDim_eq_one`): for `b ∈ V` with `0 < w(b) < 1`, the `x ∈ V` with `w(x) ^ n < w(b)` for some `n` form a nonzero prime ideal, so they form the maximal ideal. The field `Ω` is algebraic over `K`, so a power of each value of `Ω` is a value of `K` (`Singularity.exists_pow_valuation_eq_algebraMap`). So the value group of `Ω` is also archimedean (`Singularity.exists_valuation_pow_lt_of_comap_eq`).

The handbook assumes that the valuation is not trivial on `F`. The proof here does not use this.

## Main results

* `Singularity.henselianLocalRing_valuationClosure`: the closure of `F` in `Ω` is henselian if the value group is archimedean.
* `Singularity.exists_valuation_sub_lt_of_mem_henselization`: each element of `F^h` is a limit of elements of `F` if the value group is archimedean.
* `Singularity.T1HenselizationDense.henselizationDense_holds`: the hypothesis `HenselizationDense p r` holds.

## References

* The handbook, Volume 9, Lemma 4.5.1 and Section 3.45, fact (b).
* A. J. Engler and A. Prestel, *Valued fields*, Section 1.3 (Hensel's lemma by the Newton method).
-/

open Polynomial IntermediateField IsLocalRing

namespace Singularity

universe u

/-! ### Rank one -/

section RankOne

/-- **A valuation ring of dimension 1 has an archimedean value group.** Let `V` be a valuation subring of `K` with `dim V = 1`, let `w(a) < 1` and let `b ≠ 0`. Then there is `n` with `w(a) ^ n < w(b)`. If `w(b) < 1`, the elements `x ∈ V` with `w(x) ^ n < w(b)` for some `n` form a prime ideal that contains `b`. It is the maximal ideal, because `dim V = 1`. So it contains `a`. -/
theorem exists_valuation_pow_lt_of_ringKrullDim_eq_one {K : Type*} [Field K]
    (V : ValuationSubring K) (hV : ringKrullDim V = 1) {a b : K} (ha : V.valuation a < 1)
    (hb : b ≠ 0) : ∃ n : ℕ, V.valuation a ^ n < V.valuation b := by
  by_cases hb1 : 1 ≤ V.valuation b
  · exact ⟨1, by rw [pow_one]; exact ha.trans_le hb1⟩
  push Not at hb1
  have hb0 : 0 < V.valuation b := zero_lt_iff.2 ((V.valuation.ne_zero_iff).2 hb)
  have hv1 : ∀ x : V, V.valuation (x : K) ≤ 1 := fun x => V.valuation_le_one x
  let Q : Ideal V :=
    { carrier := {x | ∃ n : ℕ, V.valuation (x : K) ^ n < V.valuation b}
      zero_mem' := ⟨1, by
        show V.valuation (0 : K) ^ 1 < V.valuation b
        rw [map_zero, pow_one]
        exact hb0⟩
      add_mem' := by
        rintro x y ⟨m, hm⟩ ⟨n, hn⟩
        rcases le_total (V.valuation (x : K)) (V.valuation (y : K)) with hxy | hxy
        · refine ⟨n, lt_of_le_of_lt (pow_le_pow_left' ?_ n) hn⟩
          exact Valuation.map_add_le _ hxy le_rfl
        · refine ⟨m, lt_of_le_of_lt (pow_le_pow_left' ?_ m) hm⟩
          exact Valuation.map_add_le _ le_rfl hxy
      smul_mem' := by
        rintro c x ⟨n, hn⟩
        refine ⟨n, lt_of_le_of_lt (pow_le_pow_left' ?_ n) hn⟩
        show V.valuation ((c : K) * x) ≤ _
        rw [map_mul]
        exact mul_le_of_le_one_left' (hv1 c) }
  have hQ : Q.IsPrime := by
    refine Ideal.isPrime_iff.2 ⟨(Ideal.ne_top_iff_one _).2 ?_, ?_⟩
    · rintro ⟨n, hn⟩
      have h1 : V.valuation ((1 : V) : K) ^ n = 1 := by
        rw [show ((1 : V) : K) = 1 from rfl, map_one, one_pow]
      rw [h1] at hn
      exact absurd (hn.trans hb1) (lt_irrefl _)
    · rintro x y ⟨n, hn⟩
      have hxy : V.valuation ((x * y : V) : K) = V.valuation (x : K) * V.valuation (y : K) := by
        rw [show ((x * y : V) : K) = (x : K) * y from rfl, map_mul]
      rw [hxy] at hn
      rcases le_total (V.valuation (x : K)) (V.valuation (y : K)) with h | h
      · refine Or.inl ⟨2 * n, lt_of_le_of_lt ?_ hn⟩
        rw [pow_mul, pow_two]
        exact pow_le_pow_left' (mul_le_mul' le_rfl h) n
      · refine Or.inr ⟨2 * n, lt_of_le_of_lt ?_ hn⟩
        rw [pow_mul, pow_two]
        exact pow_le_pow_left' (mul_le_mul' h le_rfl) n
  have hbV : b ∈ V := (V.valuation_le_one_iff b).1 hb1.le
  have hQ0 : Q ≠ ⊥ := by
    intro h
    have hbQ : (⟨b, hbV⟩ : V) ∈ Q := ⟨2, by
      show V.valuation b ^ 2 < V.valuation b
      rw [pow_two]
      exact mul_lt_of_lt_one_right hb0 hb1⟩
    rw [h, Ideal.mem_bot] at hbQ
    exact hb (congrArg Subtype.val hbQ)
  have : Ring.KrullDimLE 1 V := Ring.krullDimLE_iff.2 (by rw [hV]; exact_mod_cast le_rfl)
  have hQm : Q = maximalIdeal V := IsLocalRing.eq_maximalIdeal (hQ.isMaximal_of_ne_bot hQ0)
  have haV : a ∈ V := (V.valuation_le_one_iff a).1 ha.le
  have haQ : (⟨a, haV⟩ : V) ∈ Q := by
    rw [hQm, ValuationSubring.valuation_lt_one_iff]
    exact ha
  exact haQ

/-- **The value group of an algebraic extension of a rank one valuation is archimedean.** Let `Ω/K` be algebraic, let `W` be a valuation subring of `Ω` and let `V = W ∩ K` have dimension 1. If `w(e) < 1` and `y ≠ 0`, then there is `n` with `w(e) ^ n < w(y)`. Powers `e ^ m` and `y ^ l` have the values of elements `a, b` of `K` (`Singularity.exists_pow_valuation_eq_algebraMap`), and `w(a) ^ n < w(b)` for some `n`. -/
theorem exists_valuation_pow_lt_of_comap_eq {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] {V : ValuationSubring K} {W : ValuationSubring Ω}
    (hW : W.comap (algebraMap K Ω) = V) (hV : ringKrullDim V = 1) {e y : Ω}
    (he : W.valuation e < 1) (hy : y ≠ 0) : ∃ n : ℕ, W.valuation e ^ n < W.valuation y := by
  have hy0 : 0 < W.valuation y := zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 hy)
  by_cases he0 : e = 0
  · exact ⟨1, by rw [he0, map_zero, pow_one]; exact hy0⟩
  obtain ⟨m, hm, a, ha⟩ := exists_pow_valuation_eq_algebraMap (K := K) (w := W.valuation) he0
    (Algebra.IsAlgebraic.isAlgebraic e)
  obtain ⟨l, hl, b, hb⟩ := exists_pow_valuation_eq_algebraMap (K := K) (w := W.valuation) hy
    (Algebra.IsAlgebraic.isAlgebraic y)
  rw [map_pow] at ha hb
  have ha1 : V.valuation a < 1 := by
    rw [← map_one V.valuation, T1DescentAssembly.valuation_lt_iff_of_comap_eq hW, map_one,
      map_one, ← ha]
    exact pow_lt_one' he hm.ne'
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hb
    exact pow_ne_zero l hy0.ne' hb
  obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_ringKrullDim_eq_one V hV ha1 hb0
  rw [← map_pow, T1DescentAssembly.valuation_lt_iff_of_comap_eq hW, map_pow, map_pow, ← ha, ← hb,
    ← pow_mul] at hn
  refine ⟨m * n, lt_of_not_ge fun hle => ?_⟩
  have h1 : W.valuation e ^ (m * n) ≤ 1 := pow_le_one' he.le _
  have h2 : W.valuation y ^ l ≤ (W.valuation e ^ (m * n)) ^ l := pow_le_pow_left' hle l
  have h3 : (W.valuation e ^ (m * n)) ^ l ≤ W.valuation e ^ (m * n) := by
    have := pow_le_pow_right_of_le_one' h1 (Nat.one_le_iff_ne_zero.2 hl.ne')
    rwa [pow_one] at this
  exact absurd (h2.trans h3) (not_le.2 hn)

end RankOne

/-! ### The closure of a subfield -/

section Closure

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

variable (F) in
/-- The element `z ∈ Ω` is a limit of elements of `F`: for each `y ≠ 0` there is `c ∈ F` with `w(z - c) < w(y)`. In additive notation, `v(z - c) > v(y)`. -/
def IsValuationLimit (W : ValuationSubring Ω) (z : Ω) : Prop :=
  ∀ y : Ω, y ≠ 0 → ∃ c : F, W.valuation (z - algebraMap F Ω c) < W.valuation y

/-- A nonzero element has a positive value. -/
theorem valuation_pos_of_ne_zero (W : ValuationSubring Ω) {y : Ω} (hy : y ≠ 0) :
    0 < W.valuation y :=
  zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 hy)

/-- An element of `F` is a limit of elements of `F`. -/
theorem isValuationLimit_algebraMap (W : ValuationSubring Ω) (c : F) :
    IsValuationLimit F W (algebraMap F Ω c) :=
  fun y hy => ⟨c, by rw [sub_self, map_zero]; exact valuation_pos_of_ne_zero W hy⟩

/-- A limit of elements of `F` can be approximated for two bounds at the same time. -/
theorem IsValuationLimit.exists_lt₂ {W : ValuationSubring Ω} {z : Ω}
    (hz : IsValuationLimit F W z) {y₁ y₂ : Ω} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    ∃ c : F, W.valuation (z - algebraMap F Ω c) < W.valuation y₁ ∧
      W.valuation (z - algebraMap F Ω c) < W.valuation y₂ := by
  rcases le_total (W.valuation y₁) (W.valuation y₂) with h | h
  · obtain ⟨c, hc⟩ := hz y₁ hy₁
    exact ⟨c, hc, hc.trans_le h⟩
  · obtain ⟨c, hc⟩ := hz y₂ hy₂
    exact ⟨c, hc.trans_le h, hc⟩

/-- Let `w(z - c) < w(z)`. Then `w(c) = w(z)`. -/
theorem valuation_algebraMap_eq_of_lt {W : ValuationSubring Ω} {z : Ω} {c : F}
    (h : W.valuation (z - algebraMap F Ω c) < W.valuation z) :
    W.valuation (algebraMap F Ω c) = W.valuation z := by
  have e : algebraMap F Ω c = z - (z - algebraMap F Ω c) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left _ h]

/-- The sum of two limits is a limit. -/
theorem IsValuationLimit.add {W : ValuationSubring Ω} {z₁ z₂ : Ω}
    (h₁ : IsValuationLimit F W z₁) (h₂ : IsValuationLimit F W z₂) :
    IsValuationLimit F W (z₁ + z₂) := by
  intro y hy
  obtain ⟨c₁, hc₁⟩ := h₁ y hy
  obtain ⟨c₂, hc₂⟩ := h₂ y hy
  refine ⟨c₁ + c₂, ?_⟩
  have e : z₁ + z₂ - algebraMap F Ω (c₁ + c₂) =
      (z₁ - algebraMap F Ω c₁) + (z₂ - algebraMap F Ω c₂) := by
    rw [map_add]
    ring
  rw [e]
  exact Valuation.map_add_lt _ hc₁ hc₂

/-- The product of two limits is a limit. -/
theorem IsValuationLimit.mul {W : ValuationSubring Ω} {z₁ z₂ : Ω}
    (h₁ : IsValuationLimit F W z₁) (h₂ : IsValuationLimit F W z₂) :
    IsValuationLimit F W (z₁ * z₂) := by
  by_cases hz₁ : z₁ = 0
  · rw [hz₁, zero_mul, ← map_zero (algebraMap F Ω)]
    exact isValuationLimit_algebraMap W 0
  by_cases hz₂ : z₂ = 0
  · rw [hz₂, mul_zero, ← map_zero (algebraMap F Ω)]
    exact isValuationLimit_algebraMap W 0
  intro y hy
  obtain ⟨c₂, hc₂, hc₂'⟩ := h₂.exists_lt₂ hz₂ (div_ne_zero hy hz₁)
  obtain ⟨c₁, hc₁⟩ := h₁ (y / z₂) (div_ne_zero hy hz₂)
  have hvc₂ := valuation_algebraMap_eq_of_lt hc₂
  refine ⟨c₁ * c₂, ?_⟩
  have e : z₁ * z₂ - algebraMap F Ω (c₁ * c₂) =
      z₁ * (z₂ - algebraMap F Ω c₂) + algebraMap F Ω c₂ * (z₁ - algebraMap F Ω c₁) := by
    rw [map_mul]
    ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    calc W.valuation z₁ * W.valuation (z₂ - algebraMap F Ω c₂)
        < W.valuation z₁ * W.valuation (y / z₁) :=
          mul_lt_mul_of_pos_left hc₂' (valuation_pos_of_ne_zero W hz₁)
      _ = W.valuation y := by
          rw [← map_mul]
          congr 1
          field_simp
  · rw [map_mul, hvc₂]
    calc W.valuation z₂ * W.valuation (z₁ - algebraMap F Ω c₁)
        < W.valuation z₂ * W.valuation (y / z₂) :=
          mul_lt_mul_of_pos_left hc₁ (valuation_pos_of_ne_zero W hz₂)
      _ = W.valuation y := by
          rw [← map_mul]
          congr 1
          field_simp

/-- The inverse of a limit is a limit. -/
theorem IsValuationLimit.inv {W : ValuationSubring Ω} {z : Ω} (h : IsValuationLimit F W z) :
    IsValuationLimit F W z⁻¹ := by
  by_cases hz : z = 0
  · rw [hz, inv_zero, ← map_zero (algebraMap F Ω)]
    exact isValuationLimit_algebraMap W 0
  intro y hy
  obtain ⟨c, hc, hc'⟩ := h.exists_lt₂ hz (mul_ne_zero hy (mul_ne_zero hz hz))
  have hvc := valuation_algebraMap_eq_of_lt hc
  have hc0 : algebraMap F Ω c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvc
    exact hz ((W.valuation.zero_iff).1 hvc.symm)
  refine ⟨c⁻¹, ?_⟩
  have h1 : W.valuation (z⁻¹ - algebraMap F Ω c⁻¹) * W.valuation (z * z) =
      W.valuation (z - algebraMap F Ω c) := by
    have h2 : W.valuation (z * z) = W.valuation (z * algebraMap F Ω c) := by
      rw [map_mul, map_mul, hvc]
    rw [h2, ← map_mul, ← Valuation.map_neg W.valuation (z - algebraMap F Ω c)]
    congr 1
    rw [map_inv₀]
    field_simp
    ring
  have hlt : W.valuation (z - algebraMap F Ω c) < W.valuation y * W.valuation (z * z) := by
    rw [← map_mul]
    exact hc'
  rw [← h1] at hlt
  exact lt_of_mul_lt_mul_right hlt zero_le

variable (F) in
/-- **The closure of `F` in `Ω`.** The field of the limits of elements of `F` (`Singularity.IsValuationLimit`). -/
def valuationClosure (W : ValuationSubring Ω) : IntermediateField F Ω where
  carrier := {z | IsValuationLimit F W z}
  mul_mem' h₁ h₂ := IsValuationLimit.mul h₁ h₂
  one_mem' := by
    have := isValuationLimit_algebraMap (F := F) W 1
    rwa [map_one] at this
  add_mem' h₁ h₂ := IsValuationLimit.add h₁ h₂
  zero_mem' := by
    have := isValuationLimit_algebraMap (F := F) W 0
    rwa [map_zero] at this
  algebraMap_mem' c := isValuationLimit_algebraMap W c
  inv_mem' _ h := IsValuationLimit.inv h

theorem mem_valuationClosure {W : ValuationSubring Ω} {z : Ω} :
    z ∈ valuationClosure F W ↔ IsValuationLimit F W z :=
  Iff.rfl

end Closure

/-! ### The closure is henselian -/

section Hensel

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]

/-- **The closure is henselian** (Hensel's lemma by the Newton method). Let `Ω` be algebraically closed, and let the value group of `W` be archimedean: for `w(e) < 1` and `y ≠ 0` there is `n` with `w(e) ^ n < w(y)`. Then the valuation ring of the closure `Singularity.valuationClosure F W` of `F` in `Ω` is a henselian local ring.

Let `g` be monic over the valuation ring of the closure `C`, and let `a₀` be a simple root of `g` modulo the maximal ideal. There is a root `α ∈ Ω` of `g` with `w(α - a₀) < 1`, and `w(g'(α)) = 1`. For `x ∈ C` with `w(x - α) < 1`, the Newton step `x' = x - g(x) / g'(x)` is in `C`, and `w(x' - α) ≤ w(x - α) ^ 2` by the Taylor expansion of `g` at `x`. So `α` is a limit of elements of `C`, and so `α ∈ C`. -/
theorem henselianLocalRing_valuationClosure (W : ValuationSubring Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) :
    HenselianLocalRing (W.comap (algebraMap (valuationClosure F W) Ω)) := by
  set C := valuationClosure F W with hC
  exact
  { (inferInstance : IsLocalRing (W.comap (algebraMap C Ω))) with
    is_henselian := by
      intro g hg a₀ h₁ h₂
      set φ : W.comap (algebraMap C Ω) →+* Ω :=
        (algebraMap C Ω).comp (algebraMap (W.comap (algebraMap C Ω)) C) with hφ
      have hφW : ∀ a : W.comap (algebraMap C Ω), φ a ∈ W := fun a => a.2
      have hlt : ∀ a : W.comap (algebraMap C Ω),
          a ∈ maximalIdeal (W.comap (algebraMap C Ω)) ↔ W.valuation (φ a) < 1 := fun a => by
        rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff]
        rfl
      have heq : ∀ a : W.comap (algebraMap C Ω), IsUnit a ↔ W.valuation (φ a) = 1 := fun a => by
        rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff]
        rfl
      set G := g.map φ with hG
      have hGev : ∀ (P : (W.comap (algebraMap C Ω))[X]) (a : W.comap (algebraMap C Ω)),
          (P.map φ).eval (φ a) = φ (P.eval a) := fun P a => by
        rw [eval_map, eval₂_at_apply]
      have hGc : ∀ i, G.coeff i ∈ W := fun i => by rw [hG, coeff_map]; exact hφW _
      have hdGc : ∀ i, (derivative G).coeff i ∈ W := fun i => by
        rw [coeff_derivative]
        exact mul_mem (hGc _) (add_mem (natCast_mem W i) (one_mem W))
      have hGm : G.Monic := hg.map φ
      -- A root `α` of `G` near `a₀`.
      obtain ⟨α, hαr, hαlt⟩ : ∃ α ∈ G.roots, W.valuation (φ a₀ - α) < 1 := by
        by_contra hcon
        push Not at hcon
        have h1 : 1 ≤ W.valuation (G.eval (φ a₀)) := by
          rw [(IsAlgClosed.splits G).eval_eq_prod_roots_of_monic hGm, map_multiset_prod]
          refine Multiset.one_le_prod_of_one_le fun x hx => ?_
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
          obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hy
          exact hcon β hβ
        rw [hG, hGev] at h1
        exact absurd h1 (not_le.2 ((hlt _).1 h₁))
      have hα0 : G.eval α = 0 := isRoot_of_mem_roots hαr
      have hαW : α ∈ W := by
        have e : α = φ a₀ - (φ a₀ - α) := by ring
        rw [e]
        exact sub_mem (hφW a₀) ((W.valuation_le_one_iff _).1 hαlt.le)
      -- The derivative of `G` at `α` has the value 1.
      have hd₀ : W.valuation ((derivative G).eval (φ a₀)) = 1 := by
        rw [hG, derivative_map, hGev, ← heq]
        exact h₂
      have hdα : W.valuation ((derivative G).eval α) = 1 :=
        valuation_derivative_eval_eq_one W G hGc hαW (hφW a₀) (by rwa [Valuation.map_sub_swap])
          hd₀
      -- The lift of `G` to the valuation ring of `Ω`.
      obtain ⟨GW, hGW⟩ := (mem_lifts (f := algebraMap W Ω) G).1
        ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hGc n⟩, rfl⟩)
      have ev : ∀ (P : W[X]) (c : W),
          algebraMap W Ω (P.eval c) = (P.map (algebraMap W Ω)).eval (algebraMap W Ω c) :=
        fun P c => by rw [eval_map, eval₂_at_apply]
      -- The polynomial over `C`.
      set gC := g.map (algebraMap (W.comap (algebraMap C Ω)) C) with hgC
      have hGC : ∀ x : C, G.eval (algebraMap C Ω x) = algebraMap C Ω (gC.eval x) := fun x => by
        rw [hG, hgC, hφ, ← Polynomial.map_map, eval_map, eval₂_at_apply]
      have hGC' : ∀ x : C, (derivative G).eval (algebraMap C Ω x) =
          algebraMap C Ω ((derivative gC).eval x) := fun x => by
        rw [hG, hgC, hφ, ← Polynomial.map_map, derivative_map, derivative_map, eval_map, eval₂_at_apply]
      -- The Newton step.
      have step : ∀ x : C, W.valuation (algebraMap C Ω x - α) < 1 →
          ∃ x' : C, W.valuation (algebraMap C Ω x' - α) ≤
            W.valuation (algebraMap C Ω x - α) ^ 2 := by
        intro x hx
        set xo := algebraMap C Ω x with hxo
        have hxW : xo ∈ W := by
          have e : xo = (xo - α) + α := by ring
          rw [e]
          exact add_mem ((W.valuation_le_one_iff _).1 hx.le) hαW
        have hdx : W.valuation ((derivative G).eval xo) = 1 :=
          valuation_derivative_eval_eq_one W G hGc hxW hαW hx hdα
        have hd0 : (derivative G).eval xo ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hdx
          exact zero_ne_one hdx
        refine ⟨x - gC.eval x / (derivative gC).eval x, ?_⟩
        rw [map_sub (algebraMap C Ω), map_div₀ (algebraMap C Ω), ← hGC, ← hGC']
        have hdW : α - xo ∈ W := sub_mem hαW hxW
        obtain ⟨k, hk⟩ := binomExpansion GW ⟨xo, hxW⟩ ⟨α - xo, hdW⟩
        have hk' := congrArg (algebraMap W Ω) hk
        simp only [map_add, map_mul, map_pow, ev] at hk'
        rw [← derivative_map, hGW] at hk'
        have hx1 : algebraMap W Ω ⟨xo, hxW⟩ = xo := rfl
        have hd1 : algebraMap W Ω ⟨α - xo, hdW⟩ = α - xo := rfl
        rw [hx1, hd1, add_sub_cancel, hα0] at hk'
        have e : xo - G.eval xo / (derivative G).eval xo - α =
            algebraMap W Ω k * (α - xo) ^ 2 / (derivative G).eval xo := by
          rw [eq_div_iff hd0, sub_mul, sub_mul, div_mul_cancel₀ _ hd0]
          linear_combination hk'
        rw [e, map_div₀, hdx, div_one, map_mul, map_pow, Valuation.map_sub_swap W.valuation α xo]
        exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 k.2)
      -- The iteration.
      set ε := W.valuation (φ a₀ - α) with hε
      have hεn : ∀ n : ℕ, ε ^ (n + 1) ≤ ε := fun n => by
        have := pow_le_pow_right_of_le_one' hαlt.le (Nat.le_add_left 1 n)
        rwa [pow_one] at this
      have iter : ∀ n : ℕ, ∃ x : C, W.valuation (algebraMap C Ω x - α) ≤ ε ^ (n + 1) := by
        intro n
        induction n with
        | zero => exact ⟨algebraMap _ C a₀, by rw [zero_add, pow_one]; rfl⟩
        | succ n ih =>
          obtain ⟨x, hx⟩ := ih
          have hx1 : W.valuation (algebraMap C Ω x - α) < 1 := ((hx.trans (hεn n)).trans_lt hαlt)
          obtain ⟨x', hx'⟩ := step x hx1
          refine ⟨x', hx'.trans ?_⟩
          rw [pow_two, pow_succ ε (n + 1)]
          exact mul_le_mul' hx (hx.trans (hεn n))
      -- The root `α` is in the closure.
      have hαC : α ∈ C := by
        intro y hy
        obtain ⟨n, hn⟩ := harch (φ a₀ - α) y hαlt hy
        obtain ⟨x, hx⟩ := iter n
        have hxy : W.valuation (algebraMap C Ω x - α) < W.valuation y :=
          hx.trans_lt ((pow_le_pow_right_of_le_one' hαlt.le (Nat.le_succ n)).trans_lt hn)
        have hxC : IsValuationLimit F W (algebraMap C Ω x) := x.2
        obtain ⟨c, hc⟩ := hxC y hy
        refine ⟨c, ?_⟩
        have e : α - algebraMap F Ω c =
            (algebraMap C Ω x - algebraMap F Ω c) - (algebraMap C Ω x - α) := by ring
        rw [e]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt hc hxy)
      have hαA : (⟨α, hαC⟩ : C) ∈ W.comap (algebraMap C Ω) := hαW
      refine ⟨⟨⟨α, hαC⟩, hαA⟩, ?_, ?_⟩
      · have h0 : φ (g.eval ⟨⟨α, hαC⟩, hαA⟩) = 0 := by
          rw [← hGev, ← hG]
          exact hα0
        have hinj : Function.Injective φ :=
          (algebraMap C Ω).injective.comp Subtype.val_injective
        exact (map_eq_zero_iff φ hinj).1 h0
      · rw [hlt, map_sub]
        change W.valuation (α - φ a₀) < 1
        rw [Valuation.map_sub_swap]
        exact hαlt }

/-- **The henselization is in the closure.** If the value group of `W` is archimedean, then the henselization `Singularity.henselizationOver W` of `F` is in the closure of `F` in `Ω`. -/
theorem henselizationOver_le_valuationClosure (W : ValuationSubring Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) :
    henselizationOver (F := F) W ≤ valuationClosure F W := by
  have := henselianLocalRing_valuationClosure (F := F) W harch
  exact henselizationOver_le W (valuationClosure F W)

/-- **Density** (Volume 9, Lemma 4.5.1 of the handbook). Let `Ω` be algebraically closed, and let the value group of `W` be archimedean. Let `F` be an intermediate field of `Ω/k`, let `z ∈ F^h` and let `y ≠ 0`. Then there is `c ∈ F` with `w(z - c) < w(y)`. -/
theorem exists_valuation_sub_lt_of_mem_henselization {k : Type*} [Field k] [Algebra k Ω]
    (W : ValuationSubring Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (F : IntermediateField k Ω) {z y : Ω} (hz : z ∈ henselization W.valuation F) (hy : y ≠ 0) :
    ∃ c ∈ F, W.valuation (z - c) < W.valuation y := by
  have hz' : z ∈ henselizationOver (F := F) W := by
    have h := hz
    rwa [henselization, IntermediateField.mem_restrictScalars,
      ValuationSubring.valuationSubring_valuation] at h
  obtain ⟨c, hc⟩ := henselizationOver_le_valuationClosure (F := F) W harch hz' y hy
  exact ⟨c, c.2, hc⟩

end Hensel

namespace T1HenselizationDense

open T1DescentAssembly

/-- **The hypothesis `HenselizationDense` holds** (Volume 9, Lemma 4.5.1 of the handbook, with Section 3.45, fact (b)). In the setting of Target T1, each intermediate field `F` of `Ω/k` is dense in its henselization. The valuation subring `V` has dimension 1, so the value group of `Ω` is archimedean (`Singularity.exists_valuation_pow_lt_of_comap_eq`). Then `Singularity.exists_valuation_sub_lt_of_mem_henselization` applies. -/
theorem henselizationDense_holds (p r : ℕ) : HenselizationDense.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS F z y hz hy
  exact exists_valuation_sub_lt_of_mem_henselization W
    (fun e y he hy => exists_valuation_pow_lt_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq he hy)
    F hz hy

end T1HenselizationDense

end Singularity
