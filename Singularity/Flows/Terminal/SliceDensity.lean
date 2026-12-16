/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Unramified.Field
import Singularity.Charts.Henselization
import Singularity.Flows.Terminal.Bridge
import Singularity.Flows.Terminal.SliceResidue
import Singularity.Monomialization.Chart.GaussInvariants
import Singularity.Monomialization.Thick.Basic

/-!
# Density and separability of the slice coefficient field

A step of item T6 of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3), part T6c. Let `L` be a subfield of `Ω`, finitely generated over `k`, with bounded derivations, and let `M` be a subfield of `L^h` such that every element of `L` is a limit of elements of `M`. Then every element of `L` is separable algebraic over `M`, so `M^h = L^h` and `M` and `L` have the same transcendence degree over `k`. With `M = l(W)` for a subfield `l ⊆ L^h` and an element `W ∈ L` transcendental over `l`, this gives `l(W)^h = L^h` and `trdeg_k l + 1 = trdeg_k L`.

The density hypothesis comes from approximate division by `W`. Let `θ` be a family with `θ_0 = id`, `A` a `k`-subalgebra of `L` with fraction field `L` and `W ∈ A`, and `ρ` a radius at which the elements of `A` converge, with `|W| < ‖θ(W)‖_ρ`. If every `x ∈ A` is, up to any `δ > 0`, the sum of an element of `l` and a multiple `W x'` with `x' ∈ A` and `‖θ(W x')‖_ρ ≤ ‖θ(x)‖_ρ`, then dividing `n` times writes `x` as an element of `l(W)` plus `W^n x'` with `‖θ(W)‖_ρ^n ‖θ(x')‖_ρ ≤ ‖θ(x)‖_ρ`, by the Gauss lemma. So `|W^n x'| ≤ (|W| / ‖θ(W)‖_ρ)^n ‖θ(x)‖_ρ` tends to `0`, and every element of `A`, hence of `L`, is a limit of elements of `l(W)`.

The proof that `L` is separable over `M` goes through derivations. Let `N = M(L)`. As `N` is finitely generated over `M`, it is separable over `M` as soon as every derivation `D` of `N` over `M` vanishes: then the module of Kähler differentials of `N` over `M` is zero, and `N` is formally unramified over `M`. Restricted to `L`, the derivation `D` is a derivation of `L` over `k` with values in `Ω`; writing it through a basis of the Kähler differentials of `L` over `k` and using that `L` has bounded derivations gives `|D g| ≤ C |g|` on `L`. The same bound holds on `N ⊆ L^h`: for `y ∈ N` with minimal polynomial `P` over `L`, differentiating `P(y) = 0` and `P(a)` for `a ∈ L` close to `y`, and using `P'(y) ≠ 0`, gives `|D y| ≤ C |y|`. Finally an element `y` of `N` is a limit of elements `c ∈ M`, and `D y = D (y - c)` is at most `C |y - c|`, so `D y = 0`.

## Main results

* `Singularity.Monomialization.HasBoundedDerivations.exists_absVal_le`: on a finitely generated `L` with bounded derivations, every derivation of `L` over `k` with values in `Ω` is bounded.
* `Singularity.Monomialization.IsDerivationOn.absVal_le_of_mem_henselization`: the bound extends to the elements of `L^h` in the domain of the derivation.
* `Singularity.Monomialization.isSeparable_of_le_limitClosure`: every element of `L` is separable over a subfield `M ⊆ L^h` whose limits contain `L`.
* `Singularity.Monomialization.henselization_adjoinOne_eq_of_le_limitClosure`: for `l ⊆ L^h` and `W ∈ L` transcendental over `l`, with every element of `L` a limit of elements of `l(W)`, `l(W)^h = L^h` and `trdeg_k l + 1 = trdeg_k L`.
* `Singularity.Monomialization.mem_limitClosure_of_approxDvd`: under approximate division by `W`, every element of `A` is a limit of elements of `l(W)`.
* `Singularity.Monomialization.henselization_adjoinOne_eq_of_approxDvd`: item T6c, `l(W)^h = L^h` and `trdeg_k l + 1 = trdeg_k L` under approximate division by `W`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial
open scoped NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- If `X ≤ max B (K ε)` for all small `ε > 0`, then `X ≤ B`. -/
theorem le_of_forall_le_max_mul {X B K ε₀ : ℝ≥0} (hε₀ : 0 < ε₀)
    (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ → X ≤ max B (K * ε)) : X ≤ B := by
  by_contra hXB
  rw [not_le] at hXB
  have hX : 0 < X := lt_of_le_of_lt zero_le hXB
  have hK : (0 : ℝ≥0) < K + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
  have hε : 0 < min ε₀ (X / (K + 1) / 2) := lt_min hε₀ (div_pos (div_pos hX hK) two_pos)
  have hKε : K * min ε₀ (X / (K + 1) / 2) < X :=
    calc K * min ε₀ (X / (K + 1) / 2) ≤ (K + 1) * (X / (K + 1) / 2) :=
          mul_le_mul (le_add_right le_rfl) (min_le_right _ _) zero_le zero_le
      _ = X / 2 := by rw [mul_div_assoc', mul_div_cancel₀ _ hK.ne']
      _ < X := half_lt_self hX
  exact (max_lt hXB hKε).not_ge (h _ hε (min_le_left _ _))

/-- A finite sum `∑ cᵢ aⁱ` is Lipschitz in `a` near `y`: `|∑ cᵢ aⁱ - ∑ cᵢ yⁱ| ≤ K |a - y|` for `|a - y| ≤ 1`. -/
theorem exists_absVal_sum_sub_sum_le (s : Finset ℕ) (c : ℕ → HahnSeries ℝ κ)
    (y : HahnSeries ℝ κ) : ∃ K : ℝ≥0, ∀ a, absVal (a - y) ≤ 1 →
      absVal (∑ i ∈ s, c i * a ^ i - ∑ i ∈ s, c i * y ^ i) ≤ K * absVal (a - y) := by
  set R : ℝ≥0 := max 1 (absVal y)
  refine ⟨∑ i ∈ s, absVal (c i) * R ^ i, fun a ha => ?_⟩
  have hR : 1 ≤ R := le_max_left _ _
  have haR : absVal a ≤ R :=
    calc absVal a = absVal ((a - y) + y) := by rw [sub_add_cancel]
      _ ≤ max (absVal (a - y)) (absVal y) := absVal.map_add _ _
      _ ≤ R := max_le (ha.trans (le_max_left _ _)) (le_max_right _ _)
  rw [← Finset.sum_sub_distrib]
  refine absVal.map_sum_le fun i hi => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have hg : absVal (∑ j ∈ Finset.range i, a ^ j * y ^ (i - 1 - j)) ≤ R ^ i := by
    refine absVal.map_sum_le fun j hj => ?_
    rw [map_mul, map_pow, map_pow]
    calc absVal a ^ j * absVal y ^ (i - 1 - j) ≤ R ^ j * R ^ (i - 1 - j) := by
          gcongr
          exact le_max_right _ _
      _ = R ^ (j + (i - 1 - j)) := (pow_add _ _ _).symm
      _ ≤ R ^ i := pow_le_pow_right₀ hR (by have := Finset.mem_range.1 hj; omega)
  calc absVal (c i) * (absVal (∑ j ∈ Finset.range i, a ^ j * y ^ (i - 1 - j)) * absVal (a - y))
      ≤ absVal (c i) * (R ^ i * absVal (a - y)) := by gcongr
    _ = absVal (c i) * R ^ i * absVal (a - y) := (mul_assoc _ _ _).symm
    _ ≤ (∑ i ∈ s, absVal (c i) * R ^ i) * absVal (a - y) := by
      gcongr
      exact Finset.single_le_sum (f := fun i => absVal (c i) * R ^ i) (fun _ _ => zero_le) hi

/-- A polynomial over `Ω` is Lipschitz near each point: `|Q(a) - Q(y)| ≤ K |a - y|` for `|a - y| ≤ 1`. -/
theorem exists_absVal_eval_sub_eval_le (Q : (HahnSeries ℝ κ)[X]) (y : HahnSeries ℝ κ) :
    ∃ K : ℝ≥0, ∀ a, absVal (a - y) ≤ 1 →
      absVal (Q.eval a - Q.eval y) ≤ K * absVal (a - y) := by
  obtain ⟨K, hK⟩ := exists_absVal_sum_sub_sum_le (Finset.range (Q.natDegree + 1)) Q.coeff y
  refine ⟨K, fun a ha => ?_⟩
  rw [eval_eq_sum_range, eval_eq_sum_range]
  exact hK a ha

/-- The map `δ : Ω → Ω` is a derivation over `k` on the subfield `N`: it is additive and satisfies the Leibniz rule on `N`, and it vanishes on `k`. -/
structure IsDerivationOn (N : IntermediateField k (HahnSeries ℝ κ))
    (δ : HahnSeries ℝ κ → HahnSeries ℝ κ) : Prop where
  map_add : ∀ a ∈ N, ∀ b ∈ N, δ (a + b) = δ a + δ b
  leibniz : ∀ a ∈ N, ∀ b ∈ N, δ (a * b) = a * δ b + b * δ a
  map_algebraMap : ∀ c : k, δ (algebraMap k (HahnSeries ℝ κ) c) = 0

namespace IsDerivationOn

variable {N L : IntermediateField k (HahnSeries ℝ κ)} {δ : HahnSeries ℝ κ → HahnSeries ℝ κ}

theorem map_zero (hδ : IsDerivationOn N δ) : δ 0 = 0 := by
  have h := hδ.map_add 0 N.zero_mem 0 N.zero_mem
  rw [add_zero] at h
  linear_combination -h

theorem map_one (hδ : IsDerivationOn N δ) : δ 1 = 0 := by
  have h := hδ.leibniz 1 N.one_mem 1 N.one_mem
  simp only [one_mul] at h
  linear_combination -h

theorem map_sub_of_mem (hδ : IsDerivationOn N δ) {a b : HahnSeries ℝ κ} (ha : a ∈ N)
    (hb : b ∈ N) : δ (a - b) = δ a - δ b := by
  have h := hδ.map_add (a - b) (sub_mem ha hb) b hb
  rw [sub_add_cancel] at h
  linear_combination -h

theorem map_smul (hδ : IsDerivationOn N δ) (c : k) {a : HahnSeries ℝ κ} (ha : a ∈ N) :
    δ (c • a) = c • δ a := by
  rw [Algebra.smul_def, Algebra.smul_def, hδ.leibniz _ (N.algebraMap_mem c) _ ha,
    hδ.map_algebraMap, mul_zero, add_zero]

theorem map_sum (hδ : IsDerivationOn N δ) {ι : Type*} (s : Finset ι)
    (f : ι → HahnSeries ℝ κ) (hf : ∀ i ∈ s, f i ∈ N) :
    δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hδ.map_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      hδ.map_add _ (hf j (Finset.mem_insert_self _ _)) _
        (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem map_pow (hδ : IsDerivationOn N δ) {a : HahnSeries ℝ κ} (ha : a ∈ N) (n : ℕ) :
    δ (a ^ n) = n * a ^ (n - 1) * δ a := by
  induction n with
  | zero => simp [hδ.map_one]
  | succ n ih =>
    rw [pow_succ, hδ.leibniz _ (pow_mem ha n) _ ha, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- The Leibniz expansion of `δ (Q(a))` for a polynomial `Q` with coefficients in `N`: `δ (Q(a)) = ∑ δ(qᵢ) aⁱ + Q'(a) δ a`. -/
theorem map_eval (hδ : IsDerivationOn N δ) (Q : (HahnSeries ℝ κ)[X]) (hQ : ∀ i, Q.coeff i ∈ N)
    {a : HahnSeries ℝ κ} (ha : a ∈ N) :
    δ (Q.eval a) = ∑ i ∈ Finset.range (Q.natDegree + 1), δ (Q.coeff i) * a ^ i +
      Q.derivative.eval a * δ a := by
  rw [eval_eq_sum_range, hδ.map_sum _ _ fun i _ => mul_mem (hQ i) (pow_mem ha i),
    derivative_eval, sum_over_range, Finset.sum_mul, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hδ.leibniz _ (hQ i) _ (pow_mem ha i), hδ.map_pow ha]
    ring
  · intro n
    simp

end IsDerivationOn

/-- **Bounded derivations with values in `Ω`.** Let `L` be finitely generated over `k` with bounded derivations. Every derivation `D` of `L` over `k` with values in `Ω` is bounded: `|D g| ≤ C |g|` for a constant `C > 0`. It is a combination of the coordinate derivations dual to a basis of the Kähler differentials of `L` over `k`, each of which is bounded. -/
theorem HasBoundedDerivations.exists_absVal_le {L : IntermediateField k (HahnSeries ℝ κ)}
    (hB : HasBoundedDerivations L) (hL : L.FG) (D : Derivation k L (HahnSeries ℝ κ)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ g : L, absVal (D g) ≤ C * absVal (g : HahnSeries ℝ κ) := by
  have : Algebra.EssFiniteType k L := IntermediateField.essFiniteType_iff.2 hL
  let b := Module.finBasis L (Ω[L⁄k])
  choose C hC using fun i => hB ((b.coord i).compDer (KaehlerDifferential.D k L))
  let φ := D.liftKaehlerDifferential
  refine ⟨∑ i, C i * absVal (φ (b i)) + 1, add_pos_of_nonneg_of_pos zero_le one_pos,
    fun g => ?_⟩
  have hD : D g = ∑ i, ((b.repr (KaehlerDifferential.D k L g) i : L) : HahnSeries ℝ κ) *
      φ (b i) := by
    conv_lhs => rw [← D.liftKaehlerDifferential_comp_D, ← b.sum_repr (KaehlerDifferential.D k L g)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Algebra.smul_def]
    rfl
  rw [hD]
  refine absVal.map_sum_le fun i _ => ?_
  rw [map_mul]
  have h1 : absVal ((b.repr (KaehlerDifferential.D k L g) i : L) : HahnSeries ℝ κ) ≤
      C i * absVal (g : HahnSeries ℝ κ) := by
    simpa [Valuation.comap_apply, Module.Basis.coord_apply] using hC i g
  calc absVal ((b.repr (KaehlerDifferential.D k L g) i : L) : HahnSeries ℝ κ) * absVal (φ (b i))
      ≤ C i * absVal (g : HahnSeries ℝ κ) * absVal (φ (b i)) := by gcongr
    _ = C i * absVal (φ (b i)) * absVal (g : HahnSeries ℝ κ) := mul_right_comm _ _ _
    _ ≤ (∑ j, C j * absVal (φ (b j)) + 1) * absVal (g : HahnSeries ℝ κ) := by
      gcongr
      exact (Finset.single_le_sum (f := fun j => C j * absVal (φ (b j))) (fun _ _ => zero_le)
        (Finset.mem_univ i)).trans (le_add_right le_rfl)

namespace IsDerivationOn

variable {N L : IntermediateField k (HahnSeries ℝ κ)} {δ : HahnSeries ℝ κ → HahnSeries ℝ κ}

/-- A derivation on a subfield `N ⊇ L`, with `L` finitely generated over `k` with bounded derivations, is bounded on `L`. -/
theorem exists_absVal_le (hδ : IsDerivationOn N δ) (hLN : L ≤ N) (hB : HasBoundedDerivations L)
    (hL : L.FG) : ∃ C : ℝ≥0, 0 < C ∧ ∀ g ∈ L, absVal (δ g) ≤ C * absVal g := by
  obtain ⟨C, hC0, hC⟩ := hB.exists_absVal_le hL (Derivation.mk'
    ⟨⟨fun g : L => δ g, fun a b => hδ.map_add _ (hLN a.2) _ (hLN b.2)⟩,
      fun c a => hδ.map_smul c (hLN a.2)⟩ fun a b => by
        rw [Algebra.smul_def, Algebra.smul_def]
        exact hδ.leibniz _ (hLN a.2) _ (hLN b.2))
  exact ⟨C, hC0, fun g hg => hC ⟨g, hg⟩⟩

/-- **The bound on `L^h`.** Let `δ` be a derivation on `N ⊇ L` with `|δ g| ≤ C |g|` on `L`. Then `|δ y| ≤ C |y|` for every `y ∈ N ∩ L^h`. Let `Q` be the minimal polynomial of `y` over `L`, so `Q(y) = 0` and `Q'(y) ≠ 0`, and let `G(a) = ∑ δ(qᵢ) aⁱ`. Then `Q'(y) δ y = -G(y)` and, for `a ∈ L`, `Q'(a) δ a = δ (Q(a)) - G(a)` with `|δ (Q(a))| ≤ C |Q(a)|`; letting `a` tend to `y` gives `|Q'(y) δ y| ≤ |Q'(y)| C |y|`. -/
theorem absVal_le_of_mem_henselization (hδ : IsDerivationOn N δ) (hLN : L ≤ N) {C : ℝ≥0}
    (hC : ∀ g ∈ L, absVal (δ g) ≤ C * absVal g) {y : HahnSeries ℝ κ} (hyN : y ∈ N)
    (hy : y ∈ Charts.henselization L) : absVal (δ y) ≤ C * absVal y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [hδ.map_zero]
  obtain ⟨hsep, happ⟩ := hy
  set Q := (minpoly L y).map (algebraMap L (HahnSeries ℝ κ)) with hQdef
  have hQ : ∀ i, Q.coeff i ∈ L := fun i => by
    rw [hQdef, coeff_map]
    exact ((minpoly L y).coeff i).2
  have hQN : ∀ i, Q.coeff i ∈ N := fun i => hLN (hQ i)
  have hQy : Q.eval y = 0 := by rw [hQdef, eval_map, ← aeval_def, minpoly.aeval]
  have hQ'y : Q.derivative.eval y ≠ 0 := by
    rw [hQdef, derivative_map, eval_map, ← aeval_def]
    exact Polynomial.Separable.aeval_derivative_ne_zero hsep (minpoly.aeval L y)
  have hy0' : 0 < absVal y := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy0)
  have hQ'y0 : 0 < absVal (Q.derivative.eval y) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hQ'y)
  obtain ⟨K0, hK0⟩ := exists_absVal_eval_sub_eval_le Q y
  obtain ⟨K1, hK1⟩ := exists_absVal_eval_sub_eval_le Q.derivative y
  obtain ⟨K2, hK2⟩ := exists_absVal_sum_sub_sum_le (Finset.range (Q.natDegree + 1))
    (fun i => δ (Q.coeff i)) y
  have hexpy := hδ.map_eval Q hQN hyN
  rw [hQy, hδ.map_zero] at hexpy
  set B := absVal (Q.derivative.eval y) * (C * absVal y)
  set K := K1 * (C * absVal y) + C * K0 + K2
  suffices h : absVal (Q.derivative.eval y * δ y) ≤ B by
    rw [map_mul] at h
    exact le_of_mul_le_mul_left h hQ'y0
  refine le_of_forall_le_max_mul (K := K) (lt_min one_pos hy0') fun ε hε hεle => ?_
  obtain ⟨a, haL, ha⟩ := happ ε hε
  have hay : absVal (a - y) < ε := by rwa [Valuation.map_sub_swap]
  have hayle : absVal (a - y) ≤ ε := hay.le
  have hay1 : absVal (a - y) ≤ 1 := (hay.le.trans hεle).trans (min_le_left _ _)
  have haabs : absVal a = absVal y :=
    Valuation.map_eq_of_sub_lt _ (hay.trans_le (hεle.trans (min_le_right _ _)))
  have hQaL : Q.eval a ∈ L := by
    rw [eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hQ i) (pow_mem haL i)
  have hexpa := hδ.map_eval Q hQN (hLN haL)
  have hkey : Q.derivative.eval y * δ y = Q.derivative.eval a * δ a - δ (Q.eval a) +
      (∑ i ∈ Finset.range (Q.natDegree + 1), δ (Q.coeff i) * a ^ i -
        ∑ i ∈ Finset.range (Q.natDegree + 1), δ (Q.coeff i) * y ^ i) := by
    linear_combination hexpa - hexpy
  have h1 : absVal (Q.derivative.eval a * δ a) ≤ max B (K * ε) := by
    rw [map_mul]
    have hQ'a : absVal (Q.derivative.eval a) ≤ max (absVal (Q.derivative.eval y)) (K1 * ε) :=
      calc absVal (Q.derivative.eval a)
          = absVal (Q.derivative.eval y + (Q.derivative.eval a - Q.derivative.eval y)) := by
            rw [add_sub_cancel]
        _ ≤ max (absVal (Q.derivative.eval y))
              (absVal (Q.derivative.eval a - Q.derivative.eval y)) := absVal.map_add _ _
        _ ≤ max (absVal (Q.derivative.eval y)) (K1 * ε) :=
            max_le_max le_rfl ((hK1 a hay1).trans (by gcongr))
    have hδa : absVal (δ a) ≤ C * absVal y := haabs ▸ hC a haL
    calc absVal (Q.derivative.eval a) * absVal (δ a)
        ≤ max (absVal (Q.derivative.eval y)) (K1 * ε) * (C * absVal y) := by gcongr
      _ = max B (K1 * ε * (C * absVal y)) := max_mul_of_nonneg _ _ zero_le
      _ ≤ max B (K * ε) := by
        refine max_le_max le_rfl ?_
        rw [mul_right_comm]
        gcongr
        exact le_add_right (le_add_right le_rfl)
  have h2 : absVal (δ (Q.eval a)) ≤ max B (K * ε) := by
    refine le_max_of_le_right ?_
    calc absVal (δ (Q.eval a)) ≤ C * absVal (Q.eval a) := hC _ hQaL
      _ = C * absVal (Q.eval a - Q.eval y) := by rw [hQy, sub_zero]
      _ ≤ C * (K0 * ε) := by
          gcongr
          exact (hK0 a hay1).trans (by gcongr)
      _ = C * K0 * ε := (mul_assoc _ _ _).symm
      _ ≤ K * ε := by
          gcongr
          exact le_add_right (le_add_left le_rfl)
  have h3 : absVal (∑ i ∈ Finset.range (Q.natDegree + 1), δ (Q.coeff i) * a ^ i -
      ∑ i ∈ Finset.range (Q.natDegree + 1), δ (Q.coeff i) * y ^ i) ≤ max B (K * ε) :=
    le_max_of_le_right ((hK2 a hay1).trans (mul_le_mul' (le_add_left le_rfl) hay.le))
  rw [hkey]
  exact (absVal.map_add _ _).trans
    (max_le ((absVal.map_sub _ _).trans (max_le h1 h2)) h3)

end IsDerivationOn

/-- **Separability over a dense subfield of `L^h`.** Let `L` be finitely generated over `k` with bounded derivations, and let `M ⊆ L^h` be a subfield such that every element of `L` is a limit of elements of `M`. Then every element of `L` is separable algebraic over `M`. Every derivation of `N = M(L)` over `M` is bounded on `N ⊆ L^h` and kills the dense subfield `M`, so it vanishes; as `N` is finitely generated over `M`, it is separable over `M`. -/
theorem isSeparable_of_le_limitClosure {L M : IntermediateField k (HahnSeries ℝ κ)}
    (hB : HasBoundedDerivations L) (hL : L.FG) (hML : M ≤ henselizationField L)
    (hLM : L ≤ limitClosure M) : ∀ g ∈ L, IsSeparable M g := by
  obtain ⟨S, hS⟩ := hL
  set N := IntermediateField.adjoin M (S : Set (HahnSeries ℝ κ)) with hNdef
  have hSL : (S : Set (HahnSeries ℝ κ)) ⊆ L := hS ▸ IntermediateField.subset_adjoin k _
  have hmem {E : IntermediateField k (HahnSeries ℝ κ)} (hME : M ≤ E) (hLE : L ≤ E)
      {y : HahnSeries ℝ κ} (hy : y ∈ N) : y ∈ E :=
    (IntermediateField.adjoin_le_iff.2 (fun s hs => hLE (hSL hs)) :
      N ≤ IntermediateField.extendScalars hME) hy
  have hLN : L ≤ N.restrictScalars k := by
    rw [← hS]
    exact IntermediateField.adjoin_le_iff.2 fun s hs => IntermediateField.subset_adjoin M _ hs
  have : Algebra.EssFiniteType M N :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset S)
  have hD : ∀ D : Derivation M N N, D = 0 := by
    intro D
    classical
    let δ : HahnSeries ℝ κ → HahnSeries ℝ κ := fun y =>
      if h : y ∈ N then ((D ⟨y, h⟩ : N) : HahnSeries ℝ κ) else 0
    have hδN (y : HahnSeries ℝ κ) (h : y ∈ N) : δ y = D ⟨y, h⟩ := by simp [δ, h]
    have hδM (m : HahnSeries ℝ κ) (hm : m ∈ M) : δ m = 0 := by
      have hmN : m ∈ N := N.algebraMap_mem ⟨m, hm⟩
      rw [hδN m hmN]
      have : (⟨m, hmN⟩ : N) = algebraMap M N ⟨m, hm⟩ := rfl
      rw [this, D.map_algebraMap]
      rfl
    have hδ : IsDerivationOn (N.restrictScalars k) δ :=
      { map_add := fun a ha b hb => by
          rw [hδN _ (add_mem ha hb), hδN a ha, hδN b hb]
          change ((D (⟨a, ha⟩ + ⟨b, hb⟩) : N) : HahnSeries ℝ κ) = _
          rw [map_add]
          rfl
        leibniz := fun a ha b hb => by
          rw [hδN _ (mul_mem ha hb), hδN a ha, hδN b hb]
          change ((D (⟨a, ha⟩ * ⟨b, hb⟩) : N) : HahnSeries ℝ κ) = _
          rw [Derivation.leibniz]
          rfl
        map_algebraMap := fun c => hδM _ (M.algebraMap_mem c) }
    obtain ⟨C, hC0, hC⟩ := hδ.exists_absVal_le hLN hB ⟨S, hS⟩
    have hbound (y : HahnSeries ℝ κ) (hy : y ∈ N) : absVal (δ y) ≤ C * absVal y :=
      hδ.absVal_le_of_mem_henselization hLN hC hy (by
        rw [← coe_henselizationField]
        exact hmem hML (le_henselizationField L) hy)
    have hzero (y : HahnSeries ℝ κ) (hy : y ∈ N) : δ y = 0 := by
      by_contra h0
      have hpos : 0 < absVal (δ y) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 h0)
      obtain ⟨c, hcM, hc⟩ := (hmem (le_limitClosure M) hLM hy : y ∈ limitClosure M)
        (absVal (δ y) / C) (div_pos hpos hC0)
      have hcN : c ∈ N := N.algebraMap_mem ⟨c, hcM⟩
      have hyc : δ y = δ (y - c) := by
        rw [hδ.map_sub_of_mem hy hcN, hδM c hcM, sub_zero]
      have h2 := hbound (y - c) (sub_mem hy hcN)
      rw [← hyc] at h2
      have h3 : C * absVal (y - c) < C * (absVal (δ y) / C) := mul_lt_mul_of_pos_left hc hC0
      rw [mul_div_cancel₀ _ hC0.ne'] at h3
      exact lt_irrefl _ (h2.trans_lt h3)
    refine Derivation.ext fun x => ?_
    obtain ⟨y, hy⟩ := x
    apply Subtype.val_injective
    rw [← hδN y hy, hzero y hy]
    rfl
  have hφ (φ : Module.Dual N (Ω[N⁄M])) : φ = 0 :=
    Derivation.liftKaehlerDifferential_unique _ _ ((hD _).trans (hD _).symm)
  have : Algebra.FormallyUnramified M N := by
    refine ⟨⟨fun v w => ?_⟩⟩
    rw [← sub_eq_zero]
    exact (Module.forall_dual_apply_eq_zero_iff N (v - w)).1 fun φ => by rw [hφ φ]; rfl
  have hsepN : Algebra.IsSeparable M N := Algebra.FormallyUnramified.isSeparable M N
  intro g hg
  exact mem_separableClosure_iff.1 ((le_separableClosure_iff M (HahnSeries ℝ κ) N).2 hsepN (hLN hg))

/-- **Item T6c, the separability part.** Let `L` be finitely generated over `k` with bounded derivations, let `l ⊆ L^h` be a subfield and `W ∈ L` transcendental over `l`, and suppose every element of `L` is a limit of elements of `l(W)`. Then `l(W)^h = L^h` and `trdeg_k l + 1 = trdeg_k L`. -/
theorem henselization_adjoinOne_eq_of_le_limitClosure
    {L l : IntermediateField k (HahnSeries ℝ κ)} {W : HahnSeries ℝ κ}
    (hB : HasBoundedDerivations L) (hL : L.FG)
    (hlL : (l : Set (HahnSeries ℝ κ)) ⊆ Charts.henselization L) (hW : W ∈ L)
    (hWl : Transcendental l W) (hLM : L ≤ limitClosure (adjoinOne l W)) :
    Charts.henselization (adjoinOne l W) = Charts.henselization L ∧
      Algebra.trdeg k l + 1 = Algebra.trdeg k L := by
  have hML : adjoinOne l W ≤ henselizationField L :=
    adjoinOne_le (fun x hx => by
      rw [← SetLike.mem_coe, coe_henselizationField]
      exact hlL hx) (le_henselizationField L hW)
  have hsep := isSeparable_of_le_limitClosure hB hL hML hLM
  have hNM : adjoinOne l W ⊔ L ≤ henselizationField (adjoinOne l W) :=
    sup_le (le_henselizationField _) fun g hg => mem_henselizationField.2 ⟨hsep g hg, hLM hg⟩
  have hNL : adjoinOne l W ⊔ L ≤ henselizationField L := sup_le hML (le_henselizationField L)
  refine ⟨(henselization_eq_of_le le_sup_left hNM).symm.trans
    (henselization_eq_of_le le_sup_right hNL), ?_⟩
  have t1 := trdeg_eq_of_isAlgebraic (le_sup_left : adjoinOne l W ≤ adjoinOne l W ⊔ L)
    fun y hy => (mem_henselizationField.1 (hNM hy)).1.isIntegral.isAlgebraic
  have t2 := trdeg_eq_of_isAlgebraic (le_sup_right : L ≤ adjoinOne l W ⊔ L)
    fun y hy => (mem_henselizationField.1 (hNL hy)).1.isIntegral.isAlgebraic
  rw [← trdeg_adjoinOne_of_transcendental hWl, ← t1, t2]

section Density

open Filter Topology

variable {L l : IntermediateField k (HahnSeries ℝ κ)} {θ : L →+* PowerSeries L} {ρ : ℝ≥0}
  {A : Subalgebra k L} {W : L}

/-- Iterated approximate division by `W`. If every `x ∈ A` is, up to any `δ > 0`, the sum of an element of `l` and a multiple `W x'` with `x' ∈ A` and `‖θ(W x')‖_ρ ≤ ‖θ(x)‖_ρ`, then for every `n` the element `x` is, up to any `δ > 0`, the sum of an element of `l(W)` and a multiple `W^n x'` with `‖θ(W)‖_ρ^n ‖θ(x')‖_ρ ≤ ‖θ(x)‖_ρ`. -/
theorem exists_sub_sub_pow_mul_le
    (hconv : ∀ g ∈ A, Tendsto (fun m : ℕ => absValIn L (PowerSeries.coeff m (θ g)) * ρ ^ m)
      atTop (𝓝 0))
    (hWA : W ∈ A)
    (hdiv : ∀ x ∈ A, ∀ δ : ℝ≥0, 0 < δ → ∃ y ∈ l, ∃ x' ∈ A,
      absVal ((x : HahnSeries ℝ κ) - y - (W : HahnSeries ℝ κ) * (x' : HahnSeries ℝ κ)) ≤ δ ∧
        familyGaussNorm (absValIn L) θ ρ (W * x') ≤ familyGaussNorm (absValIn L) θ ρ x)
    (n : ℕ) {x : L} (hx : x ∈ A) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ z ∈ adjoinOne l (W : HahnSeries ℝ κ), ∃ x' ∈ A,
      absVal ((x : HahnSeries ℝ κ) - z - (W : HahnSeries ℝ κ) ^ n * (x' : HahnSeries ℝ κ)) ≤ δ ∧
        familyGaussNorm (absValIn L) θ ρ W ^ n * familyGaussNorm (absValIn L) θ ρ x' ≤
          familyGaussNorm (absValIn L) θ ρ x := by
  induction n generalizing x δ with
  | zero => exact ⟨0, zero_mem _, x, hx, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, x', hx', h1, h2⟩ := ih hx hδ
    have ha : 0 < absVal (W : HahnSeries ℝ κ) ^ n + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
    obtain ⟨y, hy, x'', hx'', h3, h4⟩ := hdiv x' hx' _ (div_pos hδ ha)
    refine ⟨z + (W : HahnSeries ℝ κ) ^ n * y,
      add_mem hz (mul_mem (pow_mem mem_adjoinOne_self n) (le_adjoinOne l _ hy)), x'', hx'', ?_, ?_⟩
    · have e : (x : HahnSeries ℝ κ) - (z + (W : HahnSeries ℝ κ) ^ n * y) -
          (W : HahnSeries ℝ κ) ^ (n + 1) * (x'' : HahnSeries ℝ κ) =
          ((x : HahnSeries ℝ κ) - z - (W : HahnSeries ℝ κ) ^ n * (x' : HahnSeries ℝ κ)) +
            (W : HahnSeries ℝ κ) ^ n *
              ((x' : HahnSeries ℝ κ) - y - (W : HahnSeries ℝ κ) * (x'' : HahnSeries ℝ κ)) := by
        ring
      rw [e]
      refine (absVal.map_add _ _).trans (max_le h1 ?_)
      rw [map_mul, map_pow]
      calc absVal (W : HahnSeries ℝ κ) ^ n *
            absVal ((x' : HahnSeries ℝ κ) - y - (W : HahnSeries ℝ κ) * (x'' : HahnSeries ℝ κ)) ≤
            (absVal (W : HahnSeries ℝ κ) ^ n + 1) *
              (δ / (absVal (W : HahnSeries ℝ κ) ^ n + 1)) := by
            gcongr
            exact le_add_of_nonneg_right zero_le
        _ = δ := mul_div_cancel₀ δ ha.ne'
    · rw [pow_succ, mul_assoc, ← familyGaussNorm_mul (hconv W hWA) (hconv x'' hx'')]
      exact (mul_le_mul_of_nonneg_left h4 zero_le).trans h2

/-- **Density.** Under approximate division by `W` at a radius `ρ` with `|W| < ‖θ(W)‖_ρ`, every element of `A` is a limit of elements of `l(W)`: dividing `n` times leaves a remainder `W^n x'` with `|W^n x'| ≤ (|W| / ‖θ(W)‖_ρ)^n ‖θ(x)‖_ρ`, which tends to `0`. -/
theorem mem_limitClosure_of_approxDvd
    (hθ0 : ∀ g, PowerSeries.constantCoeff (θ g) = g)
    (hconv : ∀ g ∈ A, Tendsto (fun m : ℕ => absValIn L (PowerSeries.coeff m (θ g)) * ρ ^ m)
      atTop (𝓝 0))
    (hWA : W ∈ A) (hWρ : absValIn L W < familyGaussNorm (absValIn L) θ ρ W)
    (hdiv : ∀ x ∈ A, ∀ δ : ℝ≥0, 0 < δ → ∃ y ∈ l, ∃ x' ∈ A,
      absVal ((x : HahnSeries ℝ κ) - y - (W : HahnSeries ℝ κ) * (x' : HahnSeries ℝ κ)) ≤ δ ∧
        familyGaussNorm (absValIn L) θ ρ (W * x') ≤ familyGaussNorm (absValIn L) θ ρ x)
    {x : L} (hx : x ∈ A) :
    (x : HahnSeries ℝ κ) ∈ limitClosure (adjoinOne l (W : HahnSeries ℝ κ)) := by
  intro ε hε
  have hF : 0 < familyGaussNorm (absValIn L) θ ρ W := lt_of_le_of_lt zero_le hWρ
  have hq : absValIn L W / familyGaussNorm (absValIn L) θ ρ W < 1 := (div_lt_one hF).2 hWρ
  have ht := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).mul_const
    (familyGaussNorm (absValIn L) θ ρ x)
  rw [zero_mul] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨z, hz, x', hx', h1, h2⟩ := exists_sub_sub_pow_mul_le hconv hWA hdiv n hx (half_pos hε)
  refine ⟨z, hz, ?_⟩
  have e : (x : HahnSeries ℝ κ) - z =
      ((x : HahnSeries ℝ κ) - z - (W : HahnSeries ℝ κ) ^ n * (x' : HahnSeries ℝ κ)) +
        (W : HahnSeries ℝ κ) ^ n * (x' : HahnSeries ℝ κ) := by
    ring
  rw [e]
  refine (absVal.map_add _ _).trans_lt (max_lt (h1.trans_lt (half_lt_self hε)) ?_)
  have hx'le : absValIn L x' ≤ familyGaussNorm (absValIn L) θ ρ x' :=
    le_familyGaussNorm_self (hθ0 x') (hconv x' hx').bddAbove_range
  calc absVal ((W : HahnSeries ℝ κ) ^ n * (x' : HahnSeries ℝ κ)) =
        (absValIn L W / familyGaussNorm (absValIn L) θ ρ W) ^ n *
          (familyGaussNorm (absValIn L) θ ρ W ^ n * absValIn L x') := by
        rw [map_mul, map_pow, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hF.ne'),
          absValIn_apply, absValIn_apply]
    _ ≤ (absValIn L W / familyGaussNorm (absValIn L) θ ρ W) ^ n *
          familyGaussNorm (absValIn L) θ ρ x :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hx'le zero_le).trans h2) zero_le
    _ < ε := hn

/-- **Item T6c.** Let `L` be finitely generated over `k` with bounded derivations, `θ` a family with `θ_0 = id`, `A` a `k`-subalgebra of `L` whose fractions give `L`, `W ∈ A`, and `ρ` a radius at which the elements of `A` converge, with `|W| < ‖θ(W)‖_ρ`. Let `l ⊆ L^h` be a subfield over which `W` is transcendental, and suppose that every `x ∈ A` is, up to any `δ > 0`, the sum of an element of `l` and a multiple `W x'` with `x' ∈ A` and `‖θ(W x')‖_ρ ≤ ‖θ(x)‖_ρ`. Then `l(W)^h = L^h` and `trdeg_k l + 1 = trdeg_k L`. -/
theorem henselization_adjoinOne_eq_of_approxDvd (hB : HasBoundedDerivations L) (hL : L.FG)
    (hθ0 : ∀ g, PowerSeries.constantCoeff (θ g) = g)
    (hA : ∀ g : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ g = a / b)
    (hconv : ∀ g ∈ A, Tendsto (fun m : ℕ => absValIn L (PowerSeries.coeff m (θ g)) * ρ ^ m)
      atTop (𝓝 0))
    (hWA : W ∈ A) (hWρ : absValIn L W < familyGaussNorm (absValIn L) θ ρ W)
    (hlL : (l : Set (HahnSeries ℝ κ)) ⊆ Charts.henselization L)
    (hWl : Transcendental l (W : HahnSeries ℝ κ))
    (hdiv : ∀ x ∈ A, ∀ δ : ℝ≥0, 0 < δ → ∃ y ∈ l, ∃ x' ∈ A,
      absVal ((x : HahnSeries ℝ κ) - y - (W : HahnSeries ℝ κ) * (x' : HahnSeries ℝ κ)) ≤ δ ∧
        familyGaussNorm (absValIn L) θ ρ (W * x') ≤ familyGaussNorm (absValIn L) θ ρ x) :
    Charts.henselization (adjoinOne l (W : HahnSeries ℝ κ)) = Charts.henselization L ∧
      Algebra.trdeg k l + 1 = Algebra.trdeg k L := by
  refine henselization_adjoinOne_eq_of_le_limitClosure hB hL hlL W.2 hWl fun g hg => ?_
  obtain ⟨a, ha, b, hb, -, hab⟩ := hA ⟨g, hg⟩
  have hg' : g = (a : HahnSeries ℝ κ) / b :=
    (congrArg Subtype.val hab).trans (IntermediateField.coe_div L a b)
  rw [hg']
  exact div_mem (mem_limitClosure_of_approxDvd hθ0 hconv hWA hWρ hdiv ha)
    (mem_limitClosure_of_approxDvd hθ0 hconv hWA hWρ hdiv hb)

end Density

end Singularity.Monomialization
