/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1GradedSum
import Singularity.Valuation.T1TieAdditive

/-!
# The zero distance data for the Artin-Schreier representatives

This file is part of the Lean proof of Target T1 (milestone S10). The zero distance case of the dominant index theorem (kernel 12) and the descent (kernel 13) take a set `Rep` of representatives with the fields `not_forall_lt_one` (`hpos`), `peel_mem` (`hpeel`) and `exists_valuation_eq_pow_of_top` (`h2b`) of `Singularity.ZeroDistanceData` as hypotheses. This file chooses a concrete set `Rep` and proves the three fields from simpler hypotheses.

## The setting

Let `N` be a field of characteristic `p` that contains `K`, let `t ∈ N`, and let `z ∈ N` be an Artin-Schreier generator. The representatives are the polynomials `f` over `K` such that `f(t) = z - ℘(s)` for some `s ∈ N`, where `℘(s) = s ^ p - s` (`Singularity.artinSchreierRep`). The valuations are multiplicative, so a weight at most `1` is a weight with the additive value at least `0`.

## Main results

* `Singularity.artinSchreierRep.peel_mem` and `Singularity.artinSchreierRep.sub_mem`: the set of representatives is closed under the peeling step and under `f ↦ f - (P ^ p - P)` with `P ∈ K[X]`. This is `hpeel` and the hypothesis `hRepAS` of the radical form of kernel 13.
* `Singularity.exists_valuation_eval_sub_lt_one_of_isGLB`: let `ℓ` be the greatest lower bound of the values `w (t - a)` with `a ∈ K`. If all the weights of `f` with an index `j ≥ 1` are smaller than `1`, then `w (f(t) - f(a)) < 1` for some `a ∈ K`. The value group need not be archimedean.
* `Singularity.artinSchreierRep.not_forall_lt_one`: `hpos` from the greatest lower bound and Lemma A3.6 (`hA36`).
* `Singularity.one_le_valuation_sub_of_henselian`: Lemma A3.6 from Hensel's lemma in `N`, if `z` is not in `K + ℘(N)`.
* `Singularity.valuation_hasseDeriv_eq_pow_of_top`: `h2b` at a top index `J = p ^ (b + 1)` if the endpoint `ℓ` is a value of `K`.
* `Singularity.ZeroDistanceData.of_artinSchreierRep` and `Singularity.ZeroDistanceData.of_artinSchreierRep_map`: all the fields of `Singularity.ZeroDistanceData` for the concrete set.
* `Singularity.exists_isLinearlyDominant_of_artinSchreierRep`: kernel 12 without `hRep`, `hpos`, `hpeel` and `h2b`.
* `Singularity.exists_isLinearlyDominant_artinSchreierRep_map_iff`: kernel 12 through an extension. Its conclusion holds if and only if the endpoint `ℓ` is a value of `K`.
* `Singularity.exists_dominantIndex_one_of_descent_of_artinSchreierRep`, `Singularity.exists_dominantIndex_one_of_descent_of_cut_of_artinSchreierRep` and `Singularity.exists_dominantIndex_one_of_descent_of_radical_of_artinSchreierRep`: kernel 13 without `hRep`, `hpos`, `hpeel`, `h2b` (and `hRepAS` in the radical form).

## The proof

For `hpos`: let `D` be the degree of `f` and let `m < 1` be the largest weight. The Taylor expansion gives `f(a) - f(t) = ∑_{j ≥ 1} f_j(t) (a - t) ^ j`. With `y = w (t - a) / ℓ ≥ 1` the term `j` has the value `weight_j * y ^ j ≤ m * y ^ D`. The greatest lower bound gives `a` with `y ^ (2 ^ k) < 1 / m` for each `k` (`Singularity.exists_pow_two_pow_lt`). The proof is an induction on `k`: if `1 < y₀ < x`, then `z = min y₀ (x / y₀)` has `1 < z` and `z ^ 2 ≤ x`. So `w (f(t) - f(a)) < 1`. Since `f(a) ∈ K` and `f(t) = z - ℘(s)`, this contradicts Lemma A3.6.

For `h2b`: Lemma A3.2 gives `J = p ^ (b + 1)`. The weight `1` of `J` gives `w (f_J(t)) = ℓ ^ (- J) = (ℓ ^ (- p ^ b)) ^ p`. If `ℓ = v y₀`, then this is `v (y₀ ^ (- p ^ b)) ^ p`.

## Corrections to the notes and to the Lean statements

* `hpos` is false at a lower bound `ℓ` that is smaller than the greatest lower bound. At a smaller `ℓ` each weight with an index `j ≥ 1` becomes smaller, so a representative with all weights at most `1` at the greatest lower bound has all weights smaller than `1`. So this file assumes that `ℓ` is the greatest lower bound (`hglb`).
* `h2b` is not a property of the set `Rep` alone. In the setting of kernel 12, `F` is immediate over `K` and `ℓ` is in the value group of `F`. So `ℓ` is a value of `K` (`Singularity.exists_valuation_eq_of_immediateOver`), and `h2b` holds for each set `Rep` of polynomials over `K`. Sub-case 2b (`β_J ∉ pΓ`) cannot occur there.
* In the descent (kernel 13), `ℓ` is in the value group of the large field `M`. There `h2b` can fail. For example let `ℓ ^ p = v C` with `ℓ` not a value of `K`, and let `f = C⁻¹ X ^ p`. Then all the weights of `f` are at most `1`, the top index is `p`, and `w (f_p(t)) = v (C)⁻¹` is not a `p`-th power of a value of `K`. In the zero distance case, the conclusion of kernel 12 for some representative is equivalent to `ℓ ∈ v(K)` (`Singularity.exists_isLinearlyDominant_artinSchreierRep_map_iff`). So this file replaces `h2b` by the hypothesis `hval : ∃ y₀ : K, v y₀ = ℓ`. This is the content of sub-case 2b of the notes.

## Hypotheses that the file does not prove

* `hglb`: `ℓ` is the greatest lower bound of the values `w (t - a)` with `a ∈ K` (or with `a ∈ K_E` in the radical form). In a rank one value group the infimum can be a cut that is not a value. Then no `ℓ` satisfies `hglb`.
* `hA36`: Lemma A3.6, that is, `w (z - ℘(s) - b) ≥ 1` for each `s ∈ N` and each `b ∈ K` (or `b ∈ K_E`). Over `K`, `Singularity.one_le_valuation_sub_of_henselian` proves it from Hensel's lemma in `N` and the condition `z ∉ K + ℘(N)`. Over `K_E` it needs the defectless property of `K_E` (Level 3).
* `hval`: the endpoint `ℓ` is a value of `K`, in the descent. This is sub-case 2b. Its proof in the notes uses the Hahn representative of `t` (Level 3).
* The other hypotheses of kernels 12 and 13 are as in `Singularity.Valuation.T1DistanceLink` and `Singularity.Valuation.T1GradedSum`.

Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Lemma 4.2.27 and Theorem 4.4.4, Case 2.
-/

open Finset Polynomial

namespace Singularity

/-- **The Artin-Schreier representatives.** The set of the polynomials `f` over `N` that are images of polynomials over `K` and have `f(t) = z - (s ^ p - s)` for some `s ∈ N`. In Target T1, `z` is the Artin-Schreier generator and `t` is the limit of the pseudo Cauchy sequence. -/
def artinSchreierRep (K : Type*) {N : Type*} [Field K] [Field N] [Algebra K N] (p : ℕ)
    (t z : N) : Set N[X] :=
  {f | (∃ g : K[X], f = g.map (algebraMap K N)) ∧ ∃ s : N, f.eval t = z - (s ^ p - s)}

section Rep

variable {K N : Type*} [Field K] [Field N] [Algebra K N] {p : ℕ} {t z : N} {f : N[X]}

/-- A representative is the image of a polynomial over `K`. This is the hypothesis `hRep`. -/
theorem artinSchreierRep.exists_eq_map (hf : f ∈ artinSchreierRep K p t z) :
    ∃ g : K[X], f = g.map (algebraMap K N) :=
  hf.1

/-- The peeling step commutes with the map of the coefficients. -/
theorem map_artinSchreierPeel (g : K[X]) (b : ℕ) (δ : K) :
    (artinSchreierPeel p b δ g).map (algebraMap K N) =
      artinSchreierPeel p b (algebraMap K N δ) (g.map (algebraMap K N)) := by
  simp only [artinSchreierPeel, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_pow]

variable [Fact p.Prime] [CharP N p]

/-- **The peeling step keeps a representative (`hpeel`).** If `f(t) = z - ℘(s)`, then the peeled polynomial has the value `z - ℘(s + δ t ^ (p ^ b))` at `t`. -/
theorem artinSchreierRep.peel_mem (hf : f ∈ artinSchreierRep K p t z) (b : ℕ) (δ : K) :
    artinSchreierPeel p b (algebraMap K N δ) f ∈ artinSchreierRep K p t z := by
  obtain ⟨⟨g, rfl⟩, s, hs⟩ := hf
  refine ⟨⟨artinSchreierPeel p b δ g, (map_artinSchreierPeel g b δ).symm⟩,
    s + algebraMap K N δ * t ^ p ^ b, ?_⟩
  have h : (algebraMap K N δ * t ^ p ^ b) ^ p = algebraMap K N δ ^ p * t ^ p ^ (b + 1) := by
    rw [mul_pow, ← pow_mul, ← pow_succ]
  rw [eval_artinSchreierPeel, hs, add_pow_char, h]
  ring

/-- **The Artin-Schreier step keeps a representative (`hRepAS`).** If `f(t) = z - ℘(s)` and `P ∈ K[X]`, then `f - (P ^ p - P)` has the value `z - ℘(s + P(t))` at `t`. -/
theorem artinSchreierRep.sub_mem (hf : f ∈ artinSchreierRep K p t z) (P : K[X]) :
    f - (P.map (algebraMap K N) ^ p - P.map (algebraMap K N)) ∈ artinSchreierRep K p t z := by
  obtain ⟨⟨g, rfl⟩, s, hs⟩ := hf
  refine ⟨⟨g - (P ^ p - P), by rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow]⟩,
    s + (P.map (algebraMap K N)).eval t, ?_⟩
  rw [eval_sub, eval_sub, eval_pow, hs, add_pow_char]
  ring

end Rep

section Distance

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Small powers near the infimum `1`.** Let each element of `S` be at least `1`, and let each `x > 1` be larger than some element of `S`. Then for each `k` and each `x > 1` some `y ∈ S` has `y ^ (2 ^ k) < x`. The value group need not be archimedean. -/
theorem exists_pow_two_pow_lt {S : Set Γ₀} (h1 : ∀ y ∈ S, 1 ≤ y)
    (hS : ∀ x, 1 < x → ∃ y ∈ S, y < x) (k : ℕ) {x : Γ₀} (hx : 1 < x) :
    ∃ y ∈ S, y ^ 2 ^ k < x := by
  induction k generalizing x with
  | zero => simpa only [pow_zero, pow_one] using hS x hx
  | succ k ih =>
    obtain ⟨y₀, hy₀S, hy₀⟩ := hS x hx
    rcases (h1 y₀ hy₀S).eq_or_lt with h | h
    · exact ⟨y₀, hy₀S, by rw [← h, one_pow]; exact hx⟩
    · have hy₀0 : 0 < y₀ := zero_lt_one.trans h
      have hz : 1 < min y₀ (x * y₀⁻¹) :=
        lt_min h (by rw [lt_mul_inv_iff₀ hy₀0, one_mul]; exact hy₀)
      obtain ⟨y, hyS, hy⟩ := ih hz
      refine ⟨y, hyS, ?_⟩
      calc y ^ 2 ^ (k + 1) = (y ^ 2 ^ k) ^ 2 := by rw [pow_succ, pow_mul]
        _ < min y₀ (x * y₀⁻¹) ^ 2 := pow_lt_pow_left₀ hy zero_le two_ne_zero
        _ ≤ y₀ * (x * y₀⁻¹) := by
          rw [sq]
          exact mul_le_mul' (min_le_left _ _) (min_le_right _ _)
        _ = x := by rw [mul_comm x, ← mul_assoc, mul_inv_cancel₀ hy₀0.ne', one_mul]

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (w : Valuation L Γ₀)

/-- The Taylor expansion of `f(s) - f(t)` in powers of `s - t`. -/
theorem eval_sub_eval_eq_sum (f : L[X]) (t s : L) :
    f.eval s - f.eval t =
      ∑ i ∈ range f.natDegree, (hasseDeriv (i + 1) f).eval t * (s - t) ^ (i + 1) := by
  have h1 : (taylor t f).eval (s - t) = f.eval s := by rw [taylor_eval, sub_add_cancel]
  rw [← h1, eval_eq_sum_range (p := taylor t f), natDegree_taylor, sum_range_succ',
    taylor_coeff_zero, pow_zero, mul_one, add_sub_cancel_right]
  simp only [taylor_coeff]

/-- **A representative with all weights smaller than `1` is near `K`.** Let `ℓ ≠ 0` be the greatest lower bound of the values `w (t - a)` with `a ∈ K`. If all the weights of `f` with an index `j ≥ 1` are smaller than `1`, then `w (f(t) - f(a)) < 1` for some `a ∈ K`. In additive notation, a positive distance of `f` at the endpoint gives a positive distance of `f(t)` from the values of `f` on `K`. -/
theorem exists_valuation_eval_sub_lt_one_of_isGLB {t : L} {ℓ : Γ₀} (hℓ0 : ℓ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => w (t - algebraMap K L a)) ℓ) (f : L[X])
    (hlt : ∀ j, 1 ≤ j → endpointWeight w t ℓ f j < 1) :
    ∃ a : K, w (f.eval t - f.eval (algebraMap K L a)) < 1 := by
  have hℓ : 0 < ℓ := zero_lt_iff.2 hℓ0
  -- The normalized values `w (t - a) / ℓ` are at least `1`, and their infimum is `1`.
  have h1 : ∀ y ∈ Set.range fun a : K => w (t - algebraMap K L a) * ℓ⁻¹, 1 ≤ y := by
    rintro _ ⟨a, rfl⟩
    rw [le_mul_inv_iff₀ hℓ, one_mul]
    exact hglb.1 (Set.mem_range_self a)
  have hS : ∀ x, 1 < x →
      ∃ y ∈ Set.range fun a : K => w (t - algebraMap K L a) * ℓ⁻¹, y < x := by
    intro x hx
    have hlt' : ℓ < x * ℓ := by simpa only [one_mul] using mul_lt_mul_of_pos_right hx hℓ
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (isGLB_lt_iff hglb).1 hlt'
    exact ⟨_, ⟨a, rfl⟩, by rwa [mul_inv_lt_iff₀ hℓ]⟩
  -- The term `j` of the Taylor expansion at `a` has the value `weight_j * y ^ j`.
  have hterm : ∀ (a : K) (i : ℕ),
      w ((hasseDeriv (i + 1) f).eval t * (algebraMap K L a - t) ^ (i + 1)) =
        endpointWeight w t ℓ f (i + 1) * (w (t - algebraMap K L a) * ℓ⁻¹) ^ (i + 1) := by
    intro a i
    set y := w (t - algebraMap K L a) * ℓ⁻¹ with hydef
    have hy : w (t - algebraMap K L a) = y * ℓ := (inv_mul_cancel_right₀ hℓ0 _).symm
    rw [map_mul, map_pow, Valuation.map_sub_swap w (algebraMap K L a) t, hy, endpointWeight,
      mul_pow]
    ac_rfl
  rcases Nat.eq_zero_or_pos f.natDegree with hD0 | hDpos
  · refine ⟨0, ?_⟩
    rw [Valuation.map_sub_swap, eval_sub_eval_eq_sum, hD0, sum_range_zero, map_zero]
    exact zero_lt_one
  -- The largest weight `m < 1`.
  obtain ⟨i₀, -, hmax⟩ := exists_max_image (range f.natDegree)
    (fun i => endpointWeight w t ℓ f (i + 1)) (nonempty_range_iff.2 hDpos.ne')
  set m := endpointWeight w t ℓ f (i₀ + 1) with hm
  have hm1 : m < 1 := hlt _ (Nat.le_add_left 1 i₀)
  have key : ∃ a : K, ∀ i < f.natDegree,
      m * (w (t - algebraMap K L a) * ℓ⁻¹) ^ (i + 1) < 1 := by
    rcases eq_or_ne m 0 with hm0 | hm0
    · exact ⟨0, fun i _ => by rw [hm0, zero_mul]; exact zero_lt_one⟩
    · have hmpos : 0 < m := zero_lt_iff.2 hm0
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ :=
        exists_pow_two_pow_lt h1 hS f.natDegree ((one_lt_inv₀ hmpos).2 hm1)
      refine ⟨a, fun i hi => ?_⟩
      have hy1 := h1 _ ⟨a, rfl⟩
      have hle : i + 1 ≤ 2 ^ f.natDegree := by
        have := Nat.lt_two_pow_self (n := f.natDegree)
        omega
      calc m * (w (t - algebraMap K L a) * ℓ⁻¹) ^ (i + 1)
          ≤ m * (w (t - algebraMap K L a) * ℓ⁻¹) ^ 2 ^ f.natDegree :=
            mul_le_mul' le_rfl (pow_le_pow_right₀ hy1 hle)
        _ < m * m⁻¹ := mul_lt_mul_of_pos_left ha hmpos
        _ = 1 := mul_inv_cancel₀ hm0
  obtain ⟨a, ha⟩ := key
  refine ⟨a, ?_⟩
  rw [Valuation.map_sub_swap, eval_sub_eval_eq_sum]
  refine Valuation.map_sum_lt w one_ne_zero fun i hi => ?_
  rw [hterm]
  exact (mul_le_mul' (hmax i hi) le_rfl).trans_lt (ha i (mem_range.1 hi))

omit [Algebra K L] in
/-- **The value of the top Hasse derivative (`h2b`).** Let the endpoint `ℓ` be the value `v y₀` of some `y₀ ∈ K`. If the weight of the index `p ^ (b + 1)` is `1`, then the value of `f^[p ^ (b + 1)](t)` is the `p`-th power of the value `v (y₀ ^ p ^ b)⁻¹`. So it is in `v(K) ^ p`. -/
theorem valuation_hasseDeriv_eq_pow_of_top (v : Valuation K Γ₀) {p : ℕ} {t : L} {ℓ : Γ₀}
    {y₀ : K} (hy₀ : v y₀ = ℓ) {f : L[X]} {b : ℕ}
    (hJ1 : endpointWeight w t ℓ f (p ^ (b + 1)) = 1) :
    w ((hasseDeriv (p ^ (b + 1)) f).eval t) = v (y₀ ^ p ^ b)⁻¹ ^ p := by
  rw [endpointWeight] at hJ1
  rw [eq_inv_of_mul_eq_one_left hJ1, map_inv₀, map_pow, hy₀, inv_pow, ← pow_mul, ← pow_succ]

end Distance

section Hensel

variable {K N Γ₀ : Type*} [Field K] [Field N] [Algebra K N] [LinearOrderedCommGroupWithZero Γ₀]
  (w : Valuation N Γ₀) {p : ℕ} [Fact p.Prime] [CharP N p]

/-- **Lemma A3.6 from Hensel's lemma.** Let the valuation ring of `w` on `N` be henselian, and let `z ∉ K + ℘(N)`. Then `w (z - ℘(s) - b) ≥ 1` for each `s ∈ N` and each `b ∈ K`. In additive notation, each Artin-Schreier generator `z - ℘(s)` has the distance at most `0` from `K`. -/
theorem one_le_valuation_sub_of_henselian [HenselianLocalRing w.valuationSubring] {z : N}
    (hz : ∀ (b : K) (s : N), z ≠ algebraMap K N b + (s ^ p - s)) (s : N) (b : K) :
    1 ≤ w (z - (s ^ p - s) - algebraMap K N b) := by
  by_contra h
  obtain ⟨y, hy⟩ := exists_pow_sub_self_eq_of_valuation_lt_one w (p := p) (not_le.1 h)
  refine hz b (s + y) ?_
  rw [add_pow_char]
  linear_combination -hy

omit [Fact p.Prime] [CharP N p] in
/-- **`hpos` for the Artin-Schreier representatives.** Let `ℓ ≠ 0` be the greatest lower bound of the values `w (t - a)` with `a ∈ K`, and assume Lemma A3.6: `w (z - ℘(s) - b) ≥ 1` for each `s ∈ N` and `b ∈ K`. Then no representative has all its weights smaller than `1`. -/
theorem artinSchreierRep.not_forall_lt_one {t z : N} {ℓ : Γ₀} (hℓ0 : ℓ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => w (t - algebraMap K N a)) ℓ)
    (hA36 : ∀ s : N, ∀ b : K, 1 ≤ w (z - (s ^ p - s) - algebraMap K N b)) {f : N[X]}
    (hf : f ∈ artinSchreierRep K p t z) : ¬ ∀ j, 1 ≤ j → endpointWeight w t ℓ f j < 1 := by
  intro hlt
  obtain ⟨⟨g, rfl⟩, s, hs⟩ := hf
  obtain ⟨a, ha⟩ := exists_valuation_eval_sub_lt_one_of_isGLB w hℓ0 hglb _ hlt
  rw [hs, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval] at ha
  exact not_lt.2 (hA36 s (g.eval a)) ha

end Hensel

section ZeroData

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : ValuationSubring F} {t : F}
  {ℓ : W.ValueGroup} {c : ℕ → K} {v : Valuation K W.ValueGroup} {p : ℕ} [Fact p.Prime]
  [CharP K p]

/-- **The endpoint is a value of `K` in an immediate extension.** If `F` with the valuation of `W` is immediate over `K`, then each nonzero element `ℓ` of the value group of `W` is a value of `K`. So in the setting of kernel 12, `hval` holds and sub-case 2b cannot occur. -/
theorem exists_valuation_eq_of_immediateOver (hL : ImmediateOver v W.valuation) (hℓ0 : ℓ ≠ 0) :
    ∃ y₀ : K, v y₀ = ℓ := by
  obtain ⟨u, rfl⟩ := W.valuation_surjective ℓ
  obtain ⟨y₀, hy₀⟩ := hL.exists_valuation_eq u fun h => hℓ0 (by rw [h, map_zero])
  exact ⟨y₀, hy₀.symm⟩

/-- **The zero distance data of the Artin-Schreier representatives (kernel 12).** Let `F` with the valuation of `W` be immediate over `K`, let `t` be a limit of a pseudo Cauchy sequence in `K` of transcendental type, and let `ℓ ≠ 0` be the greatest lower bound of the values `w (t - a)` with `a ∈ K`. Assume Lemma A3.6 for `z`. Then the Artin-Schreier representatives satisfy all the fields of `Singularity.ZeroDistanceData`. -/
theorem ZeroDistanceData.of_artinSchreierRep (hL : ImmediateOver v W.valuation)
    (hT : IsTranscendentalPseudoLimit W c t) (hℓ0 : ℓ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K F a)) ℓ) {z : F}
    (hA36 : ∀ s : F, ∀ b : K, 1 ≤ W.valuation (z - (s ^ p - s) - algebraMap K F b)) :
    ZeroDistanceData v W.valuation p t ℓ (artinSchreierRep K p t z) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have hℓ : ∀ a : K, ℓ ≤ W.valuation (t - algebraMap K F a) := fun a =>
    hglb.1 (Set.mem_range_self a)
  obtain ⟨y₀, hy₀⟩ := exists_valuation_eq_of_immediateOver hL hℓ0
  refine ZeroDistanceData.of_transcendental hT hℓ0 hℓ (fun f hf => hf.1)
    (fun f hf => artinSchreierRep.not_forall_lt_one W.valuation hℓ0 hglb hA36 hf)
    (fun f hf b δ => artinSchreierRep.peel_mem hf b δ) ?_
  intro f hf J hJ hf1 hJ1 _
  obtain ⟨g, rfl⟩ := hf.1
  obtain ⟨b, rfl⟩ := hT.exists_pow_of_top (Fact.out : p.Prime) hℓ0 hℓ g hJ hf1 hJ1
  exact ⟨_, valuation_hasseDeriv_eq_pow_of_top W.valuation v hy₀ hJ1⟩

variable {ι : Type*} [Fintype ι] {x : ι → K}

/-- **The zero distance case for the Artin-Schreier representatives (kernel 12).** This is `Singularity.exists_isLinearlyDominant_of_zeroDistance_of_transcendental` for `Rep = Singularity.artinSchreierRep K p t z`, where the hypotheses `hRep`, `hpos`, `hpeel` and `h2b` are proved. The hypothesis `hℓ` is replaced by the greatest lower bound `hglb`, and `hA36` is Lemma A3.6. If some representative `f` has all its weights at most `1`, then some representative `g` has `M(g) = {1}`, and the weight of the index `1` of `g` is `1`. -/
theorem exists_isLinearlyDominant_of_artinSchreierRep (hB : GradedPBasis v p x)
    (hL : ImmediateOver v W.valuation) (hT : IsTranscendentalPseudoLimit W c t) (hℓ0 : ℓ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K F a)) ℓ) {z : F}
    (hA36 : ∀ s : F, ∀ b : K, 1 ≤ W.valuation (z - (s ^ p - s) - algebraMap K F b))
    {f : F[X]} (hf : f ∈ artinSchreierRep K p t z)
    (hf1 : ∀ j, 1 ≤ j → endpointWeight W.valuation t ℓ f j ≤ 1) :
    ∃ g ∈ artinSchreierRep K p t z, IsLinearlyDominant W.valuation t ℓ g ∧
      endpointWeight W.valuation t ℓ g 1 = 1 :=
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  exists_isLinearlyDominant_of_zeroDistance hB hL hℓ0
    (ZeroDistanceData.of_artinSchreierRep hL hT hℓ0 hglb hA36) hf hf1

end ZeroData

section Descent

variable {K N M G ι : Type*} [Field K] [Field N] [Field M] [Algebra K N] [Algebra N M]
  [Algebra K M] [IsScalarTower K N M] [Zero G] [Fintype ι] {W : ValuationSubring M}
  {v : Valuation K W.ValueGroup} {wN : Valuation N W.ValueGroup} {c : ℕ → K} {t : N}
  {ℓ : W.ValueGroup} {p : ℕ} [Fact p.Prime] [CharP K p] {x : ι → K}

/-- The greatest lower bound of the values `w (t - a)` in `M` is the greatest lower bound of the values `wN (t - a)` in `N`. -/
theorem isGLB_valuation_sub_of_map (hNM : ∀ y : N, W.valuation (algebraMap N M y) = wN y)
    (hglb : IsGLB (Set.range fun a : K => W.valuation (algebraMap N M t - algebraMap K M a)) ℓ) :
    IsGLB (Set.range fun a : K => wN (t - algebraMap K N a)) ℓ := by
  have h : (fun a : K => W.valuation (algebraMap N M t - algebraMap K M a)) =
      fun a : K => wN (t - algebraMap K N a) := by
    funext a
    rw [IsScalarTower.algebraMap_apply K N M, ← map_sub, hNM]
  rwa [h] at hglb

/-- **`h2b` through an extension.** Let the endpoint `ℓ` be a value of `K` (`hval`), and let each representative be the image of a polynomial over `K`. Then the value of `f^[J](t)` at a top index `J ≥ 2` with the weight `1` is a `p`-th power of a value of `K`. This is the field `exists_valuation_eq_pow_of_top` of `Singularity.ZeroDistanceData` for `wN`. -/
theorem exists_valuation_eq_pow_of_top_of_map
    (hNM : ∀ y : N, W.valuation (algebraMap N M y) = wN y)
    (hT : IsTranscendentalPseudoLimit W c (algebraMap N M t)) (hℓ0 : ℓ ≠ 0)
    (hℓ : ∀ a : K, ℓ ≤ W.valuation (algebraMap N M t - algebraMap K M a))
    (hval : ∃ y₀ : K, v y₀ = ℓ) {Rep : Set N[X]}
    (hRep : ∀ f ∈ Rep, ∃ g : K[X], f = g.map (algebraMap K N)) :
    ∀ f ∈ Rep, ∀ J, 2 ≤ J → (∀ j, 1 ≤ j → endpointWeight wN t ℓ f j ≤ 1) →
      endpointWeight wN t ℓ f J = 1 → (∀ j, J < j → endpointWeight wN t ℓ f j < 1) →
      ∃ y : K, wN ((hasseDeriv J f).eval t) = v y ^ p := by
  obtain ⟨y₀, hy₀⟩ := hval
  intro f hf J hJ hf1 hJ1 _
  obtain ⟨g, rfl⟩ := hRep f hf
  have hw : ∀ j, endpointWeight wN t ℓ (g.map (algebraMap K N)) j =
      endpointWeight W.valuation (algebraMap N M t) ℓ (g.map (algebraMap K M)) j := by
    intro j
    rw [← endpointWeight_map hNM, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  obtain ⟨b, rfl⟩ := hT.exists_pow_of_top (Fact.out : p.Prime) hℓ0 hℓ g hJ
    (fun j hj => by rw [← hw]; exact hf1 j hj) (by rw [← hw]; exact hJ1)
  exact ⟨_, valuation_hasseDeriv_eq_pow_of_top wN v hy₀ hJ1⟩

/-- **The zero distance data through an extension.** This is `Singularity.ZeroDistanceData.of_transcendental_map` for `Rep = Singularity.artinSchreierRep K p t z`. The fields `not_forall_lt_one`, `peel_mem` and `exists_valuation_eq_pow_of_top` are proved from the greatest lower bound `hglb`, Lemma A3.6 (`hA36`) and `hval`: the endpoint `ℓ` is a value of `K`. -/
theorem ZeroDistanceData.of_artinSchreierRep_map
    (hNM : ∀ y : N, W.valuation (algebraMap N M y) = wN y)
    (hT : IsTranscendentalPseudoLimit W c (algebraMap N M t)) (hℓ0 : ℓ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => W.valuation (algebraMap N M t - algebraMap K M a)) ℓ)
    {z : N} (hA36 : ∀ s : N, ∀ b : K, 1 ≤ wN (z - (s ^ p - s) - algebraMap K N b))
    (hval : ∃ y₀ : K, v y₀ = ℓ) :
    ZeroDistanceData v wN p t ℓ (artinSchreierRep K p t z) := by
  have : CharP N p := charP_of_injective_algebraMap (algebraMap K N).injective p
  have hℓ : ∀ a : K, ℓ ≤ W.valuation (algebraMap N M t - algebraMap K M a) := fun a =>
    hglb.1 (Set.mem_range_self a)
  exact ZeroDistanceData.of_transcendental_map hNM hT hℓ0 hℓ (fun f hf => hf.1)
    (fun f hf => artinSchreierRep.not_forall_lt_one wN hℓ0 (isGLB_valuation_sub_of_map hNM hglb)
      hA36 hf)
    (fun f hf b δ => artinSchreierRep.peel_mem hf b δ)
    (exists_valuation_eq_pow_of_top_of_map hNM hT hℓ0 hℓ hval fun f hf => hf.1)

/-- **Kernel 12 through an extension, and sub-case 2b.** Let `f` be an Artin-Schreier representative with all its weights at most `1`. Then some representative `g` has `M(g) = {1}` and the weight `1` at the index `1` if and only if the endpoint `ℓ` is a value of `K`. So the hypothesis `hval` cannot be removed from the zero distance case.

The direction from left to right uses only that `N` is immediate over `K`: the weight `wN (g'(t)) ℓ = 1` gives `ℓ = v (y)⁻¹` with `wN (g'(t)) = v y`. -/
theorem exists_isLinearlyDominant_artinSchreierRep_map_iff (hB : GradedPBasis v p x)
    (hL : ImmediateOver v wN) (hNM : ∀ y : N, W.valuation (algebraMap N M y) = wN y)
    (hT : IsTranscendentalPseudoLimit W c (algebraMap N M t)) (hℓ0 : ℓ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => W.valuation (algebraMap N M t - algebraMap K M a)) ℓ)
    {z : N} (hA36 : ∀ s : N, ∀ b : K, 1 ≤ wN (z - (s ^ p - s) - algebraMap K N b))
    {f : N[X]} (hf : f ∈ artinSchreierRep K p t z)
    (hf1 : ∀ j, 1 ≤ j → endpointWeight wN t ℓ f j ≤ 1) :
    (∃ g ∈ artinSchreierRep K p t z, IsLinearlyDominant wN t ℓ g ∧
      endpointWeight wN t ℓ g 1 = 1) ↔ ∃ y₀ : K, v y₀ = ℓ := by
  have : CharP N p := charP_of_injective_algebraMap (algebraMap K N).injective p
  constructor
  · rintro ⟨g, -, -, hg1⟩
    rw [endpointWeight, pow_one] at hg1
    have hu : (hasseDeriv 1 g).eval t ≠ 0 := fun h => by
      rw [h, map_zero, zero_mul] at hg1
      exact zero_ne_one hg1
    obtain ⟨y, hy⟩ := hL.exists_valuation_eq _ hu
    rw [hy] at hg1
    exact ⟨y⁻¹, by rw [map_inv₀]; exact (eq_inv_of_mul_eq_one_right hg1).symm⟩
  · intro hval
    exact exists_isLinearlyDominant_of_zeroDistance hB hL hℓ0
      (ZeroDistanceData.of_artinSchreierRep_map hNM hT hℓ0 hglb hA36 hval) hf hf1

/-- **DI from the descent for the Artin-Schreier representatives (kernel 13).** This is `Singularity.exists_dominantIndex_one_of_descent_of_transcendental` for `Rep = Singularity.artinSchreierRep K p t z`. The hypotheses `hRep`, `hpos` and `hpeel` are proved, `hℓ` is replaced by the greatest lower bound `hglb`, and `h2b` is replaced by `hval`: the endpoint `ℓ` is a value of `K`. The hypothesis `hA36` is Lemma A3.6 over `K`. -/
theorem exists_dominantIndex_one_of_descent_of_artinSchreierRep (hB : GradedPBasis v p x)
    (hL : ImmediateOver v wN) (hNM : ∀ y : N, W.valuation (algebraMap N M y) = wN y)
    {V : G → AddSubmonoid M} (hV : IsValueGrading W.valuation V)
    (hV0 : ∀ y : N, algebraMap N M y ∈ V 0)
    (hT : IsTranscendentalPseudoLimit W c (algebraMap N M t)) (hℓ0 : ℓ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => W.valuation (algebraMap N M t - algebraMap K M a)) ℓ)
    {z : N} (hA36 : ∀ s : N, ∀ b : K, 1 ≤ wN (z - (s ^ p - s) - algebraMap K N b))
    (hval : ∃ y₀ : K, v y₀ = ℓ)
    {f₀ : N[X]} (hf₀Rep : f₀ ∈ artinSchreierRep K p t z) {F : M[X]} {S : Finset G}
    (hS : (0 : G) ∉ S) {C : G → M[X]} (hC : ∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a)
    (hf₀ : f₀.map (algebraMap N M) = F + ∑ a ∈ S, (C a ^ p - C a))
    (hF : IsLinearlyDominant W.valuation (algebraMap N M t) ℓ F)
    (hm : 1 ≤ endpointWeight W.valuation (algebraMap N M t) ℓ F 1)
    (hCw : ∀ a ∈ S, ∀ i, 1 ≤ i → endpointWeight W.valuation (algebraMap N M t) ℓ (C a) i ^ p ≤
      endpointWeight W.valuation (algebraMap N M t) ℓ F 1)
    (htie : ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight wN t ℓ f₀ j ≤ endpointWeight wN t ℓ f₀ 1) →
      endpointWeight wN t ℓ f₀ J = endpointWeight wN t ℓ f₀ 1 →
      ∃ y ∈ V 0, wN ((hasseDeriv J f₀).eval t) = W.valuation y ^ p) :
    ∃ g ∈ artinSchreierRep K p t z, IsLinearlyDominant wN t ℓ g ∧
      1 ≤ endpointWeight wN t ℓ g 1 := by
  have : CharP N p := charP_of_injective_algebraMap (algebraMap K N).injective p
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  exact exists_dominantIndex_one_of_descent hB hL hNM hV hV0 hℓ0
    (ZeroDistanceData.of_artinSchreierRep_map hNM hT hℓ0 hglb hA36 hval) hf₀Rep hS hC hf₀ hF hm
    hCw htie

/-- **DI from the descent with the cut bound, for the Artin-Schreier representatives (kernel 13).** This is `Singularity.exists_dominantIndex_one_of_descent_of_cut` for `Rep = Singularity.artinSchreierRep K p t z`. The hypotheses `hRep`, `hpos` and `hpeel` are proved, `hℓ` is replaced by the greatest lower bound `hglb`, and `h2b` is replaced by `hval`. -/
theorem exists_dominantIndex_one_of_descent_of_cut_of_artinSchreierRep {E : Type*} [Field E]
    [Algebra E M] (hB : GradedPBasis v p x)
    (hL : ImmediateOver v wN) (hNM : ∀ y : N, W.valuation (algebraMap N M y) = wN y)
    {V : G → AddSubmonoid M} (hV : IsValueGrading W.valuation V)
    (hV0 : ∀ y : N, algebraMap N M y ∈ V 0)
    (hT : IsTranscendentalPseudoLimit W c (algebraMap N M t)) (hℓ0 : ℓ ≠ 0)
    (hglb : IsGLB (Set.range fun a : K => W.valuation (algebraMap N M t - algebraMap K M a)) ℓ)
    {cE : ℕ → E} (hTE : IsTranscendentalPseudoLimit W cE (algebraMap N M t))
    (hℓE : ∀ e : E, ℓ ≤ W.valuation (algebraMap N M t - algebraMap E M e))
    {z : N} (hA36 : ∀ s : N, ∀ b : K, 1 ≤ wN (z - (s ^ p - s) - algebraMap K N b))
    (hval : ∃ y₀ : K, v y₀ = ℓ)
    {f₀ : N[X]} (hf₀Rep : f₀ ∈ artinSchreierRep K p t z) {F : M[X]} {S : Finset G}
    (hS : (0 : G) ∉ S) {C : G → M[X]} (hC : ∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a)
    (hf₀ : f₀.map (algebraMap N M) = F + ∑ a ∈ S, (C a ^ p - C a))
    (hF : IsLinearlyDominant W.valuation (algebraMap N M t) ℓ F)
    (hm : 1 ≤ endpointWeight W.valuation (algebraMap N M t) ℓ F 1) {D : G → E[X]}
    (hD : ∀ a ∈ S, C a = (D a).map (algebraMap E M))
    (hcut : ∀ a ∈ S, ∀ r : W.ValueGroup,
      endpointWeight W.valuation (algebraMap N M t) ℓ F 1 < r ^ p →
      ∃ b : E, W.valuation (aeval (algebraMap N M t) (D a) - algebraMap E M b) < r)
    (htie : ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight wN t ℓ f₀ j ≤ endpointWeight wN t ℓ f₀ 1) →
      endpointWeight wN t ℓ f₀ J = endpointWeight wN t ℓ f₀ 1 →
      ∃ y ∈ V 0, wN ((hasseDeriv J f₀).eval t) = W.valuation y ^ p) :
    ∃ g ∈ artinSchreierRep K p t z, IsLinearlyDominant wN t ℓ g ∧
      1 ≤ endpointWeight wN t ℓ g 1 := by
  have : CharP N p := charP_of_injective_algebraMap (algebraMap K N).injective p
  have Z := ZeroDistanceData.of_artinSchreierRep_map (v := v) hNM hT hℓ0 hglb hA36 hval
  exact exists_dominantIndex_one_of_descent_of_cut hB hL hNM hV hV0 hT hℓ0
    (fun a => hglb.1 (Set.mem_range_self a)) hTE hℓE (fun f hf => hf.1) Z.not_forall_lt_one
    Z.peel_mem Z.exists_valuation_eq_pow_of_top hf₀Rep hS hC hf₀ hF hm hD hcut htie

/-- **Kernel 13 over the radical base `K_E`, for the Artin-Schreier representatives.** This is `Singularity.exists_dominantIndex_one_of_descent_of_radical` for `Rep = Singularity.artinSchreierRep K p t z`. The hypotheses `hRep`, `hRepAS`, `hpos`, `hpeel` and `h2b` are proved. In their place the theorem assumes `hval` (the endpoint `ℓ` is a value of `K`) and `hA36N`: Lemma A3.6 over `K_E` for the generators `z - ℘(s)` with `s ∈ N`. The proof of `hpos` uses that `ℓ` is the greatest lower bound of the values `w (t - e)` with `e ∈ K_E` (`hℓE` and `hℓglb`). -/
theorem exists_dominantIndex_one_of_descent_of_radical_of_artinSchreierRep {E Ω ιE σ : Type*}
    [Field E] [Field Ω] [Algebra K E] [Algebra E M] [IsScalarTower K E M] [Algebra M Ω]
    [Algebra E Ω] [IsScalarTower E M Ω] [Fintype ιE] [Fintype σ] [DecidableEq σ]
    [MulArchimedean W.ValueGroup] (hB : GradedPBasis v p x)
    (hL : ImmediateOver v wN) (hNM : ∀ y : N, W.valuation (algebraMap N M y) = wN y)
    {V : G → AddSubmonoid M} (hV : IsValueGrading W.valuation V)
    (hV0 : ∀ y : N, algebraMap N M y ∈ V 0)
    (hT : IsTranscendentalPseudoLimit W c (algebraMap N M t)) (hℓ0 : ℓ ≠ 0)
    (hTE : IsTranscendentalPseudoLimit W (fun n => algebraMap K E (c n)) (algebraMap N M t))
    (hℓE : ∀ e : E, ℓ ≤ W.valuation (algebraMap N M t - algebraMap E M e))
    (hℓglb : ∀ ℓ' : W.ValueGroup,
      (∀ e : E, ℓ' ≤ W.valuation (algebraMap N M t - algebraMap E M e)) → ℓ' ≤ ℓ)
    {z : N} (hA36N : ∀ s : N, ∀ e : E,
      1 ≤ W.valuation (algebraMap N M (z - (s ^ p - s)) - algebraMap E M e))
    (hval : ∃ y₀ : K, v y₀ = ℓ)
    (htie : ∀ f₀ ∈ artinSchreierRep K p t z, ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight wN t ℓ f₀ j ≤ endpointWeight wN t ℓ f₀ 1) →
      endpointWeight wN t ℓ f₀ J = endpointWeight wN t ℓ f₀ 1 →
      ∃ y ∈ V 0, wN ((hasseDeriv J f₀).eval t) = W.valuation y ^ p)
    {nE : ℕ} {u : σ → K} (hx : ∀ i, ∃ d : σ → ℕ, x i = ∏ j, u j ^ d j) {y : σ → E}
    (hy : ∀ i, y i ^ p ^ nE = algebraMap K E (u i))
    (hEK : ∀ e : E, ∃ b : K, e ^ p ^ nE = algebraMap K E b)
    {deg : (σ → Fin (p ^ nE)) → G} (hdeg : Function.Injective deg)
    (hyV : ∀ a, algebraMap E M (∏ i, y i ^ (a i : ℕ)) ∈ V (deg a))
    {vE : Valuation E W.ValueGroup} {wΩ : Valuation Ω W.ValueGroup} {xE : ιE → E}
    (hBE : GradedPBasis vE p xE) (hLE : ImmediateOver vE wΩ)
    (hMΩ : ∀ y : M, wΩ (algebraMap M Ω y) = W.valuation y) {VΩ : G → AddSubmonoid Ω}
    (hVΩ : IsValueGrading wΩ VΩ) (hVVΩ : ∀ a, ∀ y ∈ V a, algebraMap M Ω y ∈ VΩ a)
    {f : N[X]} (hfRep : f ∈ artinSchreierRep K p t z) (hdegf : f.natDegree < p ^ (nE + 1))
    {θ₁ : Ω} (hθ₁0 : θ₁ ∈ VΩ 0)
    (hθ₁ : θ₁ ^ p - θ₁ = algebraMap M Ω (algebraMap N M (f.eval t)))
    (hA36 : ∀ P : E[X], ∀ b : E, 1 ≤ W.valuation (algebraMap N M (f.eval t) -
      (aeval (algebraMap N M t) P ^ p - aeval (algebraMap N M t) P) - algebraMap E M b)) :
    ∃ g ∈ artinSchreierRep K p t z, IsLinearlyDominant wN t ℓ g ∧
      1 ≤ endpointWeight wN t ℓ g 1 := by
  have : CharP N p := charP_of_injective_algebraMap (algebraMap K N).injective p
  have hglbE : IsGLB (Set.range fun e : E => W.valuation (algebraMap N M t - algebraMap E M e))
      ℓ := ⟨by rintro _ ⟨e, rfl⟩; exact hℓE e,
        fun ℓ' h => hℓglb ℓ' fun e => h (Set.mem_range_self e)⟩
  have hℓ : ∀ a : K, ℓ ≤ W.valuation (algebraMap N M t - algebraMap K M a) := fun a => by
    rw [IsScalarTower.algebraMap_apply K E M]
    exact hℓE _
  have hpos : ∀ f ∈ artinSchreierRep K p t z,
      ¬ ∀ j, 1 ≤ j → endpointWeight wN t ℓ f j < 1 := by
    rintro f ⟨⟨g, rfl⟩, s, hs⟩ hlt
    obtain ⟨e, he⟩ := exists_valuation_eval_sub_lt_one_of_isGLB W.valuation hℓ0 hglbE
      ((g.map (algebraMap K N)).map (algebraMap N M))
      fun j hj => by rw [endpointWeight_map hNM]; exact hlt j hj
    have h1 : ((g.map (algebraMap K N)).map (algebraMap N M)).eval (algebraMap N M t) =
        algebraMap N M (z - (s ^ p - s)) := by
      rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, hs]
    have h2 : ((g.map (algebraMap K N)).map (algebraMap N M)).eval (algebraMap E M e) =
        algebraMap E M (aeval e g) := by
      rw [eval_map_algebraMap, aeval_map_algebraMap, aeval_algebraMap_apply]
    rw [h1, h2] at he
    exact not_lt.2 (hA36N s _) he
  exact exists_dominantIndex_one_of_descent_of_radical hB hL hNM hV hV0 hT hℓ0 hTE hℓE hℓglb
    (fun f hf => hf.1) (fun f hf P => artinSchreierRep.sub_mem hf P) hpos
    (fun f hf b δ => artinSchreierRep.peel_mem hf b δ)
    (exists_valuation_eq_pow_of_top_of_map hNM hT hℓ0 hℓ hval fun f hf => hf.1) htie hx hy
    hEK hdeg hyV hBE hLE hMΩ hVΩ hVVΩ hfRep hdegf hθ₁0 hθ₁ hA36

end Descent

end Singularity
