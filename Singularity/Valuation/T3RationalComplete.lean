/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CompletionDegree
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Automorphisms of a complete field with a finite `p`-basis

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B6 of the proof tree, on rational complete fields. It proves Theorem 7.4.5 of Volume 9 of the handbook (Theorem 6.11.5): a complete valued field `K` of characteristic `p` with a finite `p`-basis `ζ` has an automorphism `φ` with `φ (ζ i) = ζ i + δ i` for each small family `δ`. The map `φ` keeps the values, it moves each element only a little, and it is a homeomorphism. The file also proves the linear bound of Lemma 7.4.4, part 1 (Lemma 6.11.4, part 1), in the form that the construction uses.

The valuations take values in `ℝ≥0`, as in `Singularity/Valuation/T3CompletionDegree.lean`. A valued field is a field `K` with an instance `Valued K ℝ≥0`. The field `K^p` is `Singularity.pthPowers K p`. The additive bound `ν(x) ≥ ν(y) + c` of the handbook is the bound `v x ≤ r * v y` here, with `r = ρ^(-c)` for a fixed `ρ > 1`.

## Main definitions

* `Singularity.T3RationalComplete.mon ζ γ`: the monomial `∏ i, ζ i ^ γ i` for exponents `γ : ι → ℕ`. `Singularity.T3RationalComplete.pmon p ζ β` is the monomial for exponents `β : ι → Fin p`, that is, with entries less than `p`.
* `Singularity.T3RationalComplete.IsPBasisFamily p ζ`: the finite family `ζ` is a `p`-basis of `K`. The `p ^ |ι|` monomials `pmon p ζ β` are linearly independent over `K^p` and span `K`.
* `Singularity.T3RationalComplete.IsPBasisFamily.coeff`: the coefficients of the expansion `g = ∑ β, c β ^ p * pmon p ζ β` of (R2) in the handbook. They are unique (`IsPBasisFamily.coeff_eq`).
* `Singularity.T3RationalComplete.taylorStep` and `Singularity.T3RationalComplete.taylorIter`: the map `ψ ↦ (g ↦ ∑ β, ψ (c β) ^ p * pmon p (ζ + δ) β)` on additive maps, and its iterates from the identity.
* `Singularity.T3RationalComplete.TaylorData`: the hypotheses of the construction, with a constant `Kc` of Lemma 7.4.4, part 1, and a bound `v (δ i) ≤ η * v (ζ i)`.

## Main results

* `Singularity.T3RationalComplete.exists_coeff_bound`: Lemma 7.4.4, part 1 (Lemma 6.11.4, part 1). There is `Kc ≥ 1` with `v (c β ^ p * pmon p ζ β) ≤ Kc * v g` for each `g` and each `β`.
* `Singularity.T3RationalComplete.TaylorData.exists_ringEquiv`: the automorphism of Theorem 7.4.5 (Theorem 6.11.5) for given constants. It maps `ζ i` to `ζ i + δ i`, it keeps the values, `v (φ g - g) ≤ Kc * η * v g`, and it fixes each set `S` with `S ⊆ S^p`.
* `Singularity.T3RationalComplete.exists_algEquiv`: Theorem 7.4.5 (Theorem 6.11.5) over a perfect field `k`. There is `Kc ≥ 1` such that for each `η` with `Kc ^ 2 * (Kc * η) ^ (p - 1) < 1` and each `δ` with `v (δ i) ≤ η * v (ζ i)`, some automorphism `φ` of `K` over `k` maps `ζ i` to `ζ i + δ i`. It keeps the values, `v (φ g - g) ≤ Kc * η * v g`, and `φ` and its inverse are continuous.

## The proof

The handbook defines `φ` by the Taylor series `∑ α, ∂^[α] g * δ ^ α` and bounds the Hasse derivatives with Lemma 7.4.4, part 2. This file uses the same expansion along the `p`-basis but no Hasse derivatives. An automorphism `φ` with `φ (ζ i) = W i`, where `W = ζ + δ`, must satisfy `φ g = ∑ β, φ (c β) ^ p * pmon p W β` if `g = ∑ β, c β ^ p * pmon p ζ β`. So `φ` is a fixed point of the map `Ψ` with `Ψ ψ g = ∑ β, ψ (c β) ^ p * pmon p W β`. Put `L = Kc * η`. If `v (ψ g - ψ' g) ≤ E * v g` for each `g`, then `v (Ψ ψ g - Ψ ψ' g) ≤ Kc * E ^ p * v g` (`taylorStep_sub_le`). The first difference is `L` (`taylorStep_id_sub_le`). Since `p ≥ 2`, the bounds `L * q ^ n` with `q = Kc ^ 2 * L ^ (p - 1) < 1` go to `0` (`bound_step`). So the iterates `ψ n` of `Ψ` from the identity converge (`exists_lim`). The limit `φ` is additive, a fixed point of `Ψ`, and `v (φ g - g) ≤ L * v g`.

The products come from two defects that the same map `E ↦ Kc * E ^ p` or `E ↦ Kc ^ 2 * E ^ p` makes small. The first is `φ (c * ζ ^ γ) - φ c * W ^ γ` (`TaylorData.mul_mon_sub_le`). The expansion of `c` and the division `γ = p * (γ / p) + γ % p` in each entry write it as a sum of `p`-th powers of defects of the same kind. So it is `0`, and `φ (ζ i) = W i`. The second is `φ (x * y) - φ x * φ y` (`TaylorData.mul_sub_le`), which is a sum of `p`-th powers of defects for the coefficients of `x` and `y`. So `φ` is a ring homomorphism. It keeps the values, since `L < 1`. It is surjective: for `y` the series `∑ j, u j` with `u 0 = y` and `u (j + 1) = u j - φ (u j)` converges to an element `g` with `φ g = y`, as in the handbook.

## The scope

* The handbook proves Theorem 7.4.5 for `ν(δ_i) > C_i = ν(ζ_i) + κ p / (p - 1)`, where `κ = log_ρ Kc`. The condition here, `Kc ^ 2 * (Kc * η) ^ (p - 1) < 1` with `v (δ i) ≤ η * v (ζ i)`, is `ν(δ_i) > ν(ζ_i) + κ (p + 1) / (p - 1)` up to the choice of `η`. It is a little stronger. The applications in the handbook, Corollary 7.4.7 and Lemma 7.4.10, part 3, only use that some constant works.
* The bound `v (φ g - g) ≤ Kc * η * v g` replaces `ν(φ(g) - g) ≥ ν(g) + ε`. The map `φ` here is the map of the handbook: both maps are continuous ring homomorphisms over `k` with `φ (ζ i) = ζ i + δ i`, and such a map is determined by the fixed point equation. The file does not prove this uniqueness, and it does not define the Hasse derivatives on `K`.
* Lemma 7.4.3 (Lemma 6.11.3), the Taylor map, and Lemma 7.4.4, part 2 (Lemma 6.11.4, part 2), the bound for the Hasse derivatives, are not proved here. The construction does not need them.
* Theorem 7.4.2 (Theorem 6.11.2), Corollary 7.4.7 (Corollary 6.11.6), Theorem 7.4.9 (Theorem 6.11.8) and Lemma 7.4.10 (Lemma 6.11.9) are not proved here. They need dense subfields, henselizations and the exchange of an element of a `p`-basis.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.4, part 1 (Lemma 6.11.4, part 1), and Theorem 7.4.5 (Theorem 6.11.5), with the expansion (R2).
* The handbook, Volume 9, Section 6.11: Lemma 6.11.4 and Theorem 6.11.5.
* The handbook, Volume 9, Section 7.2: Lemma 7.2.7 (Lemma 6.8.4), the equivalence of norms, through `Singularity.T3CompletionDegree.exists_valuation_coeff_le`.
-/

open scoped NNReal Topology

open Filter

namespace Singularity

namespace T3RationalComplete

section Monomial

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]

/-- **A monomial.** For a family `ζ` and exponents `γ : ι → ℕ`, the product of the powers `ζ i ^ γ i`. -/
def mon (ζ : ι → K) (γ : ι → ℕ) : K :=
  ∏ i, ζ i ^ γ i

/-- **The exponents of a `p`-monomial as natural numbers.** -/
def pexp {p : ℕ} (β : ι → Fin p) : ι → ℕ :=
  fun i => (β i : ℕ)

variable (p : ℕ) in
/-- **A `p`-monomial.** For a family `ζ` and exponents `β : ι → Fin p`, the monomial `∏ i, ζ i ^ β i`. The exponents are less than `p`. -/
def pmon (ζ : ι → K) (β : ι → Fin p) : K :=
  mon ζ (pexp β)

variable (p : ℕ) in
/-- **The quotients of the exponents by `p`.** -/
def divP (γ : ι → ℕ) : ι → ℕ :=
  fun i => γ i / p

/-- **The remainders of the exponents modulo `p`.** -/
def modP {p : ℕ} [hp : Fact p.Prime] (γ : ι → ℕ) : ι → Fin p :=
  fun i => ⟨γ i % p, Nat.mod_lt _ hp.out.pos⟩

theorem pmon_def {p : ℕ} (ζ : ι → K) (β : ι → Fin p) : pmon p ζ β = mon ζ (pexp β) :=
  rfl

/-- **The monomial of a sum of exponents.** -/
theorem mon_add (ζ : ι → K) (γ γ' : ι → ℕ) : mon ζ (γ + γ') = mon ζ γ * mon ζ γ' := by
  simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- **The monomial of one variable.** -/
theorem mon_single [DecidableEq ι] (ζ : ι → K) (i : ι) : mon ζ (Pi.single i 1) = ζ i := by
  rw [mon, Fintype.prod_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, pow_zero],
    Pi.single_eq_same, pow_one]

/-- **The `p`-monomial with the exponent `0` is `1`.** -/
theorem pmon_modP_zero {p : ℕ} [Fact p.Prime] (ζ : ι → K) : pmon p ζ (modP (0 : ι → ℕ)) = 1 := by
  simp [pmon, mon, pexp, modP]

/-- **Division with remainder in the exponents.** For exponents `γ`, the monomial `ζ ^ γ` is `(ζ ^ (γ / p)) ^ p * ζ ^ (γ % p)`, with the division in each entry. -/
theorem mon_eq_pow_mul_pmon (p : ℕ) [Fact p.Prime] (ζ : ι → K) (γ : ι → ℕ) :
    mon ζ γ = mon ζ (divP p γ) ^ p * pmon p ζ (modP γ) := by
  simp only [pmon, pexp, mon, divP, modP, Fin.val_mk]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_add, Nat.div_add_mod']

/-- **A carry in a product of monomials.** The product of the `p`-monomial `ζ ^ α` and the monomial `ζ ^ γ` is `(ζ ^ ((α + γ) / p)) ^ p * ζ ^ ((α + γ) % p)`. -/
theorem pmon_mul_mon {p : ℕ} [Fact p.Prime] (ζ : ι → K) (α : ι → Fin p) (γ : ι → ℕ) :
    pmon p ζ α * mon ζ γ =
      mon ζ (divP p (pexp α + γ)) ^ p * pmon p ζ (modP (pexp α + γ)) := by
  rw [pmon_def, ← mon_add, mon_eq_pow_mul_pmon p ζ (pexp α + γ)]

end Monomial

section Close

variable {K : Type*} [CommRing K] (v : Valuation K ℝ≥0) {η : ℝ≥0}

/-- **A close element has a smaller value.** If `v (a - b) ≤ η * v b` with `η ≤ 1`, then `v a ≤ v b`. -/
theorem valuation_le_of_sub_le (hη : η ≤ 1) {a b : K} (h : v (a - b) ≤ η * v b) : v a ≤ v b :=
  calc v a = v (a - b + b) := by rw [sub_add_cancel]
    _ ≤ max (v (a - b)) (v b) := v.map_add _ _
    _ ≤ v b := max_le (h.trans (mul_le_of_le_one_left zero_le hη)) le_rfl

/-- **Products of close elements are close.** If `a` is close to `b` and `a'` is close to `b'`, with the relative bound `η ≤ 1`, then `a * a'` is close to `b * b'` with the same bound. -/
theorem valuation_mul_sub_mul_le (hη : η ≤ 1) {a b a' b' : K} (h : v (a - b) ≤ η * v b)
    (h' : v (a' - b') ≤ η * v b') : v (a * a' - b * b') ≤ η * v (b * b') := by
  have ha := valuation_le_of_sub_le v hη h
  have e : a * a' - b * b' = a * (a' - b') + (a - b) * b' := by ring
  rw [e, map_mul v b b']
  refine (v.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc v a * v (a' - b') ≤ v b * (η * v b') := mul_le_mul' ha h'
      _ = η * (v b * v b') := by ring
  · rw [map_mul]
    calc v (a - b) * v b' ≤ η * v b * v b' := mul_le_mul_left h _
      _ = η * (v b * v b') := by ring

/-- **Powers of close elements are close.** -/
theorem valuation_pow_sub_pow_le (hη : η ≤ 1) {a b : K} (h : v (a - b) ≤ η * v b) (n : ℕ) :
    v (a ^ n - b ^ n) ≤ η * v (b ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_mul_sub_mul_le v hη ih h

/-- **Finite products of close elements are close.** -/
theorem valuation_prod_sub_prod_le (hη : η ≤ 1) {ι : Type*} (s : Finset ι) {a b : ι → K}
    (h : ∀ i ∈ s, v (a i - b i) ≤ η * v (b i)) :
    v (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤ η * v (∏ i ∈ s, b i) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro j s hj ih h
  rw [Finset.prod_insert hj, Finset.prod_insert hj]
  exact valuation_mul_sub_mul_le v hη (h j (Finset.mem_insert_self j s))
    (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Monomials in close families are close.** -/
theorem valuation_mon_sub_le {ι : Type*} [Fintype ι] (hη : η ≤ 1) {W ζ : ι → K}
    (h : ∀ i, v (W i - ζ i) ≤ η * v (ζ i)) (γ : ι → ℕ) :
    v (mon W γ - mon ζ γ) ≤ η * v (mon ζ γ) :=
  valuation_prod_sub_prod_le v hη Finset.univ fun i _ => valuation_pow_sub_pow_le v hη (h i) (γ i)

end Close

section Geometric

/-- **The step of the bounds.** If `A * L ^ (p - 1) ≤ q ≤ 1`, then `A * (L * q ^ n) ^ p ≤ L * q ^ (n + 1)`. -/
theorem bound_step {p : ℕ} (hp : p ≠ 0) {A L q : ℝ≥0} (hq : A * L ^ (p - 1) ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) : A * (L * q ^ n) ^ p ≤ L * q ^ (n + 1) := by
  have hqn : (q ^ n) ^ p ≤ q ^ n := pow_le_of_le_one zero_le (pow_le_one₀ zero_le hq1) hp
  calc A * (L * q ^ n) ^ p = A * L ^ (p - 1) * L * (q ^ n) ^ p := by
        rw [mul_pow, ← pow_sub_one_mul hp L]
        ring
    _ ≤ q * L * q ^ n := mul_le_mul' (mul_le_mul_left hq L) hqn
    _ = L * q ^ (n + 1) := by ring

/-- **A number below a geometric sequence is `0`.** -/
theorem eq_zero_of_le_geometric {a C q : ℝ≥0} (hq : q < 1) (h : ∀ n : ℕ, a ≤ C * q ^ n) :
    a = 0 := by
  have ht : Tendsto (fun n : ℕ => C * q ^ n) atTop (𝓝 0) := by
    simpa using (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).const_mul C
  exact le_antisymm (ge_of_tendsto' ht h) zero_le

variable {K : Type*} [Field K] [Valued K ℝ≥0]

/-- **Two elements at a distance below a geometric sequence are equal.** -/
theorem eq_of_valuation_sub_le_geometric {x y : K} {C q : ℝ≥0} (hq : q < 1)
    (h : ∀ n : ℕ, Valued.v (x - y) ≤ C * q ^ n) : x = y := by
  have h0 := eq_zero_of_le_geometric hq h
  rwa [Valuation.zero_iff, sub_eq_zero] at h0

/-- **A limit in a complete field.** Let `K` be a complete valued field of rank one, and let `v (u (n + 1) - u n) ≤ B * q ^ n` with `q < 1`. Then there is `x` with `v (x - u n) ≤ B * q ^ n` for each `n`. The proof uses the norm of `Valued.toNormedField` and the closed balls of the ultrametric. -/
theorem exists_lim [CompleteSpace K] [(Valued.v : Valuation K ℝ≥0).IsNontrivial] {u : ℕ → K}
    {B q : ℝ≥0} (hq : q < 1) (hu : ∀ n, Valued.v (u (n + 1) - u n) ≤ B * q ^ n) :
    ∃ x, ∀ n, Valued.v (x - u n) ≤ B * q ^ n := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation K ℝ≥0)
  let := Valued.toNormedField K ℝ≥0
  have hdist : ∀ a b : K, dist a b = ((Valued.v (a - b) : ℝ≥0) : ℝ) := fun a b => by
    rw [dist_eq_norm, T3CompletionDegree.norm_eq]
  have hmn : ∀ n k, Valued.v (u (n + k) - u n) ≤ B * q ^ n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : u (n + (k + 1)) - u n = (u (n + k + 1) - u (n + k)) + (u (n + k) - u n) := by
        rw [← add_assoc]
        ring
      rw [e]
      refine Valuation.map_add_le _ ?_ ih
      exact (hu (n + k)).trans
        (mul_le_mul_right (pow_le_pow_of_le_one zero_le hq.le (Nat.le_add_right n k)) B)
  have hc : CauchySeq u := by
    refine cauchySeq_of_le_geometric (q : ℝ) (B : ℝ) (by exact_mod_cast hq) fun n => ?_
    rw [hdist, Valuation.map_sub_swap]
    exact_mod_cast hu n
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, fun n => ?_⟩
  have hball : x ∈ Metric.closedBall (u n) ((B : ℝ) * (q : ℝ) ^ n) := by
    refine Metric.isClosed_closedBall.mem_of_tendsto hx (eventually_atTop.mpr ⟨n, fun m hm => ?_⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Metric.mem_closedBall, hdist]
    exact_mod_cast hmn n k
  rw [Metric.mem_closedBall, hdist] at hball
  exact_mod_cast hball

/-- **A map that keeps the values is continuous.** Let `K` be a valued field of rank one. An additive map `f` with `v (f x) = v x` for each `x` is continuous. -/
theorem continuous_of_valuation_eq [(Valued.v : Valuation K ℝ≥0).IsNontrivial] {F : Type*}
    [FunLike F K K] [AddMonoidHomClass F K K] (f : F) (hf : ∀ x, Valued.v (f x) = Valued.v x) :
    Continuous f := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation K ℝ≥0)
  let := Valued.toNormedField K ℝ≥0
  exact AddMonoidHomClass.continuous_of_bound f 1 fun x => by
    rw [T3CompletionDegree.norm_eq, T3CompletionDegree.norm_eq, hf, one_mul]

end Geometric

section PBasis

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (p) in
/-- **A finite `p`-basis.** Volume 9, (R2) and Lemma 7.4.4 of the handbook. The family `ζ` is a `p`-basis of `K`: the `p ^ |ι|` monomials `pmon p ζ β` with exponents less than `p` are linearly independent over `K^p`, and they span `K` over `K^p`. -/
def IsPBasisFamily (ζ : ι → K) : Prop :=
  LinearIndependent (pthPowers K p) (pmon p ζ) ∧
    ∀ g : K, g ∈ Submodule.span (pthPowers K p) (Set.range (pmon p ζ))

namespace IsPBasisFamily

variable {ζ : ι → K} (hζ : IsPBasisFamily p ζ)

include hζ in
/-- **The expansion along a `p`-basis.** Volume 9, (R2) of the handbook. Each `g` is a sum `∑ β, c β ^ p * pmon p ζ β`. -/
theorem exists_expansion (g : K) : ∃ c : (ι → Fin p) → K, g = ∑ β, c β ^ p * pmon p ζ β := by
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun (pthPowers K p)).mp (hζ.2 g)
  choose c hc using fun β => T3StepCriterion.exists_pow_eq_of_mem_pthPowers (n β).2
  refine ⟨c, ?_⟩
  rw [← hn]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hc β]
  rfl

include hζ in
/-- **The expansion is unique.** -/
theorem eq_of_sum_eq {c d : (ι → Fin p) → K}
    (h : ∑ β, c β ^ p * pmon p ζ β = ∑ β, d β ^ p * pmon p ζ β) : c = d := by
  funext β
  let n : (ι → Fin p) → pthPowers K p := fun γ =>
    ⟨c γ ^ p - d γ ^ p, sub_mem (pow_mem_pthPowers p _) (pow_mem_pthPowers p _)⟩
  have h0 : ∑ γ, n γ • pmon p ζ γ = 0 := by
    have : ∑ γ, (c γ ^ p - d γ ^ p) * pmon p ζ γ = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, h, sub_self]
    exact this
  have h1 := Fintype.linearIndependent_iff.mp hζ.1 n h0 β
  have h2 : c β ^ p - d β ^ p = 0 := congrArg Subtype.val h1
  rw [← sub_pow_char, pow_eq_zero_iff hp.out.ne_zero, sub_eq_zero] at h2
  exact h2

/-- **The coefficients of the expansion.** The family `c` with `g = ∑ β, c β ^ p * pmon p ζ β`. -/
noncomputable def coeff (g : K) : (ι → Fin p) → K :=
  Classical.choose (hζ.exists_expansion g)

theorem coeff_spec (g : K) : g = ∑ β, hζ.coeff g β ^ p * pmon p ζ β :=
  Classical.choose_spec (hζ.exists_expansion g)

/-- **The coefficients are determined by an expansion.** -/
theorem coeff_eq {g : K} {c : (ι → Fin p) → K} (h : g = ∑ β, c β ^ p * pmon p ζ β) :
    hζ.coeff g = c :=
  hζ.eq_of_sum_eq ((hζ.coeff_spec g).symm.trans h)

theorem coeff_zero : hζ.coeff 0 = 0 :=
  hζ.coeff_eq (by simp [zero_pow hp.out.ne_zero])

theorem coeff_add (g h : K) : hζ.coeff (g + h) = hζ.coeff g + hζ.coeff h := by
  refine hζ.coeff_eq ?_
  calc g + h = (∑ β, hζ.coeff g β ^ p * pmon p ζ β) + ∑ β, hζ.coeff h β ^ p * pmon p ζ β := by
        rw [← hζ.coeff_spec g, ← hζ.coeff_spec h]
    _ = _ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Pi.add_apply, add_pow_char]
        ring

end IsPBasisFamily

/-- **Collecting the terms of a sum of `p`-monomials.** A sum `∑ j ∈ s, f j ^ p * pmon p w (b j)` is the sum over the exponents `β` of `(∑ j with b j = β, f j) ^ p * pmon p w β`. -/
theorem sum_pow_mul_pmon_fiber {J : Type*} (s : Finset J) (f : J → K) (b : J → ι → Fin p)
    (w : ι → K) :
    ∑ j ∈ s, f j ^ p * pmon p w (b j) = ∑ β, (∑ j ∈ s with b j = β, f j) ^ p * pmon p w β := by
  rw [← Finset.sum_fiberwise s b (fun j => f j ^ p * pmon p w (b j))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [sum_pow_char, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

namespace IsPBasisFamily

variable {ζ : ι → K} (hζ : IsPBasisFamily p ζ)

/-- **The coefficients of a sum of `p`-monomials.** -/
theorem coeff_sum {J : Type*} (s : Finset J) (f : J → K) (b : J → ι → Fin p) :
    hζ.coeff (∑ j ∈ s, f j ^ p * pmon p ζ (b j)) = fun β => ∑ j ∈ s with b j = β, f j :=
  hζ.coeff_eq (sum_pow_mul_pmon_fiber s f b ζ)

end IsPBasisFamily

variable {ζ : ι → K} (hζ : IsPBasisFamily p ζ)

/-- **The Taylor step.** For an additive map `ψ` and a family `W`, the additive map `g ↦ ∑ β, ψ (c β) ^ p * pmon p W β`, where `c` is the family of coefficients of `g` along the `p`-basis `ζ`. An automorphism `φ` with `φ (ζ i) = W i` is a fixed point of this map. -/
noncomputable def taylorStep (W : ι → K) (ψ : K →+ K) : K →+ K where
  toFun g := ∑ β, ψ (hζ.coeff g β) ^ p * pmon p W β
  map_zero' := by simp [hζ.coeff_zero, zero_pow hp.out.ne_zero]
  map_add' g h := by
    simp only [hζ.coeff_add, Pi.add_apply, map_add, add_pow_char, add_mul, Finset.sum_add_distrib]

/-- **The iterates of the Taylor step.** `taylorIter hζ W 0` is the identity, and `taylorIter hζ W (n + 1)` is the Taylor step of `taylorIter hζ W n`. -/
noncomputable def taylorIter (W : ι → K) : ℕ → (K →+ K)
  | 0 => AddMonoidHom.id K
  | n + 1 => taylorStep hζ W (taylorIter W n)

theorem taylorStep_apply (W : ι → K) (ψ : K →+ K) (g : K) :
    taylorStep hζ W ψ g = ∑ β, ψ (hζ.coeff g β) ^ p * pmon p W β :=
  rfl

/-- **The Taylor step of a sum of `p`-monomials.** -/
theorem taylorStep_sum (W : ι → K) (ψ : K →+ K) {J : Type*} (s : Finset J) (f : J → K)
    (b : J → ι → Fin p) :
    taylorStep hζ W ψ (∑ j ∈ s, f j ^ p * pmon p ζ (b j)) =
      ∑ j ∈ s, ψ (f j) ^ p * pmon p W (b j) := by
  rw [taylorStep_apply, hζ.coeff_sum]
  simp only [map_sum]
  exact (sum_pow_mul_pmon_fiber s (fun j => ψ (f j)) b W).symm

/-- **The Taylor step of a `p`-th power.** -/
theorem taylorStep_pow (W : ι → K) (ψ : K →+ K) (a : K) :
    taylorStep hζ W ψ (a ^ p) = ψ a ^ p := by
  have h := taylorStep_sum hζ W ψ (Finset.univ : Finset Unit) (fun _ => a)
    (fun _ => modP (0 : ι → ℕ))
  simp only [Finset.univ_unique, Finset.sum_singleton, pmon_modP_zero, mul_one] at h
  exact h

/-- **The iterates fix a set of iterated `p`-th powers.** If each element of `S` is the `p`-th power of an element of `S`, then each iterate of the Taylor step fixes `S`. -/
theorem taylorIter_fix (W : ι → K) {S : Set K} (hS : ∀ s ∈ S, ∃ t ∈ S, t ^ p = s) (n : ℕ) :
    ∀ s ∈ S, taylorIter hζ W n s = s := by
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hS s hs
    show taylorStep hζ W (taylorIter hζ W n) (t ^ p) = t ^ p
    rw [taylorStep_pow, ih t ht]

section Valued

variable [Valued K ℝ≥0]

/-- **The Taylor step is a contraction.** Let `Kc` bound the terms of the expansion, and let the `p`-monomials in `W` have at most the values of those in `ζ`. If `v (ψ g - ψ' g) ≤ E * v g` for each `g`, then `v (Ψ ψ g - Ψ ψ' g) ≤ Kc * E ^ p * v g` for the Taylor step `Ψ`. -/
theorem taylorStep_sub_le {W : ι → K} {Kc E : ℝ≥0}
    (hKc : ∀ g β, Valued.v (hζ.coeff g β ^ p * pmon p ζ β) ≤ Kc * Valued.v g)
    (hW : ∀ β, Valued.v (pmon p W β) ≤ Valued.v (pmon p ζ β)) {ψ ψ' : K →+ K}
    (h : ∀ g, Valued.v (ψ g - ψ' g) ≤ E * Valued.v g) (g : K) :
    Valued.v (taylorStep hζ W ψ g - taylorStep hζ W ψ' g) ≤ Kc * E ^ p * Valued.v g := by
  rw [taylorStep_apply, taylorStep_apply, ← Finset.sum_sub_distrib]
  refine (Valued.v : Valuation K ℝ≥0).map_sum_le fun β _ => ?_
  rw [← sub_mul, ← sub_pow_char, map_mul, map_pow]
  calc Valued.v (ψ (hζ.coeff g β) - ψ' (hζ.coeff g β)) ^ p * Valued.v (pmon p W β)
      ≤ (E * Valued.v (hζ.coeff g β)) ^ p * Valued.v (pmon p ζ β) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le (h _) p) (hW β)
    _ = E ^ p * Valued.v (hζ.coeff g β ^ p * pmon p ζ β) := by
        rw [map_mul, map_pow, mul_pow, mul_assoc]
    _ ≤ E ^ p * (Kc * Valued.v g) := mul_le_mul_right (hKc g β) _
    _ = Kc * E ^ p * Valued.v g := by ring

/-- **The first Taylor step is close to the identity.** If `v (pmon p W β - pmon p ζ β) ≤ η * v (pmon p ζ β)` for each `β`, then `v (Ψ id g - g) ≤ Kc * η * v g`. -/
theorem taylorStep_id_sub_le {W : ι → K} {Kc η : ℝ≥0}
    (hKc : ∀ g β, Valued.v (hζ.coeff g β ^ p * pmon p ζ β) ≤ Kc * Valued.v g)
    (hW : ∀ β, Valued.v (pmon p W β - pmon p ζ β) ≤ η * Valued.v (pmon p ζ β)) (g : K) :
    Valued.v (taylorStep hζ W (AddMonoidHom.id K) g - g) ≤ Kc * η * Valued.v g := by
  have e : taylorStep hζ W (AddMonoidHom.id K) g - g =
      ∑ β, hζ.coeff g β ^ p * (pmon p W β - pmon p ζ β) := by
    simp only [mul_sub, Finset.sum_sub_distrib, taylorStep_apply, AddMonoidHom.id_apply]
    rw [← hζ.coeff_spec g]
  rw [e]
  refine (Valued.v : Valuation K ℝ≥0).map_sum_le fun β _ => ?_
  rw [map_mul]
  calc Valued.v (hζ.coeff g β ^ p) * Valued.v (pmon p W β - pmon p ζ β)
      ≤ Valued.v (hζ.coeff g β ^ p) * (η * Valued.v (pmon p ζ β)) := mul_le_mul_right (hW β) _
    _ = η * Valued.v (hζ.coeff g β ^ p * pmon p ζ β) := by rw [map_mul]; ring
    _ ≤ η * (Kc * Valued.v g) := mul_le_mul_right (hKc g β) _
    _ = Kc * η * Valued.v g := by ring

variable (p) in
/-- **The rate of the construction.** The number `Kc ^ 2 * (Kc * η) ^ (p - 1)`. The construction needs it to be less than `1`. -/
def taylorRate (Kc η : ℝ≥0) : ℝ≥0 :=
  Kc ^ 2 * (Kc * η) ^ (p - 1)

/-- **The hypotheses of the Taylor construction.** Volume 9, Theorem 7.4.5 of the handbook (Theorem 6.11.5). The constant `Kc ≥ 1` is a constant of Lemma 7.4.4, part 1, for the `p`-basis `ζ`, the rate `Kc ^ 2 * (Kc * η) ^ (p - 1)` is less than `1`, and `v (δ i) ≤ η * v (ζ i)` for each `i`. -/
structure TaylorData (Kc η : ℝ≥0) (δ : ι → K) : Prop where
  one_le : 1 ≤ Kc
  coeff_le : ∀ g β, Valued.v (hζ.coeff g β ^ p * pmon p ζ β) ≤ Kc * Valued.v g
  rate_lt : taylorRate p Kc η < 1
  delta_le : ∀ i, Valued.v (δ i) ≤ η * Valued.v (ζ i)

/-- **A limit of the Taylor iterates.** The additive map `φ` is the limit of the iterates `taylorIter hζ (ζ + δ) n`, with the bound `v (φ g - ψ n g) ≤ Kc * η * q ^ n * v g` for the rate `q`. -/
def IsTaylorLimit (Kc η : ℝ≥0) (δ : ι → K) (φ : K →+ K) : Prop :=
  ∀ n g, Valued.v (φ g - taylorIter hζ (ζ + δ) n g) ≤
    Kc * η * taylorRate p Kc η ^ n * Valued.v g

namespace TaylorData

variable {hζ} {Kc η : ℝ≥0} {δ : ι → K} (hT : TaylorData hζ Kc η δ)

include hT

theorem lt_one : Kc * η < 1 := by
  by_contra h
  push Not at h
  have h1 : 1 ≤ (Kc * η) ^ (p - 1) := one_le_pow₀ h
  have h2 : 1 ≤ Kc ^ 2 := one_le_pow₀ hT.one_le
  have h3 : (1 : ℝ≥0) ≤ taylorRate p Kc η :=
    calc (1 : ℝ≥0) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul' h2 h1
  exact (not_le.mpr hT.rate_lt) h3

theorem eta_le : η ≤ Kc * η :=
  le_mul_of_one_le_left zero_le hT.one_le

theorem eta_le_one : η ≤ 1 :=
  hT.eta_le.trans hT.lt_one.le

theorem rate_ge : Kc * (Kc * η) ^ (p - 1) ≤ taylorRate p Kc η := by
  have h : Kc ≤ Kc ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left zero_le hT.one_le
  exact mul_le_mul_left h _

theorem mon_sub (γ : ι → ℕ) :
    Valued.v (mon (ζ + δ) γ - mon ζ γ) ≤ η * Valued.v (mon ζ γ) :=
  valuation_mon_sub_le _ hT.eta_le_one (fun i => by simpa using hT.delta_le i) γ

theorem mon_le (γ : ι → ℕ) : Valued.v (mon (ζ + δ) γ) ≤ Valued.v (mon ζ γ) :=
  valuation_le_of_sub_le _ hT.eta_le_one (hT.mon_sub γ)

theorem pmon_sub (β : ι → Fin p) :
    Valued.v (pmon p (ζ + δ) β - pmon p ζ β) ≤ η * Valued.v (pmon p ζ β) :=
  hT.mon_sub (pexp β)

theorem pmon_le (β : ι → Fin p) : Valued.v (pmon p (ζ + δ) β) ≤ Valued.v (pmon p ζ β) :=
  hT.mon_le (pexp β)

/-- **The iterates form a Cauchy sequence.** `v (ψ (n + 1) g - ψ n g) ≤ Kc * η * q ^ n * v g`. -/
theorem iter_succ_sub_le (n : ℕ) (g : K) :
    Valued.v (taylorIter hζ (ζ + δ) (n + 1) g - taylorIter hζ (ζ + δ) n g) ≤
      Kc * η * taylorRate p Kc η ^ n * Valued.v g := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero, mul_one]
    exact taylorStep_id_sub_le hζ hT.coeff_le hT.pmon_sub g
  | succ n ih =>
    calc _ ≤ Kc * (Kc * η * taylorRate p Kc η ^ n) ^ p * Valued.v g :=
          taylorStep_sub_le hζ hT.coeff_le hT.pmon_le ih g
      _ ≤ Kc * η * taylorRate p Kc η ^ (n + 1) * Valued.v g :=
          mul_le_mul_left (bound_step hp.out.ne_zero hT.rate_ge hT.rate_lt.le n) _

/-- **The iterates converge.** In a complete field of rank one there is an additive limit `φ` of the iterates. -/
theorem exists_limit [CompleteSpace K] [(Valued.v : Valuation K ℝ≥0).IsNontrivial] :
    ∃ φ : K →+ K, IsTaylorLimit hζ Kc η δ φ := by
  have hlim : ∀ g, ∃ x, ∀ n, Valued.v (x - taylorIter hζ (ζ + δ) n g) ≤
      Kc * η * Valued.v g * taylorRate p Kc η ^ n := fun g =>
    exists_lim (u := fun n => taylorIter hζ (ζ + δ) n g) (B := Kc * η * Valued.v g) hT.rate_lt
      fun n => (hT.iter_succ_sub_le n g).trans (le_of_eq (by ring))
  choose f hf using hlim
  have hf' : ∀ n g, Valued.v (f g - taylorIter hζ (ζ + δ) n g) ≤
      Kc * η * taylorRate p Kc η ^ n * Valued.v g := fun n g =>
    (hf g n).trans (le_of_eq (by ring))
  have hadd : ∀ g h, f (g + h) = f g + f h := by
    intro g h
    refine eq_of_valuation_sub_le_geometric (C := Kc * η * max (Valued.v g) (Valued.v h))
      hT.rate_lt fun n => ?_
    have e : f (g + h) - (f g + f h) = (f (g + h) - taylorIter hζ (ζ + δ) n (g + h)) -
        (f g - taylorIter hζ (ζ + δ) n g) - (f h - taylorIter hζ (ζ + δ) n h) := by
      rw [map_add]
      ring
    rw [e]
    have b : ∀ x : K, Valued.v x ≤ max (Valued.v g) (Valued.v h) →
        Kc * η * taylorRate p Kc η ^ n * Valued.v x ≤
          Kc * η * max (Valued.v g) (Valued.v h) * taylorRate p Kc η ^ n := fun x hx =>
      (mul_le_mul_right hx _).trans (le_of_eq (by ring))
    refine ((Valued.v : Valuation K ℝ≥0).map_sub _ _).trans
      (max_le (((Valued.v : Valuation K ℝ≥0).map_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (hf' n _).trans (b _ ((Valued.v : Valuation K ℝ≥0).map_add g h))
    · exact (hf' n _).trans (b _ (le_max_left _ _))
    · exact (hf' n _).trans (b _ (le_max_right _ _))
  exact ⟨AddMonoidHom.mk' f hadd, hf'⟩

variable {φ : K →+ K} (hφ : IsTaylorLimit hζ Kc η δ φ)

include hφ

omit hT in
/-- **The limit moves each element only a little.** `v (φ g - g) ≤ Kc * η * v g`. -/
theorem phi_sub_le (g : K) : Valued.v (φ g - g) ≤ Kc * η * Valued.v g := by
  have h := hφ 0 g
  rw [pow_zero, mul_one] at h
  exact h

theorem phi_le (g : K) : Valued.v (φ g) ≤ Valued.v g :=
  valuation_le_of_sub_le _ hT.lt_one.le (hT.phi_sub_le hφ g)

/-- **The limit is a fixed point of the Taylor step.** -/
theorem step_eq (g : K) : taylorStep hζ (ζ + δ) φ g = φ g := by
  refine eq_of_valuation_sub_le_geometric
    (C := Kc * η * taylorRate p Kc η * Valued.v g) hT.rate_lt fun n => ?_
  have h1 : Valued.v (taylorStep hζ (ζ + δ) φ g - taylorIter hζ (ζ + δ) (n + 1) g) ≤
      Kc * η * taylorRate p Kc η ^ (n + 1) * Valued.v g :=
    (taylorStep_sub_le hζ hT.coeff_le hT.pmon_le (hφ n) g).trans
      (mul_le_mul_left (bound_step hp.out.ne_zero hT.rate_ge hT.rate_lt.le n) _)
  have h2 := hφ (n + 1) g
  have e : taylorStep hζ (ζ + δ) φ g - φ g =
      (taylorStep hζ (ζ + δ) φ g - taylorIter hζ (ζ + δ) (n + 1) g) -
        (φ g - taylorIter hζ (ζ + δ) (n + 1) g) := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le (h1.trans (le_of_eq ?_)) (h2.trans (le_of_eq ?_)))
    <;> ring

/-- **The expansion of the image.** If `g = ∑ β, c β ^ p * pmon p ζ β`, then `φ g = ∑ β, φ (c β) ^ p * pmon p (ζ + δ) β`. -/
theorem phi_eq_sum (g : K) : φ g = ∑ β, φ (hζ.coeff g β) ^ p * pmon p (ζ + δ) β :=
  (hT.step_eq hφ g).symm

theorem phi_sum {J : Type*} (s : Finset J) (f : J → K) (b : J → ι → Fin p) :
    φ (∑ j ∈ s, f j ^ p * pmon p ζ (b j)) = ∑ j ∈ s, φ (f j) ^ p * pmon p (ζ + δ) (b j) := by
  rw [← hT.step_eq hφ (∑ j ∈ s, f j ^ p * pmon p ζ (b j)), taylorStep_sum]

theorem phi_pow (a : K) : φ (a ^ p) = φ a ^ p := by
  rw [← hT.step_eq hφ (a ^ p), taylorStep_pow]

/-- **The limit fixes a set of iterated `p`-th powers.** -/
theorem phi_fix {S : Set K} (hS : ∀ s ∈ S, ∃ t ∈ S, t ^ p = s) {s : K} (hs : s ∈ S) :
    φ s = s := by
  refine eq_of_valuation_sub_le_geometric (C := Kc * η * Valued.v s) hT.rate_lt fun n => ?_
  have h := hφ n s
  rw [taylorIter_fix hζ (ζ + δ) hS n s hs] at h
  exact h.trans (le_of_eq (by ring))

theorem phi_one : φ 1 = 1 :=
  hT.phi_fix hφ (S := {1})
    (fun s hs => ⟨1, Set.mem_singleton 1, by rw [Set.mem_singleton_iff.mp hs, one_pow]⟩)
    (Set.mem_singleton 1)

/-- **The first defect.** `v (φ (c * ζ ^ γ) - φ c * (ζ + δ) ^ γ) ≤ Kc * η * q ^ n * v c * v (ζ ^ γ)` for each `n`. -/
theorem mul_mon_sub_le (n : ℕ) : ∀ c γ, Valued.v (φ (c * mon ζ γ) - φ c * mon (ζ + δ) γ) ≤
    Kc * η * taylorRate p Kc η ^ n * Valued.v c * Valued.v (mon ζ γ) := by
  induction n with
  | zero =>
    intro c γ
    have e : φ (c * mon ζ γ) - φ c * mon (ζ + δ) γ = (φ (c * mon ζ γ) - c * mon ζ γ) -
        (φ c - c) * mon (ζ + δ) γ - c * (mon (ζ + δ) γ - mon ζ γ) := by ring
    rw [e, pow_zero, mul_one]
    refine ((Valued.v : Valuation K ℝ≥0).map_sub _ _).trans
      (max_le (((Valued.v : Valuation K ℝ≥0).map_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (hT.phi_sub_le hφ _).trans (le_of_eq (by rw [map_mul]; ring))
    · rw [map_mul]
      exact mul_le_mul' (hT.phi_sub_le hφ c) (hT.mon_le γ)
    · rw [map_mul]
      calc Valued.v c * Valued.v (mon (ζ + δ) γ - mon ζ γ)
          ≤ Valued.v c * (Kc * η * Valued.v (mon ζ γ)) :=
            mul_le_mul_right ((hT.mon_sub γ).trans (mul_le_mul_left hT.eta_le _)) _
        _ = _ := by ring
  | succ n ih =>
    intro c γ
    have key : φ (c * mon ζ γ) - φ c * mon (ζ + δ) γ =
        ∑ α, (φ (hζ.coeff c α * mon ζ (divP p (pexp α + γ))) -
          φ (hζ.coeff c α) * mon (ζ + δ) (divP p (pexp α + γ))) ^ p *
            pmon p (ζ + δ) (modP (pexp α + γ)) := by
      have h1 : c * mon ζ γ = ∑ α, (hζ.coeff c α * mon ζ (divP p (pexp α + γ))) ^ p *
          pmon p ζ (modP (pexp α + γ)) := by
        calc c * mon ζ γ = (∑ α, hζ.coeff c α ^ p * pmon p ζ α) * mon ζ γ := by
              rw [← hζ.coeff_spec c]
          _ = _ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [mul_assoc, pmon_mul_mon, mul_pow, mul_assoc]
      rw [h1, hT.phi_sum hφ, hT.phi_eq_sum hφ c, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_assoc (φ (hζ.coeff c α) ^ p), pmon_mul_mon, sub_pow_char, mul_pow]
      ring
    rw [key]
    refine (Valued.v : Valuation K ℝ≥0).map_sum_le fun α _ => ?_
    have hv := congrArg (Valued.v : Valuation K ℝ≥0) (pmon_mul_mon ζ α γ)
    simp only [map_mul, map_pow] at hv
    rw [map_mul, map_pow]
    calc _ ≤ (Kc * η * taylorRate p Kc η ^ n * Valued.v (hζ.coeff c α) *
            Valued.v (mon ζ (divP p (pexp α + γ)))) ^ p *
              Valued.v (pmon p ζ (modP (pexp α + γ))) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (ih _ _) p) (hT.pmon_le _)
      _ = (Kc * η * taylorRate p Kc η ^ n) ^ p * Valued.v (hζ.coeff c α) ^ p *
            (Valued.v (mon ζ (divP p (pexp α + γ))) ^ p *
              Valued.v (pmon p ζ (modP (pexp α + γ)))) := by ring
      _ = (Kc * η * taylorRate p Kc η ^ n) ^ p *
            Valued.v (hζ.coeff c α ^ p * pmon p ζ α) * Valued.v (mon ζ γ) := by
          rw [← hv, map_mul, map_pow]
          ring
      _ ≤ (Kc * η * taylorRate p Kc η ^ n) ^ p * (Kc * Valued.v c) * Valued.v (mon ζ γ) :=
          mul_le_mul_left (mul_le_mul_right (hT.coeff_le c α) _) _
      _ = Kc * (Kc * η * taylorRate p Kc η ^ n) ^ p * Valued.v c * Valued.v (mon ζ γ) := by ring
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left
          (bound_step hp.out.ne_zero hT.rate_ge hT.rate_lt.le n) _) _

/-- **The limit maps monomials in `ζ` to monomials in `ζ + δ`.** `φ (c * ζ ^ γ) = φ c * (ζ + δ) ^ γ`. -/
theorem phi_mul_mon (c : K) (γ : ι → ℕ) : φ (c * mon ζ γ) = φ c * mon (ζ + δ) γ :=
  eq_of_valuation_sub_le_geometric (C := Kc * η * Valued.v c * Valued.v (mon ζ γ)) hT.rate_lt
    fun n => (hT.mul_mon_sub_le hφ n c γ).trans (le_of_eq (by ring))

/-- **The limit maps `ζ i` to `ζ i + δ i`.** -/
theorem phi_zeta (i : ι) : φ (ζ i) = ζ i + δ i := by
  have h := hT.phi_mul_mon hφ 1 (Pi.single i 1)
  simp only [one_mul, mon_single, hT.phi_one hφ, Pi.add_apply] at h
  exact h

/-- **The second defect.** `v (φ (x * y) - φ x * φ y) ≤ Kc * η * q ^ n * v x * v y` for each `n`. -/
theorem mul_sub_le (n : ℕ) : ∀ x y, Valued.v (φ (x * y) - φ x * φ y) ≤
    Kc * η * taylorRate p Kc η ^ n * Valued.v x * Valued.v y := by
  induction n with
  | zero =>
    intro x y
    have e : φ (x * y) - φ x * φ y =
        (φ (x * y) - x * y) - (φ x - x) * φ y - x * (φ y - y) := by ring
    rw [e, pow_zero, mul_one]
    refine ((Valued.v : Valuation K ℝ≥0).map_sub _ _).trans
      (max_le (((Valued.v : Valuation K ℝ≥0).map_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (hT.phi_sub_le hφ _).trans (le_of_eq (by rw [map_mul]; ring))
    · rw [map_mul]
      exact mul_le_mul' (hT.phi_sub_le hφ x) (hT.phi_le hφ y)
    · rw [map_mul]
      exact (mul_le_mul_right (hT.phi_sub_le hφ y) _).trans (le_of_eq (by ring))
  | succ n ih =>
    intro x y
    have hxy : x * y = ∑ α, ∑ β, (hζ.coeff x α * hζ.coeff y β) ^ p * mon ζ (pexp α + pexp β) := by
      calc x * y = (∑ α, hζ.coeff x α ^ p * pmon p ζ α) * ∑ β, hζ.coeff y β ^ p * pmon p ζ β := by
            rw [← hζ.coeff_spec x, ← hζ.coeff_spec y]
        _ = _ := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            rw [mon_add, mul_pow]
            simp only [pmon]
            ring
    have key : φ (x * y) - φ x * φ y = ∑ α, ∑ β,
        (φ (hζ.coeff x α * hζ.coeff y β) - φ (hζ.coeff x α) * φ (hζ.coeff y β)) ^ p *
          (pmon p (ζ + δ) α * pmon p (ζ + δ) β) := by
      rw [hxy, map_sum, hT.phi_eq_sum hφ x, hT.phi_eq_sum hφ y, Finset.sum_mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hT.phi_mul_mon hφ, hT.phi_pow hφ, mon_add, sub_pow_char, mul_pow]
      simp only [pmon]
      ring
    rw [key]
    refine (Valued.v : Valuation K ℝ≥0).map_sum_le fun α _ =>
      (Valued.v : Valuation K ℝ≥0).map_sum_le fun β _ => ?_
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_mul]
    calc _ ≤ (Kc * η * taylorRate p Kc η ^ n * Valued.v (hζ.coeff x α) *
            Valued.v (hζ.coeff y β)) ^ p *
              (Valued.v (pmon p ζ α) * Valued.v (pmon p ζ β)) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (ih _ _) p)
            (mul_le_mul' (hT.pmon_le α) (hT.pmon_le β))
      _ = (Kc * η * taylorRate p Kc η ^ n) ^ p * (Valued.v (hζ.coeff x α ^ p * pmon p ζ α) *
            Valued.v (hζ.coeff y β ^ p * pmon p ζ β)) := by
          simp only [map_mul, map_pow]
          ring
      _ ≤ (Kc * η * taylorRate p Kc η ^ n) ^ p * ((Kc * Valued.v x) * (Kc * Valued.v y)) :=
          mul_le_mul_right (mul_le_mul' (hT.coeff_le x α) (hT.coeff_le y β)) _
      _ = Kc ^ 2 * (Kc * η * taylorRate p Kc η ^ n) ^ p * Valued.v x * Valued.v y := by ring
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left
          (bound_step (A := Kc ^ 2) (L := Kc * η) (q := taylorRate p Kc η) hp.out.ne_zero le_rfl
            hT.rate_lt.le n) _) _

theorem phi_mul (x y : K) : φ (x * y) = φ x * φ y :=
  eq_of_valuation_sub_le_geometric (C := Kc * η * Valued.v x * Valued.v y) hT.rate_lt
    fun n => (hT.mul_sub_le hφ n x y).trans (le_of_eq (by ring))

/-- **The limit keeps the values.** -/
theorem phi_valuation (g : K) : Valued.v (φ g) = Valued.v g := by
  by_cases hg : g = 0
  · rw [hg, map_zero φ]
  · refine Valuation.map_eq_of_sub_lt _ ((hT.phi_sub_le hφ g).trans_lt ?_)
    exact mul_lt_of_lt_one_left
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg)) hT.lt_one

/-- **The limit is surjective.** For `y`, the series `∑ j, u j` with `u 0 = y` and `u (j + 1) = u j - φ (u j)` converges to a preimage of `y`. -/
theorem phi_surjective [CompleteSpace K] [(Valued.v : Valuation K ℝ≥0).IsNontrivial] (y : K) :
    ∃ g, φ g = y := by
  let N : K → K := fun x => x - φ x
  let u : ℕ → K := fun j => N^[j] y
  have hu0 : u 0 = y := rfl
  have husucc : ∀ j, u (j + 1) = u j - φ (u j) := fun j => Function.iterate_succ_apply' N j y
  have hub : ∀ j, Valued.v (u j) ≤ Valued.v y * (Kc * η) ^ j := by
    intro j
    induction j with
    | zero => simp [hu0]
    | succ j ih =>
      rw [husucc, Valuation.map_sub_swap, pow_succ]
      calc _ ≤ Kc * η * Valued.v (u j) := hT.phi_sub_le hφ _
        _ ≤ Kc * η * (Valued.v y * (Kc * η) ^ j) := mul_le_mul_right ih _
        _ = _ := by ring
  let s : ℕ → K := fun n => ∑ j ∈ Finset.range n, u j
  have hs : ∀ n, φ (s n) = y - u n := by
    intro n
    induction n with
    | zero => simp [s, hu0]
    | succ n ih =>
      rw [show s (n + 1) = s n + u n from Finset.sum_range_succ _ _, map_add, ih, husucc]
      ring
  obtain ⟨g, hg⟩ := exists_lim (u := s) (B := Valued.v y) hT.lt_one fun n => by
    rw [show s (n + 1) - s n = u n by simp [s, Finset.sum_range_succ]]
    exact hub n
  refine ⟨g, eq_of_valuation_sub_le_geometric (C := Valued.v y) hT.lt_one fun n => ?_⟩
  have e : φ g - y = φ (g - s n) - u n := by
    rw [map_sub, hs]
    ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans
    (max_le ((hT.phi_le hφ _).trans (hg n)) (hub n))

end TaylorData

/-- **The automorphism for given constants.** Volume 9, Theorem 7.4.5 of the handbook (Theorem 6.11.5). Let `K` be a complete valued field of rank one and characteristic `p` with a finite `p`-basis `ζ`, and let the constants `Kc` and `η` and the family `δ` satisfy `TaylorData`. Then there is a ring automorphism `φ` of `K` with `φ (ζ i) = ζ i + δ i` for each `i`. It keeps the values, it satisfies `v (φ g - g) ≤ Kc * η * v g`, and it fixes each set `S` whose elements are `p`-th powers of elements of `S`. -/
theorem TaylorData.exists_ringEquiv {hζ : IsPBasisFamily p ζ} [CompleteSpace K] [(Valued.v : Valuation K ℝ≥0).IsNontrivial]
    {Kc η : ℝ≥0} {δ : ι → K} (hT : TaylorData hζ Kc η δ) :
    ∃ φ : K ≃+* K, (∀ i, φ (ζ i) = ζ i + δ i) ∧ (∀ g, Valued.v (φ g) = Valued.v g) ∧
      (∀ g, Valued.v (φ g - g) ≤ Kc * η * Valued.v g) ∧
      ∀ S : Set K, (∀ s ∈ S, ∃ t ∈ S, t ^ p = s) → ∀ s ∈ S, φ s = s := by
  obtain ⟨φ, hφ⟩ := hT.exists_limit
  let f : K →+* K :=
    { φ with
      map_one' := hT.phi_one hφ
      map_mul' := hT.phi_mul hφ }
  have hsurj : Function.Surjective f := hT.phi_surjective hφ
  refine ⟨RingEquiv.ofBijective f ⟨f.injective, hsurj⟩, fun i => hT.phi_zeta hφ i,
    fun g => hT.phi_valuation hφ g, fun g => hT.phi_sub_le hφ g,
    fun S hS s hs => hT.phi_fix hφ hS hs⟩

/-- **The linear bound.** Volume 9, Lemma 7.4.4, part 1, of the handbook (Lemma 6.11.4, part 1). Let `K` be a complete valued field of rank one and characteristic `p` with a finite `p`-basis `ζ`. There is `Kc ≥ 1` such that `v (c β ^ p * ζ ^ β) ≤ Kc * v g` for each `g = ∑ β, c β ^ p * ζ ^ β` and each `β`. In additive notation, `min_β ν(c_β^p ζ^β) ≥ ν(g) - κ` with `κ = log_ρ Kc`. The proof uses the equivalence of norms of Lemma 7.2.7 (`T3CompletionDegree.exists_valuation_coeff_le`). -/
theorem exists_coeff_bound [CompleteSpace K]
    [(Valued.v : Valuation K ℝ≥0).IsNontrivial] :
    ∃ Kc : ℝ≥0, 1 ≤ Kc ∧ ∀ g β, Valued.v (hζ.coeff g β ^ p * pmon p ζ β) ≤ Kc * Valued.v g := by
  obtain ⟨C, hC⟩ := T3CompletionDegree.exists_valuation_coeff_le hζ.1
  refine ⟨max 1 (C * ∑ β, Valued.v (pmon p ζ β)), le_max_left _ _, fun g β => ?_⟩
  have h : Valued.v (hζ.coeff g β ^ p) ≤ C * Valued.v g := by
    have h0 := hC (fun β => hζ.coeff g β ^ p) (fun β => pow_mem_pthPowers p _) β
    rwa [← hζ.coeff_spec g] at h0
  have hM : Valued.v (pmon p ζ β) ≤ ∑ β, Valued.v (pmon p ζ β) :=
    Finset.single_le_sum (f := fun β => Valued.v (pmon p ζ β)) (fun i _ => zero_le)
      (Finset.mem_univ β)
  rw [map_mul]
  calc Valued.v (hζ.coeff g β ^ p) * Valued.v (pmon p ζ β)
      ≤ (C * Valued.v g) * ∑ β, Valued.v (pmon p ζ β) := mul_le_mul' h hM
    _ = (C * ∑ β, Valued.v (pmon p ζ β)) * Valued.v g := by ring
    _ ≤ max 1 (C * ∑ β, Valued.v (pmon p ζ β)) * Valued.v g :=
        mul_le_mul_left (le_max_right _ _) _

include hζ in
/-- **Automorphisms of a complete field.** Volume 9, Theorem 7.4.5 of the handbook (Theorem 6.11.5). Let `K` be a complete valued field of rank one and characteristic `p` with a finite `p`-basis `ζ`, and let `k` be a perfect field with an algebra map into `K`. There is a constant `Kc ≥ 1` with the following property. Let `η` satisfy `Kc ^ 2 * (Kc * η) ^ (p - 1) < 1`, and let `v (δ i) ≤ η * v (ζ i)` for each `i`. Then there is an automorphism `φ` of `K` over `k` with `φ (ζ i) = ζ i + δ i` for each `i`. It keeps the values, `v (φ g - g) ≤ Kc * η * v g` for each `g`, and `φ` and its inverse are continuous. -/
theorem exists_algEquiv (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p] [Algebra k K]
    [CompleteSpace K] [(Valued.v : Valuation K ℝ≥0).IsNontrivial] :
    ∃ Kc : ℝ≥0, 1 ≤ Kc ∧ ∀ η : ℝ≥0, Kc ^ 2 * (Kc * η) ^ (p - 1) < 1 → ∀ δ : ι → K,
      (∀ i, Valued.v (δ i) ≤ η * Valued.v (ζ i)) →
      ∃ φ : K ≃ₐ[k] K, (∀ i, φ (ζ i) = ζ i + δ i) ∧ (∀ g, Valued.v (φ g) = Valued.v g) ∧
        (∀ g, Valued.v (φ g - g) ≤ Kc * η * Valued.v g) ∧ Continuous φ ∧ Continuous φ.symm := by
  obtain ⟨Kc, h1, hc⟩ := exists_coeff_bound hζ
  refine ⟨Kc, h1, fun η hη δ hδ => ?_⟩
  obtain ⟨φ, hζδ, hval, hsub, hfix⟩ := (TaylorData.mk h1 hc hη hδ).exists_ringEquiv
  have hk : ∀ c : k, φ (algebraMap k K c) = algebraMap k K c := fun c =>
    hfix (Set.range (algebraMap k K))
      (by
        rintro _ ⟨c, rfl⟩
        exact ⟨algebraMap k K ((frobeniusEquiv k p).symm c), ⟨_, rfl⟩,
          by rw [← map_pow, frobeniusEquiv_symm_pow_p]⟩)
      _ ⟨c, rfl⟩
  let ψ : K ≃ₐ[k] K := AlgEquiv.ofRingEquiv hk
  have hψ : ∀ g, ψ g = φ g := fun _ => rfl
  have hval' : ∀ g, Valued.v (ψ g) = Valued.v g := fun g => by rw [hψ, hval]
  have hsymm : ∀ g, Valued.v (ψ.symm g) = Valued.v g := fun g => by
    conv_rhs => rw [← ψ.apply_symm_apply g]
    rw [hval']
  refine ⟨ψ, fun i => by rw [hψ, hζδ], hval', fun g => by rw [hψ]; exact hsub g,
    continuous_of_valuation_eq ψ hval', continuous_of_valuation_eq ψ.symm hsymm⟩

end Valued

end PBasis

end T3RationalComplete

end Singularity
