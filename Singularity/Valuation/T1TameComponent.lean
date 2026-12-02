/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1ChainTameDescent
import Singularity.Valuation.T1HahnBase
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Trace.Basic

/-!
# The graded component of the tame descent for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). Target T1 is a case of local uniformization in characteristic `p`: a function field `K` of transcendence degree `r + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ r`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

The file `Singularity/Valuation/T1ChainTameDescent.lean` reduces `TameDescent` to `HenselizationDense` and to the hypothesis `TameComponent` (Volume 9, Proposition 4.6.2 of the handbook, Steps 1 to 3, with Lemma 4.6.1). This file reduces `TameComponent` to `Perturbation` (Lemma 4.5.18) and to two smaller named hypotheses, `ConjugateApproximation` (Lemmas 4.5.8 and 4.5.11) and `SwapCoordinate` (Lemma 4.5.10). The file proves the Galois action, the conjugate coordinates, the components and the averaging.

## The setting

We use the notation of `Singularity/Valuation/T1ChainTameDescent.lean`. The field `Ω` is an algebraic closure of `K`, `F^h` is the henselization of the image of `K` in `Ω`, `n₀ ≥ 1` is prime to `p`, `y_i ^ n₀ = x_i`, `K' = k(y)^h` and `M = F^h(y) = F^h ⊔ k(y)`. The element `θ` is a coordinate of `M` over `K'`. We write `w` for the valuation of `Ω`, in multiplicative notation, and `v` for the additive valuation of the handbook.

## Main results

* `Singularity.T1TameComponent.tameComponent_holds` (Proposition 4.6.2, Steps 1 to 3, with Lemma 4.6.1): `ConjugateApproximation`, `SwapCoordinate` and `Perturbation` give `TameComponent`.
* `Singularity.T1TameComponent.tameDescent_holds`: with `HenselizationDense`, the same hypotheses give `TameDescent`.
* `Singularity.T1TameComponent.isCoordinate_apply` (Proposition 4.6.2, Step 1, first part): for each automorphism `τ` of `Ω` over `F^h`, `τ θ` is a coordinate of `M` over `K'` with the same distance.
* `Singularity.T1TameComponent.valuation_apply_eq` (Lemma 4.6.1, first part): each automorphism of `Ω` over `F^h` keeps `w`.
* `Singularity.T1TameComponent.apply_mem_sup` and `Singularity.T1TameComponent.apply_mem_henselization_range` (Lemma 4.6.1): each automorphism of `Ω` over `F^h` maps `M` and `K'` into themselves.
* `Singularity.T1TameComponent.sum_prod_pow_eq_ite`: the orthogonality of the characters of `(μ_{n₀})^r`.

## The proof

Let `G = Gal(F^h(y) / F^h)`. This extension is Galois, because `n₀` is prime to `p` and each conjugate of `y_i` is `ζ y_i` with `ζ ^ n₀ = 1`, and `ζ ∈ k`. Each `σ ∈ G` lifts to an automorphism `σ'` of `Ω` over `F^h`, and `σ'` keeps `w` since `F^h` is henselian. So `σ' θ` is a coordinate of `M` with the distance of `θ`. The hypothesis `ConjugateApproximation` gives `P_σ ∈ K'[X]` with `v(σ' θ - P_σ(θ)) > λ'`, `v(P_σ^{[1]}(θ)) = 0` and `v(P_σ^{[i]}(θ)) + (i - 1) λ' > 0` for `i ≥ 2`. Here `λ'` is the distance of `θ`. For `a ∈ (ℤ / n₀)^r` put `ψ_a(σ) = y^a / σ'(y^a)`, a root of unity in `k`, `P_(a) = ∑_σ ψ_a(σ) P_σ` and `T_a = ∑_σ ψ_a(σ) σ' θ`. Then `T_a = y^a s_a` with `s_a = ∑_σ σ(θ / y^a)`, the trace of `θ / y^a`, so `s_a ∈ F^h`. The sum of the `ψ_a(σ)` over `a` is `n₀ ^ r` for `σ = 1` and `0` otherwise. So the sum of the `P_(a)^{[1]}(θ)` over `a` is `n₀ ^ r P_1^{[1]}(θ)`, which has the value `0`, and one `a` has `v(P_(a)^{[1]}(θ)) = 0`. The hypothesis `SwapCoordinate` says that `P_(a)(θ)` is a coordinate of `M` with a distance at most `λ'`. Last, `v(T_a - P_(a)(θ)) > λ'`, and `Perturbation` says that `T_a` is a coordinate of `M`.

We do not divide by `|G|`. The handbook uses `|G|⁻¹ ∑_σ`, and the factor `|G|` changes nothing in the values.

## The hypotheses

* `ConjugateApproximation` (Lemmas 4.5.8 and 4.5.11): for two coordinates `θ`, `θ'` of the same field with the same distance `λ'`, there is `P ∈ B[X]` with `v(θ' - P(θ)) > λ'`, `β_1(P) = 0` and `β_i(P) + i λ' > λ'` for `i ≥ 2`.
* `SwapCoordinate` (Lemma 4.5.10, for `β_1 = 0`): such a `P` gives a coordinate `P(θ)` with a distance at most `λ'`.
* `Singularity.T1DescentAssembly.Perturbation` (Lemma 4.5.18).

## What is not proved

* `ConjugateApproximation` and `SwapCoordinate` are not proved in this file. Their proofs in the handbook use the approximation of Lemma 4.5.8, Lemmas 4.5.6 and 4.5.7 on the values of polynomials near a coordinate, and Krasner's lemma.
* Target T1 is not proved here.

## References

* The handbook, Volume 9, Section 4.5 (Lemmas 4.5.8, 4.5.10, 4.5.11 and 4.5.18) and Section 4.6 (Lemma 4.6.1 and Proposition 4.6.2).
-/

open Polynomial IntermediateField

namespace Singularity

namespace T1TameComponent

universe u

open T1DescentAssembly T1RationalChart T1LocalUniformization T1ChainTameDescent

/-! ### Automorphisms and henselizations -/

section Transport

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- An automorphism `τ` of `Ω` that keeps the valuation maps a henselian field to a henselian field. -/
theorem isHenselianIn_map (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ u, W.valuation (τ u) = W.valuation u)
    {H : IntermediateField k Ω} (hH : IsHenselianIn W.valuation H) :
    IsHenselianIn W.valuation (H.map (τ : Ω →ₐ[k] Ω)) := by
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap H Ω)) := hH
  set e := H.equivMap (τ : Ω →ₐ[k] Ω)
  have hmem : ∀ a : H, a ∈ W.valuation.valuationSubring.comap (algebraMap H Ω) ↔
      e a ∈ W.valuation.valuationSubring.comap (algebraMap (H.map (τ : Ω →ₐ[k] Ω)) Ω) := by
    intro a
    simp only [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
    show W.valuation (a : Ω) ≤ 1 ↔ W.valuation (τ a) ≤ 1
    rw [hτ]
  let φ : W.valuation.valuationSubring.comap (algebraMap H Ω) ≃+*
      W.valuation.valuationSubring.comap (algebraMap (H.map (τ : Ω →ₐ[k] Ω)) Ω) :=
    { toFun := fun a => ⟨e a.1, (hmem a.1).1 a.2⟩
      invFun := fun b => ⟨e.symm b.1, (hmem _).2 (by rw [e.apply_symm_apply]; exact b.2)⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1)
      map_mul' := fun a b => Subtype.ext (map_mul e a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add e a.1 b.1) }
  exact henselianLocalRing_of_ringEquiv φ

/-- Let `σ` keep the valuation and map `R` into `R`. Then `σ` maps `R^h` into `R^h`. -/
theorem apply_mem_henselization [IsAlgClosed Ω] (σ : Ω ≃ₐ[k] Ω)
    (hσ : ∀ u, W.valuation (σ u) = W.valuation u) {R : IntermediateField k Ω}
    (hR : ∀ u ∈ R, σ u ∈ R) {b : Ω} (hb : b ∈ henselization W.valuation R) :
    σ b ∈ henselization W.valuation R := by
  have hσ' : ∀ u, W.valuation (σ.symm u) = W.valuation u := fun u => by
    rw [← hσ (σ.symm u), σ.apply_symm_apply]
  have hle : henselization W.valuation R ≤
      (henselization W.valuation R).map (σ.symm : Ω →ₐ[k] Ω) := by
    refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
      (isHenselianIn_map σ.symm hσ' (isHenselizationIn_henselization _ _).isHenselianIn) ?_
    intro u hu
    exact ⟨σ u, (isHenselizationIn_henselization _ _).le (hR u hu), σ.symm_apply_apply u⟩
  obtain ⟨c, hc, hcb⟩ := hle hb
  have hcb' : σ.symm c = b := hcb
  rw [← hcb', σ.apply_symm_apply]
  exact hc

/-- Let `σ` map each element of `S` into `k(S)`. Then `σ` maps `k(S)` into `k(S)`. -/
theorem apply_mem_adjoin (σ : Ω →ₐ[k] Ω) {S : Set Ω} (hS : ∀ u ∈ S, σ u ∈ adjoin k S) {u : Ω}
    (hu : u ∈ adjoin k S) : σ u ∈ adjoin k S := by
  have h : (adjoin k S).map σ ≤ adjoin k S := by
    rw [adjoin_map]
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hS v hv
  exact h ⟨u, hu, rfl⟩

end Transport

/-! ### Sums of roots of unity -/

section Sums

variable {Ω : Type*} [Field Ω] [DecidableEq Ω]

/-- Let `d ^ n = 1`. Then `∑_{j < n} d ^ j` is `n` for `d = 1` and `0` otherwise. -/
theorem sum_pow_eq_ite {n : ℕ} {d : Ω} (hd : d ^ n = 1) :
    ∑ j : Fin n, d ^ (j : ℕ) = if d = 1 then (n : Ω) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => d ^ j) n]
  split_ifs with h
  · simp [h]
  · have h2 := geom_sum_mul d n
    rw [hd, sub_self, mul_eq_zero] at h2
    exact h2.resolve_right (sub_ne_zero.2 h)

/-- **The orthogonality of the characters.** Let `d_i ^ n = 1` for each `i`. Then the sum of the products `∏_i d_i ^ (a_i)` over all `a : ι → Fin n` is `n ^ |ι|` if each `d_i` is `1`, and `0` otherwise. -/
theorem sum_prod_pow_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {d : ι → Ω}
    (hd : ∀ i, d i ^ n = 1) :
    ∑ a : ι → Fin n, ∏ i, d i ^ (a i : ℕ) =
      if ∀ i, d i = 1 then (n : Ω) ^ Fintype.card ι else 0 := by
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset (Fin n)))
    (fun i (j : Fin n) => d i ^ (j : ℕ))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp only [sum_pow_eq_ite (hd _)]
  split_ifs with h1
  · simp [h1]
  · obtain ⟨i, hi⟩ := not_forall.1 h1
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end Sums

/-! ### Roots of unity -/

section Roots

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- Let `k` be algebraically closed. Each root of unity of `Ω` is in the image of `k`. -/
theorem exists_algebraMap_eq_of_pow_eq_one [IsAlgClosed k] {n : ℕ} (hn : 0 < n) {ξ : Ω}
    (h : ξ ^ n = 1) : ∃ ζ : k, algebraMap k Ω ζ = ξ := by
  have hint : IsIntegral k ξ := ⟨X ^ n - C 1, monic_X_pow_sub_C 1 hn.ne', by simp [h]⟩
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one k ξ
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)))

/-- Let `k` have the characteristic `p` and let `n` be prime to `p`. Then `n ≠ 0` in `k`. -/
theorem natCast_ne_zero_of_coprime {p : ℕ} [CharP k p] {n : ℕ} (hcop : n.Coprime p) :
    (n : k) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff k p] at h
  exact CharP.char_ne_one k p (Nat.Coprime.eq_one_of_dvd hcop.symm h)

end Roots
/-! ### The action of the automorphisms over a henselian field -/

section Henselization

variable {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] {W : ValuationSubring Ω}

/-- The field `Ω` is algebraic over `F^h`, the henselization of the image of `K`. -/
theorem isAlgebraic_henselization [Algebra.IsAlgebraic K Ω] :
    Algebra.IsAlgebraic (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) Ω := by
  refine ⟨fun u => ?_⟩
  have hmem : ∀ c : K,
      algebraMap K Ω c ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange :=
    fun c => (isHenselizationIn_henselization W.valuation _).le (AlgHom.mem_fieldRange.2 ⟨c, rfl⟩)
  exact (Algebra.IsAlgebraic.isAlgebraic (R := K) u).ringHom_of_comp_eq
    ((algebraMap K Ω).codRestrict _ hmem) (RingHom.id Ω)
    (fun a b h => (algebraMap K Ω).injective (congrArg Subtype.val h)) (RingHom.ext fun _ => rfl)

end Henselization

section Action

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {F : IntermediateField k Ω}

/-- An automorphism of `Ω` over `F` fixes each element of `F`. -/
theorem apply_of_mem (τ : Ω ≃ₐ[F] Ω) {c : Ω} (hc : c ∈ F) : τ c = c :=
  τ.commutes ⟨c, hc⟩

/-- **The automorphisms keep the valuation** (Lemma 4.6.1, first part). Let `F` be henselian and let `Ω` be algebraic over `F`. Then each conjugate of `u` over `F` has the value of `u`. -/
theorem valuation_apply_eq [IsAlgClosed Ω] (hF : IsHenselianIn W.valuation F)
    [Algebra.IsAlgebraic F Ω] (τ : Ω ≃ₐ[F] Ω) (u : Ω) : W.valuation (τ u) = W.valuation u := by
  have hH : HenselianLocalRing (W.comap (algebraMap F Ω)) := by
    unfold IsHenselianIn at hF
    rwa [ValuationSubring.valuationSubring_valuation] at hF
  exact valuation_eq_of_isConjRoot_of_henselian W (Algebra.IsAlgebraic.isAlgebraic u).isIntegral
    (isConjRoot_of_algEquiv u τ)

/-- Let `u ^ n ∈ F`. Then `(τ u / u) ^ n = 1`. -/
theorem apply_div_pow_eq_one (τ : Ω ≃ₐ[F] Ω) {n : ℕ} {u : Ω} (hu0 : u ≠ 0) (hu : u ^ n ∈ F) :
    (τ u / u) ^ n = 1 := by
  rw [div_pow, ← map_pow, apply_of_mem τ hu, div_self (pow_ne_zero _ hu0)]

/-- Let `u ^ n ∈ F`. Then `(u / τ u) ^ n = 1`. -/
theorem div_apply_pow_eq_one (τ : Ω ≃ₐ[F] Ω) {n : ℕ} {u : Ω} (hu0 : u ≠ 0) (hu : u ^ n ∈ F) :
    (u / τ u) ^ n = 1 := by
  rw [div_pow, ← map_pow, apply_of_mem τ hu, div_self (pow_ne_zero _ hu0)]

/-- **The Kummer action.** Let `u ≠ 0` and `u ^ n ∈ F` with `n ≥ 1`. Then `τ u = ζ u` with `ζ ∈ k`. -/
theorem exists_apply_eq_mul [IsAlgClosed k] (τ : Ω ≃ₐ[F] Ω) {n : ℕ} (hn : 0 < n) {u : Ω}
    (hu0 : u ≠ 0) (hu : u ^ n ∈ F) : ∃ ζ : k, τ u = algebraMap k Ω ζ * u := by
  obtain ⟨ζ, hζ⟩ := exists_algebraMap_eq_of_pow_eq_one (k := k) hn (apply_div_pow_eq_one τ hu0 hu)
  exact ⟨ζ, by rw [hζ, div_mul_cancel₀ _ hu0]⟩

/-- An automorphism of `Ω` over `F` maps `k(y)` into `k(y)` if `y_i ^ n₀ ∈ F`. -/
theorem apply_mem_adjoin_range [IsAlgClosed k] (τ : Ω ≃ₐ[F] Ω) {r n₀ : ℕ} (hn₀ : 0 < n₀)
    {y : Fin r → Ω} (hy0 : ∀ i, y i ≠ 0) (hyF : ∀ i, y i ^ n₀ ∈ F) {u : Ω}
    (hu : u ∈ adjoin k (Set.range y)) : τ u ∈ adjoin k (Set.range y) := by
  refine apply_mem_adjoin ((τ : Ω →ₐ[F] Ω).restrictScalars k) ?_ hu
  rintro _ ⟨i, rfl⟩
  obtain ⟨ζ, hζ⟩ := exists_apply_eq_mul τ hn₀ (hy0 i) (hyF i)
  show τ (y i) ∈ adjoin k (Set.range y)
  rw [hζ]
  exact mul_mem (IntermediateField.algebraMap_mem _ ζ) (subset_adjoin k _ ⟨i, rfl⟩)

/-- **The automorphisms keep `K'`** (Lemma 4.6.1). Let `F` be henselian, let `Ω` be algebraic over `F` and let `y_i ^ n₀ ∈ F`. Then an automorphism of `Ω` over `F` maps `K' = k(y)^h` into `K'`. -/
theorem apply_mem_henselization_range [IsAlgClosed k] [IsAlgClosed Ω]
    (hF : IsHenselianIn W.valuation F) [Algebra.IsAlgebraic F Ω] (τ : Ω ≃ₐ[F] Ω) {r n₀ : ℕ}
    (hn₀ : 0 < n₀) {y : Fin r → Ω} (hy0 : ∀ i, y i ≠ 0) (hyF : ∀ i, y i ^ n₀ ∈ F) {b : Ω}
    (hb : b ∈ henselization W.valuation (adjoin k (Set.range y))) :
    τ b ∈ henselization W.valuation (adjoin k (Set.range y)) :=
  apply_mem_henselization (τ.restrictScalars k) (fun u => valuation_apply_eq hF τ u)
    (fun _ hu => apply_mem_adjoin_range τ hn₀ hy0 hyF hu) hb

/-- **The automorphisms keep `M`** (Lemma 4.6.1). An automorphism of `Ω` over `F` maps `F ⊔ k(y)` into `F ⊔ k(y)` if `y_i ^ n₀ ∈ F`. -/
theorem apply_mem_sup [IsAlgClosed k] (τ : Ω ≃ₐ[F] Ω) {r n₀ : ℕ} (hn₀ : 0 < n₀)
    {y : Fin r → Ω} (hy0 : ∀ i, y i ≠ 0) (hyF : ∀ i, y i ^ n₀ ∈ F) {u : Ω}
    (hu : u ∈ F ⊔ adjoin k (Set.range y)) : τ u ∈ F ⊔ adjoin k (Set.range y) := by
  have hM : F ⊔ adjoin k (Set.range y) = adjoin k ((F : Set Ω) ∪ Set.range y) := by
    rw [adjoin_union, adjoin_self]
  rw [hM] at hu ⊢
  refine apply_mem_adjoin ((τ : Ω →ₐ[F] Ω).restrictScalars k) ?_ hu
  rintro v (hv | ⟨i, rfl⟩)
  · show τ v ∈ _
    rw [apply_of_mem τ hv]
    exact subset_adjoin k _ (Or.inl hv)
  · obtain ⟨ζ, hζ⟩ := exists_apply_eq_mul τ hn₀ (hy0 i) (hyF i)
    show τ (y i) ∈ _
    rw [hζ]
    exact mul_mem (IntermediateField.algebraMap_mem _ ζ) (subset_adjoin k _ (Or.inr ⟨i, rfl⟩))

/-- **The conjugate coordinates** (Proposition 4.6.2, Step 1, first part). Let `F` be henselian, let `Ω` be algebraic over `F`, let `y_i ^ n₀ ∈ F`, let `θ` be a coordinate of `M = F ⊔ k(y)` over `K' = k(y)^h`, and let `τ` be an automorphism of `Ω` over `F`. Then `τ θ` is a coordinate of `M` over `K'`, and `τ θ` and `θ` have the same distance to `K'`: an element `c` bounds the distance of `θ` if and only if it bounds the distance of `τ θ`.

Proof. The automorphism `τ` keeps `w`, `K'` and `M`, and `w(τ θ - b) = w(θ - τ⁻¹ b)`. The field `k(y, τ θ)^h` is in `M`, because `M` is henselian. The field `τ⁻¹(k(y, τ θ)^h)` is henselian and contains `θ` and `y`, so it contains `M`. Since `τ⁻¹ M ⊆ M`, this gives `M ⊆ k(y, τ θ)^h`. The elements `τ θ, τ y` are algebraically independent, and `τ y_i = ζ_i y_i` with `ζ_i ∈ k`. -/
theorem isCoordinate_apply [IsAlgClosed k] [IsAlgClosed Ω] (hF : IsHenselianIn W.valuation F)
    [Algebra.IsAlgebraic F Ω] (τ : Ω ≃ₐ[F] Ω) {r n₀ : ℕ} (hn₀ : 0 < n₀) {y : Fin r → Ω}
    (hy0 : ∀ i, y i ≠ 0) (hyF : ∀ i, y i ^ n₀ ∈ F) {θ : Ω}
    (hθ : IsCoordinate k W y (F ⊔ adjoin k (Set.range y)) θ) :
    IsCoordinate k W y (F ⊔ adjoin k (Set.range y)) (τ θ) ∧
      ∀ c : Ω, (∀ b ∈ henselization W.valuation (adjoin k (Set.range y)),
          W.valuation c ≤ W.valuation (θ - b)) ↔
        ∀ b ∈ henselization W.valuation (adjoin k (Set.range y)),
          W.valuation c ≤ W.valuation (τ θ - b) := by
  set M := F ⊔ adjoin k (Set.range y) with hM
  set B := henselization W.valuation (adjoin k (Set.range y)) with hB
  have hYM : ∀ i, y i ∈ M := fun i =>
    (le_sup_right : adjoin k (Set.range y) ≤ M) (subset_adjoin k _ ⟨i, rfl⟩)
  have hdist : ∀ c : Ω, (∀ b ∈ B, W.valuation c ≤ W.valuation (θ - b)) ↔
      ∀ b ∈ B, W.valuation c ≤ W.valuation (τ θ - b) := by
    intro c
    constructor
    · intro h b hb
      have h1 := h _ (apply_mem_henselization_range hF τ.symm hn₀ hy0 hyF hb)
      have h2 : W.valuation (θ - τ.symm b) = W.valuation (τ θ - b) := by
        rw [← valuation_apply_eq hF τ (θ - τ.symm b), _root_.map_sub, τ.apply_symm_apply]
      rwa [h2] at h1
    · intro h b hb
      have h1 := h _ (apply_mem_henselization_range hF τ hn₀ hy0 hyF hb)
      rwa [← _root_.map_sub, valuation_apply_eq hF τ] at h1
  refine ⟨⟨?_, ?_, hθ.value, hθ.residue, ?_⟩, hdist⟩
  · have h1 : AlgebraicIndependent k ((τ.restrictScalars k : Ω →ₐ[k] Ω) ∘
        fun o : Option (Fin r) => o.elim θ y) :=
      hθ.algebraicIndependent.map' (τ.restrictScalars k).injective
    refine algebraicIndependent_of_isAlgebraic h1 fun o => isAlgebraic_of_mem ?_
    cases o with
    | none =>
      show τ θ ∈ _
      exact Algebra.subset_adjoin ⟨none, rfl⟩
    | some i =>
      obtain ⟨ζ, hζ⟩ := exists_apply_eq_mul τ hn₀ (hy0 i) (hyF i)
      show τ (y i) ∈ _
      rw [hζ]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ ζ)
        (Algebra.subset_adjoin ⟨some i, rfl⟩)
  · have hτθ : τ θ ∈ M := apply_mem_sup τ hn₀ hy0 hyF hθ.mem
    have hMh : IsHenselianIn W.valuation M := by
      rw [← hθ.henselization_eq]
      exact (isHenselizationIn_henselization _ _).isHenselianIn
    apply le_antisymm
    · refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn M hMh (adjoin_le_iff.2 ?_)
      refine Set.insert_subset_iff.2 ⟨hτθ, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact hYM i
    · have hle : M ≤ (henselization W.valuation (adjoin k (insert (τ θ) (Set.range y)))).map
          (τ.symm.restrictScalars k : Ω →ₐ[k] Ω) := by
        rw [← hθ.henselization_eq]
        refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
          (isHenselianIn_map (τ.symm.restrictScalars k) (fun u => valuation_apply_eq hF τ.symm u)
            (isHenselizationIn_henselization _ _).isHenselianIn) (adjoin_le_iff.2 ?_)
        refine Set.insert_subset_iff.2 ⟨⟨τ θ, (isHenselizationIn_henselization _ _).le
          (subset_adjoin k _ (Set.mem_insert _ _)), τ.symm_apply_apply θ⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        obtain ⟨ζ, hζ⟩ := exists_apply_eq_mul τ hn₀ (hy0 i) (hyF i)
        refine ⟨τ (y i), (isHenselizationIn_henselization _ _).le ?_, τ.symm_apply_apply _⟩
        rw [hζ]
        exact mul_mem (IntermediateField.algebraMap_mem _ ζ)
          (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
      intro u hu
      obtain ⟨v, hv, hvu⟩ := hle (apply_mem_sup τ.symm hn₀ hy0 hyF hu)
      have hvu1 : τ.symm v = τ.symm u := hvu
      have hvu' : v = u := τ.symm.injective hvu1
      rwa [← hvu']
  · obtain ⟨y₀, hy₀, hd⟩ := hθ.distance
    exact ⟨y₀, hy₀, (hdist y₀).1 hd⟩

end Action

/-! ### The hypotheses -/

section Hypotheses

/-- **The approximation of a conjugate** (Volume 9, Lemmas 4.5.8 and 4.5.11 of the handbook, as used in Step 1 of Proposition 4.6.2). In the setting of Target T1, let `B = k(z)^h` be a henselian monomial base, and let `θ` and `θ'` be coordinates of the same field `L` over `B` with the same distance `λ'`. Then there is `P ∈ B[X]` such that, in additive notation:

* `v(θ' - P(θ)) > λ'`, given by an element `y₀ ≠ 0` with `v(θ - b) ≤ v(y₀) < v(θ' - P(θ))` for each `b ∈ B`;
* `β_1(P) = v(P^{[1]}(θ)) = 0`;
* `β_i(P) + (i - 1) v(θ - b) > 0` for each `i ≥ 2`, for one `b ∈ B`. This is `β_i(P) + i λ' > λ'`.

The equality of the distances is the equality of the sets of the bounds `c` with `v(θ - b) ≤ v(c)` for each `b ∈ B`.

The proof in the handbook. Lemma 4.5.11 for the pair `(θ, θ')` gives `ε ≥ λ'`, and Lemma 4.5.8 gives `P ∈ B[X]` with `v(θ' - P(θ)) > ε`. Lemma 4.5.11 says that `M_θ(P) = {1}` and `β_1(P) + λ' = λ'`. So `β_1(P) = 0` and `β_i(P) + i λ' > λ'` for `i ≥ 2`. Only finitely many `β_i(P)` are finite, and `v(θ - B)` has the supremum `λ'`, so one `b` serves for all `i`. -/
def ConjugateApproximation (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ θ' : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ → IsCoordinate k W z L θ' →
      (∀ c : Ω, (∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
          W.valuation c ≤ W.valuation (θ - b)) ↔
        ∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
          W.valuation c ≤ W.valuation (θ' - b)) →
        ∃ (P : Polynomial Ω) (y₀ b : Ω),
          (∀ n, P.coeff n ∈ henselization W.valuation (adjoin k (Set.range z))) ∧ y₀ ≠ 0 ∧
          (∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
            W.valuation y₀ ≤ W.valuation (θ - b)) ∧
          W.valuation (θ' - P.eval θ) < W.valuation y₀ ∧
          W.valuation ((hasseDeriv 1 P).eval θ) = 1 ∧
          b ∈ henselization W.valuation (adjoin k (Set.range z)) ∧
          ∀ i, 2 ≤ i → W.valuation ((hasseDeriv i P).eval θ) * W.valuation (θ - b) ^ (i - 1) < 1

/-- **The swap** (Volume 9, Lemma 4.5.10 of the handbook, for `β_1 = 0`). In the setting of Target T1, let `B = k(z)^h` be a henselian monomial base, let `θ` be a coordinate of `L` over `B` with the distance `λ'`, and let `P ∈ B[X]` with `β_1(P) = 0` and `β_i(P) + (i - 1) v(θ - b) > 0` for each `i ≥ 2` and one `b ∈ B`, in additive notation. Then `P(θ)` is a coordinate of `L` over `B`, and each bound of the distance of `θ` is a bound of the distance of `P(θ)`.

The hypothesis on `b` gives `β_1(P) + λ' < β_i(P) + i λ'` for each `i ≥ 2`, which is the hypothesis of Lemma 4.5.10. The lemma gives the distance `β_1(P) + λ' = λ'` of `P(θ)`. Its proof uses Krasner's lemma for the henselian field `B(P(θ))^h`. -/
def SwapCoordinate (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ : Ω) (P : Polynomial Ω)
      (b : Ω), HasFreeValues W z → IsCoordinate k W z L θ →
      (∀ n, P.coeff n ∈ henselization W.valuation (adjoin k (Set.range z))) →
      W.valuation ((hasseDeriv 1 P).eval θ) = 1 →
      b ∈ henselization W.valuation (adjoin k (Set.range z)) →
      (∀ i, 2 ≤ i → W.valuation ((hasseDeriv i P).eval θ) * W.valuation (θ - b) ^ (i - 1) < 1) →
        IsCoordinate k W z L (P.eval θ) ∧
          ∀ c : Ω, (∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
            W.valuation c ≤ W.valuation (θ - b)) →
          ∀ b ∈ henselization W.valuation (adjoin k (Set.range z)),
            W.valuation c ≤ W.valuation (P.eval θ - b)

end Hypotheses

/-! ### The graded component -/

section Component

variable {p r : ℕ}

/-- **The graded component** (Volume 9, Proposition 4.6.2 of the handbook, Steps 1 to 3, with Lemma 4.6.1). The hypotheses `ConjugateApproximation` (Lemmas 4.5.8 and 4.5.11), `SwapCoordinate` (Lemma 4.5.10) and `Perturbation` (Lemma 4.5.18) give `TameComponent`.

Proof. Let `M' = F^h(y)` as a field over `F^h` and `G = Gal(M' / F^h)`. The extension is finite, normal and separable, since the conjugates of `y_i` are `ζ y_i` with `ζ ∈ k` and `n₀ ≠ 0` in `k`. Lift each `σ ∈ G` to an automorphism `σ'` of `Ω` over `F^h`. Then `σ' θ` is a coordinate of `M` with the distance of `θ` (`isCoordinate_apply`), and `ConjugateApproximation` gives `P_σ`, `y₀(σ)` and `b(σ)`. Take the `b(σ)` nearest to `θ` and the largest `w(y₀(σ))`. For `a : Fin r → Fin n₀` put `ψ_a(σ) = y^a / σ'(y^a)`, `P_(a) = ∑_σ ψ_a(σ) P_σ` and `T_a = ∑_σ ψ_a(σ) σ' θ`. Each `ψ_a(σ)` is a root of unity in `k`, so it lies in `K'` and `w(ψ_a(σ)) = 1`. The sum of the `ψ_a(σ)` over `a` is `n₀ ^ r` for `σ = 1` and `0` otherwise (`sum_prod_pow_eq_ite`). So the sum of the `P_(a)^{[1]}(θ)` is `n₀ ^ r P_1^{[1]}(θ)`, of value `1`, and one `a` has `w(P_(a)^{[1]}(θ)) = 1`. The other conditions of `SwapCoordinate` hold for each term, so they hold for `P_(a)`. Then `P_(a)(θ)` is a coordinate, `w(T_a - P_(a)(θ)) < w(y₀)`, and `Perturbation` says that `T_a` is a coordinate. Last, `T_a = y^a s` with `s = ∑_σ σ(θ / y^a)`, the trace of `θ / y^a`, so `s ∈ F^h`. -/
theorem tameComponent_holds (hA : ConjugateApproximation.{u} p r)
    (hW : SwapCoordinate.{u} p r) (hP : Perturbation.{u} p r) : TameComponent.{u} p r := by
  classical
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS x n₀ y θ hx hn₀ hcop hy hθ
  set Fh := henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange with hFh
  set M := Fh ⊔ adjoin k (Set.range y) with hM
  set B := henselization W.valuation (adjoin k (Set.range y)) with hB
  have hy0 := ne_zero_of_pow_eq hx hn₀ hy
  have hfree := hasFreeValues_of_pow_eq hS.comap_eq hx hy
  have hyF : ∀ i, y i ^ n₀ ∈ Fh := fun i => by
    rw [hy i]
    exact (isHenselizationIn_henselization _ _).le (AlgHom.mem_fieldRange.2 ⟨x i, rfl⟩)
  have : Algebra.IsAlgebraic Fh Ω := isAlgebraic_henselization
  have hFhens : IsHenselianIn W.valuation Fh :=
    (isHenselizationIn_henselization _ _).isHenselianIn
  have : IsAlgClosure Fh Ω := ⟨inferInstance, inferInstance⟩
  -- The values of `n₀`.
  have hn0k : (n₀ : k) ≠ 0 := natCast_ne_zero_of_coprime hcop
  have hn0Ω : (n₀ : Ω) ≠ 0 := by
    rw [← map_natCast (algebraMap k Ω)]
    exact (_root_.map_ne_zero _).2 hn0k
  have hn0F : (n₀ : Fh) ≠ 0 := fun h =>
    hn0Ω (by rw [← map_natCast (algebraMap Fh Ω), h, map_zero])
  have hn0w : W.valuation (n₀ : Ω) = 1 := by
    rw [← map_natCast (algebraMap k Ω)]
    exact valuation_algebraMap_eq_one hS hn0k
  -- The Galois extension `M' = F^h(y)` of `F^h`.
  set M' := IntermediateField.adjoin Fh (Set.range y) with hM'
  have hθM' : θ ∈ M' := by
    have h := hθ.mem
    rw [hM, ← restrictScalars_adjoin_eq_sup] at h
    exact h
  have hyM' : ∀ i, y i ∈ M' := fun i => subset_adjoin Fh _ ⟨i, rfl⟩
  have : FiniteDimensional Fh M' :=
    finiteDimensional_adjoin fun u _ => (Algebra.IsAlgebraic.isAlgebraic u).isIntegral
  have : Normal Fh M' := by
    refine normal_iff_forall_map_le'.2 fun τ => ?_
    rw [adjoin_map]
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨ζ, hζ⟩ := exists_apply_eq_mul τ hn₀ (hy0 i) (hyF i)
    have h : τ (y i) ∈ M' := by
      rw [hζ, IsScalarTower.algebraMap_apply k Fh Ω]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (hyM' i)
    exact h
  have : Algebra.IsSeparable Fh M' := by
    refine (isSeparable_adjoin_iff_isSeparable Fh Ω).2 ?_
    rintro _ ⟨i, rfl⟩
    have hsep : (X ^ n₀ - C (⟨y i ^ n₀, hyF i⟩ : Fh)).Separable :=
      separable_X_pow_sub_C _ hn0F fun h => pow_ne_zero n₀ (hy0 i) (congrArg Subtype.val h)
    refine hsep.of_dvd (minpoly.dvd Fh (y i) ?_)
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have : IsGalois Fh M' := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  have hlift : ∀ (σ : M' ≃ₐ[Fh] M') (u : M'), σ.liftNormal Ω (u : Ω) = (σ u : Ω) :=
    fun σ u => σ.liftNormal_commutes Ω u
  -- Step 1: the conjugates and their approximations.
  have hconj := fun σ : M' ≃ₐ[Fh] M' =>
    isCoordinate_apply hFhens (σ.liftNormal Ω) hn₀ hy0 hyF hθ
  have hA' := fun σ : M' ≃ₐ[Fh] M' =>
    hA k K Ω V W hS y M θ (σ.liftNormal Ω θ) hfree hθ (hconj σ).1 (hconj σ).2
  choose P y₀ b hPc hy₀ hy₀d happ hD1 hb hDi using hA'
  obtain ⟨σb, -, hσb⟩ := Finset.exists_min_image Finset.univ
    (fun σ => W.valuation (θ - b σ)) Finset.univ_nonempty
  obtain ⟨σy, -, hσy⟩ := Finset.exists_max_image Finset.univ
    (fun σ => W.valuation (y₀ σ)) Finset.univ_nonempty
  -- The monomials and the roots of unity `ψ_a(σ)`.
  obtain ⟨m, hm⟩ : ∃ m : (Fin r → Fin n₀) → Ω, m = fun a => ∏ i, y i ^ (a i : ℕ) := ⟨_, rfl⟩
  have hm0 : ∀ a, m a ≠ 0 := fun a => by
    rw [hm]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hy0 i)
  have hmF : ∀ a, m a ^ n₀ ∈ Fh := fun a => by
    rw [hm, ← Finset.prod_pow]
    refine prod_mem fun i _ => ?_
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_mem (hyF i) _
  have hmM' : ∀ a, m a ∈ M' := fun a => by
    rw [hm]
    exact prod_mem fun i _ => pow_mem (hyM' i) _
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin r → Fin n₀) → (M' ≃ₐ[Fh] M') → Ω,
      ψ = fun a σ => m a / σ.liftNormal Ω (m a) := ⟨_, rfl⟩
  have hψk : ∀ a σ, ∃ ζ : k, algebraMap k Ω ζ = ψ a σ := fun a σ => by
    rw [hψ]
    exact exists_algebraMap_eq_of_pow_eq_one hn₀ (div_apply_pow_eq_one _ (hm0 a) (hmF a))
  have hψB : ∀ a σ, ψ a σ ∈ B := fun a σ => by
    obtain ⟨ζ, hζ⟩ := hψk a σ
    rw [← hζ]
    exact IntermediateField.algebraMap_mem _ ζ
  have hψM : ∀ a σ, ψ a σ ∈ M := fun a σ => by
    obtain ⟨ζ, hζ⟩ := hψk a σ
    rw [← hζ]
    exact IntermediateField.algebraMap_mem _ ζ
  have hψw : ∀ a σ, W.valuation (ψ a σ) = 1 := fun a σ => by
    rw [hψ]
    dsimp only
    rw [map_div₀, valuation_apply_eq hFhens, div_self ((Valuation.ne_zero_iff _).2 (hm0 a))]
  -- The orthogonality of the characters.
  have hfix : ∀ σ : M' ≃ₐ[Fh] M', (∀ i, y i / σ.liftNormal Ω (y i) = 1) ↔ σ = 1 := by
    intro σ
    constructor
    · intro h
      have hσy : ∀ i, σ ⟨y i, hyM' i⟩ = ⟨y i, hyM' i⟩ := fun i => by
        have h1 := h i
        rw [div_eq_one_iff_eq ((_root_.map_ne_zero _).2 (hy0 i))] at h1
        exact Subtype.ext ((hlift σ ⟨y i, hyM' i⟩).symm.trans h1.symm)
      have hext : (σ : M' →ₐ[Fh] M') = AlgHom.id Fh M' := by
        refine adjoin_algHom_ext Fh fun u hu => ?_
        obtain ⟨i, rfl⟩ := hu
        exact hσy i
      exact AlgEquiv.ext fun u => DFunLike.congr_fun hext u
    · rintro rfl i
      rw [hlift 1 ⟨y i, hyM' i⟩]
      exact div_self (hy0 i)
  have hsumψ : ∀ σ : M' ≃ₐ[Fh] M', ∑ a, ψ a σ = if σ = 1 then (n₀ : Ω) ^ r else 0 := by
    intro σ
    have hψprod : ∀ a, ψ a σ = ∏ i, (y i / σ.liftNormal Ω (y i)) ^ (a i : ℕ) := fun a => by
      rw [hψ, hm]
      dsimp only
      rw [map_prod]
      simp only [map_pow]
      rw [← Finset.prod_div_distrib]
      simp only [div_pow]
    simp only [hψprod]
    rw [sum_prod_pow_eq_ite fun i => div_apply_pow_eq_one _ (hy0 i) (hyF i), Fintype.card_fin]
    simp only [hfix σ]
  -- Step 2: the averaged polynomials.
  obtain ⟨Pa, hPa⟩ : ∃ Pa : (Fin r → Fin n₀) → Polynomial Ω, Pa = fun a => ∑ σ, ψ a σ • P σ :=
    ⟨_, rfl⟩
  have hDa : ∀ a i, (hasseDeriv i (Pa a)).eval θ =
      ∑ σ, ψ a σ * (hasseDeriv i (P σ)).eval θ := fun a i => by
    rw [hPa]
    simp only [map_sum, map_smul, eval_finsetSum, eval_smul, smul_eq_mul]
  have hPaeval : ∀ a, (Pa a).eval θ = ∑ σ, ψ a σ * (P σ).eval θ := fun a => by
    rw [hPa]
    simp only [eval_finsetSum, eval_smul, smul_eq_mul]
  have hPaB : ∀ a n, (Pa a).coeff n ∈ B := fun a n => by
    rw [hPa]
    simp only [finsetSum_coeff, coeff_smul, smul_eq_mul]
    exact sum_mem fun σ _ => mul_mem (hψB a σ) (hPc σ n)
  have hD1le : ∀ a, W.valuation ((hasseDeriv 1 (Pa a)).eval θ) ≤ 1 := fun a => by
    rw [hDa]
    exact W.valuation.map_sum_le fun σ _ => by rw [map_mul, hψw, hD1, one_mul]
  have hsumD : ∑ a, (hasseDeriv 1 (Pa a)).eval θ =
      (n₀ : Ω) ^ r * (hasseDeriv 1 (P 1)).eval θ := by
    simp only [hDa]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hsumψ]
    simp [ite_mul]
  obtain ⟨a, ha⟩ : ∃ a, W.valuation ((hasseDeriv 1 (Pa a)).eval θ) = 1 := by
    by_contra hne
    simp only [not_exists] at hne
    have hlt : W.valuation (∑ a, (hasseDeriv 1 (Pa a)).eval θ) < 1 :=
      W.valuation.map_sum_lt one_ne_zero fun a _ => lt_of_le_of_ne (hD1le a) (hne a)
    rw [hsumD, map_mul, map_pow, hn0w, one_pow, one_mul, hD1] at hlt
    exact lt_irrefl _ hlt
  have hDia : ∀ i, 2 ≤ i → W.valuation ((hasseDeriv i (Pa a)).eval θ) *
      W.valuation (θ - b σb) ^ (i - 1) < 1 := by
    intro i hi
    rw [hDa, ← map_pow, ← map_mul, Finset.sum_mul]
    refine W.valuation.map_sum_lt one_ne_zero fun σ _ => ?_
    rw [map_mul, map_mul, hψw, one_mul, map_pow]
    calc W.valuation ((hasseDeriv i (P σ)).eval θ) * W.valuation (θ - b σb) ^ (i - 1)
        ≤ W.valuation ((hasseDeriv i (P σ)).eval θ) * W.valuation (θ - b σ) ^ (i - 1) :=
          mul_le_mul_right (pow_le_pow_left' (hσb σ (Finset.mem_univ _)) _) _
      _ < 1 := hDi σ i hi
  -- The swap: `P_(a)(θ)` is a coordinate.
  obtain ⟨hcoordP, hdistP⟩ := hW k K Ω V W hS y M θ (Pa a) (b σb) hfree hθ (hPaB a) ha
    (hb σb) hDia
  -- Step 3: the component `T_a` and the perturbation.
  obtain ⟨T, hT⟩ : ∃ T : Ω, T = ∑ σ, ψ a σ * σ.liftNormal Ω θ := ⟨_, rfl⟩
  have hTM : T ∈ M := by
    rw [hT]
    exact sum_mem fun σ _ => mul_mem (hψM a σ) (apply_mem_sup _ hn₀ hy0 hyF hθ.mem)
  have hTlt : W.valuation (T - (Pa a).eval θ) < W.valuation (y₀ σy) := by
    rw [hT, hPaeval, ← Finset.sum_sub_distrib]
    refine W.valuation.map_sum_lt ((Valuation.ne_zero_iff _).2 (hy₀ σy)) fun σ _ => ?_
    rw [← mul_sub, map_mul, hψw, one_mul]
    exact (happ σ).trans_le (hσy σ (Finset.mem_univ _))
  have hTc := hP k K Ω V W hS y M ((Pa a).eval θ) T (y₀ σy) hfree hcoordP hTM (hy₀ σy)
    (hdistP _ (hy₀d σy)) hTlt
  -- The element `s = y^{-a} T_a` is the trace of `θ / y^a`, so it lies in `F^h`.
  set s : Ω := ∑ σ : M' ≃ₐ[Fh] M', σ.liftNormal Ω (θ * (m a)⁻¹) with hs
  have hsF : s ∈ Fh := by
    set u : M' := ⟨θ * (m a)⁻¹, mul_mem hθM' (inv_mem (hmM' a))⟩
    have h1 : s = ((∑ σ : M' ≃ₐ[Fh] M', σ u : M') : Ω) := by
      rw [coe_sum]
      exact Finset.sum_congr rfl fun σ _ => hlift σ u
    rw [h1, ← trace_eq_sum_automorphisms]
    exact (Algebra.trace Fh M' u).2
  have hma : ∏ i, y i ^ (a i : ℕ) = m a := by rw [hm]
  have hTs : m a * s = T := by
    rw [hT, hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [hψ]
    rw [map_mul, map_inv₀]
    ring
  refine ⟨fun i => (a i : ℕ), s, hsF, ?_⟩
  show IsCoordinate k W y M ((∏ i, y i ^ (a i : ℕ)) * s)
  rw [hma, hTs]
  exact hTc

/-- **The tame descent** (Volume 9, Proposition 4.6.2, with Proposition 4.6.4, parts 1 and 2 of the handbook). `HenselizationDense`, `ConjugateApproximation`, `SwapCoordinate` and `Perturbation` give `TameDescent`. -/
theorem tameDescent_holds (hD : HenselizationDense.{u} p r)
    (hA : ConjugateApproximation.{u} p r) (hW : SwapCoordinate.{u} p r)
    (hP : Perturbation.{u} p r) : TameDescent.{u} p r :=
  tameDescent_of_tameComponent hD (tameComponent_holds hA hW hP)

end Component

end T1TameComponent

end Singularity
