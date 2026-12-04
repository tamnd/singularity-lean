/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3PowerSeriesLine

/-!
# The module `J` of a line and the reduction to polynomial lines

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D9 of the plan for (UP_m) when the value group is not finitely generated (box C9 of the blueprint L2). It defines the module `J_A(D)` of the research note A1 and proves the equivalence (i) ⇔ (ii) of Corollary A7.7 of the research note A7.

## The setting

The field `K` is a complete valued field of rank one over a field `k`, with `v (c) ≤ 1` for `c ∈ k`. A positive system is a rational coordinate system `ω = (T, X_1, ..., X_m)` of `K` with `v (ω_i) < 1` for each `i`. The ring `A = k[[ω]]` is the ring of Lemma 6.12.3 of the handbook (`Singularity.T3PowerSeriesEmbedding.powerSeriesRing`).

## Main definitions

* `lineGen ω D`: the family `D(T), D(X_1)/X_1, ..., D(X_m)/X_m`.
* `lineIdeal hk ω hω D`: the module `J_A(D)` of A1, the `A`-submodule of `K` that `lineGen ω D` generates.
* `IsPrincipalFor hk E ω`: `ω` is a positive system, and `J_A(D)` is principal for a derivation `D ≠ 0` that kills `E`. For `[K : E] = p` the derivations that kill `E` form the line `ℓ = Der_E(K)`, and this is "`J` is principal for `(ℓ, ω)`".

## Main results

* `isPrincipal_lineIdeal_smul_iff`: Lemma A1.1, part 3. For `f ≠ 0`, `J_A(f D)` is principal if and only if `J_A(D)` is principal.
* `isPrincipal_lineIdeal_conj_iff`: Lemma A1.3, part 3. For an automorphism `φ` of `K` over `k` that keeps the values, put `ψ = φ⁻¹`. Then `J_{k[[ψ ∘ ω]]}(ψ D' φ) = ψ(J_{k[[ω]]}(D'))`, so one is principal if and only if the other is.
* `forall_isPrincipalFor_iff`: Corollary A7.7, the equivalence (i) ⇔ (ii). Fix a rational coordinate system `ζ` of `K`. Then each line `Der_E(K)` with `K^p ⊆ E` and `[K : E] = p` has a positive system in which `J` is principal if and only if this is true for the lines `Der_{E'}(K)` with `E' = K^p(c'_1, ..., c'_m)` and `c'_i ∈ k[ζ]`.

## The proof

For A1.1 and A1.3, the module `J` changes by an `A`-linear map or by a ring isomorphism that maps the generators to the generators. For A1.3 the ring `k[[ψ ∘ ω]]` is `ψ(k[[ω]])` (`T3PowerSeriesEmbedding.map_powerSeriesRing`).

For (ii) ⇒ (i), let `E` be given. By Corollary A7.6, part 1, `E = K^p(ξ'_i : i ≠ j)` for a `p`-basis `ξ'`. By Corollary A7.6, part 2 (`T3PolynomialLine.exists_polynomial_algEquiv`), an automorphism `φ` of `K` over `k` that keeps the values maps `E` onto `E' = K^p(c'_i : i ≠ j)` with `c'_i ∈ k[ζ]`. Then `[K : E'] = p`. By (ii), some positive system `ω` and some `D' ≠ 0` that kills `E'` give a principal `J_{k[[ω]]}(D')`. Then `ψ ∘ ω` is a positive system, `D = ψ D' φ ≠ 0` kills `E`, and `J_{k[[ψ ∘ ω]]}(D)` is principal by A1.3. The step (i) ⇒ (ii) is trivial.

## The scope of the result

* The statement (i) is the conjecture (J_m) of the research note R4 for `K`. This file proves only the reduction of A7.7. It does not prove (J_m).
* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Lemma 6.12.3.
* The research notes on Target T3: A1 (the module `J_A(D)`, Lemma A1.1, part 3, and Lemma A1.3), A7 (Corollary A7.6, parts 1 and 2, and Corollary A7.7), R4 (Conjecture R4.17), and the blueprint L2, box C9.
-/

open scoped NNReal

open Module

namespace Singularity

namespace T3LineIdeal

open T3PowerSeriesEmbedding T3PowerSeriesLine T3RationalComplete T3PolynomialLine

/-! ### The transport of a span -/

section Span

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The span moves with an automorphism.** Let `ψ` be an automorphism of `K` over `k` with `ψ(A) = B`. Then `x` is in the `B`-span of `ψ ∘ g` if and only if `ψ⁻¹ x` is in the `A`-span of `g`. -/
theorem mem_span_map_iff (ψ : K ≃ₐ[k] K) {A B : Subalgebra k K}
    (hAB : A.map (ψ : K →ₐ[k] K) = B) {ι : Type*} [Fintype ι] (g : ι → K) (x : K) :
    x ∈ Submodule.span B (Set.range fun i => ψ (g i)) ↔
      ψ.symm x ∈ Submodule.span A (Set.range g) := by
  subst hAB
  rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨b, hb⟩
    have hmem : ∀ i, ∃ a ∈ A, ψ a = b i := fun i => by
      obtain ⟨a, ha, h'⟩ := Subalgebra.mem_map.mp (b i).2
      exact ⟨a, ha, h'⟩
    choose a ha hab using hmem
    refine ⟨fun i => ⟨a i, ha i⟩, ?_⟩
    rw [← hb, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change a i * g i = ψ.symm ((b i : K) * ψ (g i))
    rw [map_mul, ← hab i, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  · rintro ⟨a, ha⟩
    have hmem : ∀ i, ψ (a i) ∈ A.map (ψ : K →ₐ[k] K) := fun i => by
      exact Subalgebra.mem_map.mpr ⟨a i, (a i).2, rfl⟩
    refine ⟨fun i => ⟨ψ (a i), hmem i⟩, ?_⟩
    apply ψ.symm.injective
    rw [← ha, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ψ.symm (ψ (a i) * ψ (g i)) = (a i : K) * g i
    rw [← map_mul, AlgEquiv.symm_apply_apply]

theorem isPrincipal_span_map_of (ψ : K ≃ₐ[k] K) {A B : Subalgebra k K}
    (hAB : A.map (ψ : K →ₐ[k] K) = B) {ι : Type*} [Fintype ι] (g : ι → K)
    (h : (Submodule.span A (Set.range g)).IsPrincipal) :
    (Submodule.span B (Set.range fun i => ψ (g i))).IsPrincipal := by
  obtain ⟨⟨y, hy⟩⟩ := h
  refine ⟨⟨ψ y, ?_⟩⟩
  ext x
  have h1 := mem_span_map_iff ψ hAB (fun _ : Unit => y) x
  simp only [Set.range_const] at h1
  rw [mem_span_map_iff ψ hAB g x, hy, ← h1]

/-- **A principal span moves with an automorphism.** Let `ψ` be an automorphism of `K` over `k` with `ψ(A) = B`. Then the `B`-span of `ψ ∘ g` is principal if and only if the `A`-span of `g` is principal. -/
theorem isPrincipal_span_map_iff (ψ : K ≃ₐ[k] K) {A B : Subalgebra k K}
    (hAB : A.map (ψ : K →ₐ[k] K) = B) {ι : Type*} [Fintype ι] (g : ι → K) :
    (Submodule.span B (Set.range fun i => ψ (g i))).IsPrincipal ↔
      (Submodule.span A (Set.range g)).IsPrincipal := by
  refine ⟨fun h => ?_, isPrincipal_span_map_of ψ hAB g⟩
  have hBA : B.map (ψ.symm : K →ₐ[k] K) = A := by
    rw [← hAB]
    ext x
    simp only [Subalgebra.mem_map]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨ψ x, ⟨x, hx, rfl⟩, by simp⟩
  have h2 := isPrincipal_span_map_of ψ.symm hBA (fun i => ψ (g i)) h
  simpa only [AlgEquiv.symm_apply_apply] using h2

/-- **A principal span and a factor.** For `f ≠ 0`, the `A`-span of `f g` is principal if and only if the `A`-span of `g` is principal. -/
theorem isPrincipal_span_mul_iff (A : Subalgebra k K) {f : K} (hf : f ≠ 0) {ι : Type*}
    (g : ι → K) :
    (Submodule.span A (Set.range fun i => f * g i)).IsPrincipal ↔
      (Submodule.span A (Set.range g)).IsPrincipal := by
  have hmap : ∀ (c : K) (h : ι → K), Submodule.span A (Set.range fun i => c * h i) =
      (Submodule.span A (Set.range h)).map (LinearMap.mulLeft A c) := by
    intro c h
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := h.map (LinearMap.mulLeft A f⁻¹)
    rw [← hmap] at h2
    simpa only [← mul_assoc, inv_mul_cancel₀ hf, one_mul] using h2
  · rw [hmap]
    exact h.map _

end Span

/-! ### The module `J_A(D)` -/

section LineIdeal

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Valued K ℝ≥0]
  [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K]
  (hk : ∀ c : k, Valued.v (algebraMap k K c) ≤ 1) {m : ℕ}

/-- **The generators of `J`.** For `ω = (T, X_1, ..., X_m)`, the family `D(T), D(X_1)/X_1, ..., D(X_m)/X_m`. -/
noncomputable def lineGen (ω : Fin (m + 1) → K) (D : Derivation k K K) : Fin (m + 1) → K :=
  Fin.cases (D (ω 0)) fun i => D (ω i.succ) / ω i.succ

/-- **The module `J_A(D)`.** Research note A1, the conventions. The `A`-submodule of `K` that `D(T), D(X_1)/X_1, ..., D(X_m)/X_m` generate, with `A = k[[ω]]`. -/
noncomputable def lineIdeal (ω : Fin (m + 1) → K) (hω : ∀ i, Valued.v (ω i) < 1)
    (D : Derivation k K K) : Submodule (powerSeriesRing hk ω hω) K :=
  Submodule.span (powerSeriesRing hk ω hω) (Set.range (lineGen ω D))

omit [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K] in
theorem lineGen_smul (f : K) (ω : Fin (m + 1) → K) (D : Derivation k K K) :
    lineGen ω (f • D) = fun i => f * lineGen ω D i := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [lineGen]
  · simp [lineGen, mul_div_assoc]

/-- **Lemma A1.1, part 3.** For `f ≠ 0`, `J_A(f D) = f J_A(D)` is principal if and only if `J_A(D)` is principal. So the condition depends only on the line `ℓ = K D` and on `ω`. -/
theorem isPrincipal_lineIdeal_smul_iff {f : K} (hf : f ≠ 0) (ω : Fin (m + 1) → K)
    (hω : ∀ i, Valued.v (ω i) < 1) (D : Derivation k K K) :
    (lineIdeal hk ω hω (f • D)).IsPrincipal ↔ (lineIdeal hk ω hω D).IsPrincipal := by
  rw [lineIdeal, lineIdeal, lineGen_smul]
  exact isPrincipal_span_mul_iff _ hf _

omit [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K] in
theorem lineGen_conj (φ : K ≃ₐ[k] K) (ω : Fin (m + 1) → K) (D' : Derivation k K K) :
    lineGen (fun i => φ.symm (ω i)) (conjDerivation φ D') = fun i => φ.symm (lineGen ω D' i) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [lineGen, conjDerivation_apply]
  · simp [lineGen, conjDerivation_apply, map_div₀]

/-- **Lemma A1.3, part 3.** Research note A1, Lemma A1.3. Let `φ` be an automorphism of `K` over `k` that keeps the values, let `ω` be a positive family, and put `ψ = φ⁻¹` and `D = ψ D' φ`. Then `J_{k[[ψ ∘ ω]]}(D) = ψ(J_{k[[ω]]}(D'))`, so `J_{k[[ψ ∘ ω]]}(D)` is principal if and only if `J_{k[[ω]]}(D')` is principal. -/
theorem isPrincipal_lineIdeal_conj_iff (φ : K ≃ₐ[k] K) (hv : ∀ x, Valued.v (φ x) = Valued.v x)
    (ω : Fin (m + 1) → K) (hω : ∀ i, Valued.v (ω i) < 1) (D' : Derivation k K K) :
    (lineIdeal hk (fun i => φ.symm (ω i)) (valuation_symm_lt_one φ hv hω)
        (conjDerivation φ D')).IsPrincipal ↔ (lineIdeal hk ω hω D').IsPrincipal := by
  have hvs : ∀ x, Valued.v (φ.symm x) = Valued.v x := fun x => by
    rw [← hv (φ.symm x), AlgEquiv.apply_symm_apply]
  have hmap := map_powerSeriesRing hk ω hω φ.symm hvs hk (valuation_symm_lt_one φ hv hω)
  rw [lineIdeal, lineIdeal, lineGen_conj]
  exact isPrincipal_span_map_iff φ.symm hmap (lineGen ω D')

/-- **`J` is principal for `(ℓ, ω)`.** The family `ω` is a positive rational coordinate system of `K`, and `J_{k[[ω]]}(D)` is principal for some derivation `D ≠ 0` of `K` over `k` that kills `E`. -/
def IsPrincipalFor (E : IntermediateField k K) (ω : Fin (m + 1) → K) : Prop :=
  ∃ hω : ∀ i, Valued.v (ω i) < 1,
    IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ω ∧
      ∃ D : Derivation k K K, D ≠ 0 ∧ (∀ e ∈ E, D e = 0) ∧ (lineIdeal hk ω hω D).IsPrincipal

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **Corollary A7.7, (i) ⇔ (ii).** Research note A7, Corollary A7.7. Let `K` be a complete valued field of rank one and characteristic `p` in the analytic regime with `[K : K^p] = p ^ (m + 1)`, let `k` be a perfect field with `v (c) ≤ 1` for `c ∈ k`, and let `ζ` be a rational coordinate system of `K` over `k`. The following are equivalent:
* (i) for each intermediate field `E` with `K^p ⊆ E` and `[K : E] = p`, some positive system `ω` makes `J` principal for `(Der_E(K), ω)`;
* (ii) the same holds for the fields `E' = K^p(c'_1, ..., c'_m)` with `c'_i ∈ k[ζ]` and `[K : E'] = p`. -/
theorem forall_isPrincipalFor_iff [CharP k p] [PerfectRing k p] {ζ : Fin (m + 1) → K}
    (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    (hdeg : IsAnalyticRegime K p m) :
    (∀ E : IntermediateField k K, (∀ x : K, x ^ p ∈ E) → finrank E K = p →
        ∃ ω : Fin (m + 1) → K, IsPrincipalFor hk E ω) ↔
      ∀ c : Fin m → K, (∀ i, c i ∈ Algebra.adjoin k (Set.range ζ)) →
        ∀ E' : IntermediateField k K,
          (∀ x, x ∈ E' ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (Set.range c)) →
          finrank E' K = p → ∃ ω : Fin (m + 1) → K, IsPrincipalFor hk E' ω := by
  classical
  have hpow : ∀ (S : Set K) (x : K), x ^ p ∈ IntermediateField.adjoin (pthPowers K p) S :=
    fun S x => IntermediateField.algebraMap_mem _ (⟨x ^ p, pow_mem_pthPowers p x⟩ : pthPowers K p)
  refine ⟨fun h1 c _ E' hE' hfin' => h1 E' (fun x => (hE' _).mpr (hpow _ x)) hfin', ?_⟩
  intro h2 E hE hfin
  have : ExpChar k p := ExpChar.prime hp.out
  have hd : DenseSubfield (Valued.v : Valuation K ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield := fun z y hy => by
    obtain ⟨c, hc, h⟩ := hζ.2.2.2.2 ⟨z, trivial⟩ ⟨y, trivial⟩
      (fun h => hy (congrArg Subtype.val h))
    exact ⟨c.1, hc, h⟩
  have hξ := hζ.isPBasisFamily k hdeg
  obtain ⟨ξ', hξ', j, hj⟩ := exists_adjoin_compl_eq_of_finrank_eq hξ hE hfin
  obtain ⟨c', hc', φ, -, hv, hmem, hb⟩ := exists_polynomial_algEquiv k hξ' ({j}ᶜ : Set _) hd
  set c : Fin m → K := fun i => c' (j.succAbove i) with hc
  have hrange : Set.range c = c' '' {j}ᶜ := by
    rw [hc, show (fun i => c' (j.succAbove i)) = c' ∘ j.succAbove from rfl, Set.range_comp,
      Fin.range_succAbove]
  have hcA : ∀ i, c i ∈ Algebra.adjoin k (Set.range ζ) := fun i =>
    hc' _ (Fin.succAbove_ne j i)
  set E' := E.map (φ : K →ₐ[k] K) with hE'def
  have hE' : ∀ x, x ∈ E' ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (Set.range c) := by
    intro x
    rw [hrange, hE'def, IntermediateField.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hmem y).mp ((hj y).mp hy)
    · intro hx
      refine ⟨φ.symm x, (hj _).mpr ((hmem _).mpr ?_), φ.apply_symm_apply x⟩
      rwa [AlgEquiv.apply_symm_apply]
  have hpow' : ∀ x : K, x ^ p ∈ E' := fun x => (hE' _).mpr (hpow _ x)
  have hfin' : finrank E' K = p := by
    have hw : Set.range c = ({j}ᶜ : Set (Fin (m + 1))).piecewise c' ξ' '' {j}ᶜ := by
      rw [hrange]
      exact (Set.image_congr fun i hi => Set.piecewise_eq_of_mem ({j}ᶜ : Set (Fin (m + 1))) c' ξ' hi).symm
    have h2 : toPth E' hpow' = IntermediateField.adjoin (pthPowers K p)
        (({j}ᶜ : Set (Fin (m + 1))).piecewise c' ξ' '' {j}ᶜ) := by
      ext x
      rw [mem_toPth, hE', hw]
    rw [← finrank_toPth E' hpow', h2]
    exact hb.finrank_adjoin_compl j
  obtain ⟨ω, hω, hωr, D', hD'0, hD'E, hJ⟩ := h2 c hcA E' hE' hfin'
  have hvs : ∀ x, Valued.v (φ.symm x) = Valued.v x := fun x => by
    rw [← hv (φ.symm x), AlgEquiv.apply_symm_apply]
  exact ⟨fun i => φ.symm (ω i), valuation_symm_lt_one φ hv hω, hωr.map_algEquiv φ.symm hvs,
    conjDerivation φ D', (conjDerivation_ne_zero_iff φ D').mpr hD'0,
    (conjDerivation_apply_eq_zero_iff φ D' E).mpr hD'E,
    (isPrincipal_lineIdeal_conj_iff hk φ hv ω hω D').mpr hJ⟩

end LineIdeal

end T3LineIdeal

end Singularity
