/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Abhyankar.ResidueField
import Mathlib.FieldTheory.TranscendentalSeparable

/-!
# The subfield of an Abhyankar valuation with a basis of values and a separating basis of residues

Let `V` be an Abhyankar valuation of a function field `K/k`. Let `r` be the rational rank of its value group `Γ`, and let `t` be the transcendence degree of its residue field `Kv` over `k`. The proof of the theorem of Knaf-Kuhlmann (Volume 5, Theorem 2.2.1 of the handbook) starts with the choice of a subfield `K₀ = k(x_1, ..., x_r, y_1, ..., y_t)` of `K`. The handbook asks for two properties of this choice:

1. The values `v(x_1), ..., v(x_r)` are a basis of `Γ`. Then the value group of the restriction `v₀` of `V` to `K₀` is all of `Γ`, so the ramification index of `K/K₀` is `e = 1`.
2. The residues `ȳ_1, ..., ȳ_t` are a separating transcendence basis of `Kv/k`. Then `Kv` is separable over `k(ȳ)`, and `k(ȳ)` contains the residues of all elements of `K₀ ∩ V`.

The file `Singularity/Valuation/AbhyankarSubfield.lean` makes the choice with values that are only linearly independent over `ℤ` (`Singularity.IsAbhyankarValuation.exists_isMonomialValuation_comap`). This file makes the choice of the handbook. The proof is short:

1. The group `Γ` has a basis `b_1, ..., b_r` over `ℤ` (Volume 3, Corollary 2.2.4, `Singularity.IsAbhyankarValuation.exists_basis_valueGroup`). Choose `x_i` with value `b_i`. For each nonzero `z ∈ K`, write `v(z) = ∑ a_i b_i` in the basis. Then `v(z) = v(x^a)` for the Laurent monomial `x^a`, and `x^a ∈ K₀`.
2. The hypothesis of Theorem 2.2.1 is that `Kv/k` is separable in the sense of a separating transcendence basis (`Algebra.IsSeparablyGenerated`, the hypothesis of `Singularity.localUniformization_abhyankar`). A separating transcendence basis has `t` elements. Lift its elements to `y_1, ..., y_t ∈ V`.

The other properties of `K₀` (algebraic independence, `[K : K₀]` finite, `v₀` trivial on `k(y)` and monomial over `k(y)`) come from the file `Singularity/Valuation/AbhyankarSubfield.lean` for each such `x` and `y`.

## Main results

* `Singularity.exists_valuation_eq_laurentMonomial_of_basis`: if the values of the `x_i` are a basis of `Γ`, then each value is the value of a Laurent monomial `x^a`.
* `Singularity.IsAbhyankarValuation.exists_laurentMonomial_basis`: there are `x_1, ..., x_r ∈ K` whose values are a basis of `Γ`.
* `Singularity.IsAbhyankarValuation.exists_basis_isMonomialValuation_comap`: for `y_1, ..., y_t ∈ V` with algebraically independent residues, there are `x_1, ..., x_r` such that `K₀ = k(x, y)` has all the properties of the choice, and each value of `K` is the value of an element of `K₀`.
* `Singularity.IsAbhyankarValuation.exists_isMonomialValuation_comap_basis`: the choice with a basis of values.
* `Singularity.IsAbhyankarValuation.exists_isSeparable_residue`: if `Kv/k` is separably generated, there are `y_1, ..., y_t ∈ V` whose residues are a separating transcendence basis of `Kv/k`.
* `Singularity.IsAbhyankarValuation.exists_isMonomialValuation_comap_of_isSeparablyGenerated`: the full choice of the subfield in the proof of Volume 5, Theorem 2.2.1.

## What is not proved

The file does not prove `Singularity.localUniformization_abhyankar`. It does not state the separability of `Kv` over the residue field of `v₀` as an algebra over that residue field. It states the separability over `k(ȳ)` and the fact that the residues of `K₀ ∩ V` lie in `k(ȳ)`. The file `Singularity/Valuation/Abhyankar/ResidueSeparable.lean` deduces the separability over the residue field of `v₀`. The rest of the proof of Theorem 2.2.1 needs that the defect of `K/K₀` is 1 and that `v` is the only extension of `v₀` to `K`, or the henselization in place of the second fact. The defect is 1 by the generalized stability theorem of Kuhlmann (Volume 5, Theorem 2.2.2). The henselization and this theorem are not in the library.

## References

* [KK05] H. Knaf, F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic.
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem.
-/

open IsLocalRing TensorProduct

namespace Singularity

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### A basis of values -/

section Basis

variable {ι : Type*} [Fintype ι]

/-- **Each value is the value of a Laurent monomial.** Let `b_1, ..., b_r` be a basis over `ℤ` of the value group `Γ` of `V`, and let `x_1, ..., x_r ∈ K` have the values `v(x_i) = b_i`. Then each nonzero `z ∈ K` has the value of a Laurent monomial `x^a`, with `a` the coordinates of `v(z)` in the basis. -/
theorem exists_valuation_eq_laurentMonomial_of_basis (V : ValuationSubring K)
    (b : Module.Basis ι ℤ (Additive V.ValueGroupˣ)) {x : ι → K}
    (hxb : ∀ i, V.valuation (x i) = ((Additive.toMul (b i) : V.ValueGroupˣ) : V.ValueGroup))
    {z : K} (hz : z ≠ 0) :
    ∃ a : ι → ℤ, V.valuation z = V.valuation (laurentMonomial x a) := by
  have hlm : ∀ a : ι → ℤ, V.valuation (laurentMonomial x a) =
      ((Additive.toMul (∑ i, a i • b i) : V.ValueGroupˣ) : V.ValueGroup) := by
    intro a
    rw [toMul_sum, Units.coe_prod, laurentMonomial, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [toMul_zsmul, Units.val_zpow_eq_zpow_val, map_zpow₀, hxb i]
  refine ⟨b.repr (Additive.ofMul
    (Units.mk0 (V.valuation z) (valuation_ne_zero_of_ne_zero V hz))), ?_⟩
  rw [hlm, b.sum_repr, toMul_ofMul, Units.val_mk0]

end Basis

/-! ### The choice of the subfield -/

section Abhyankar

variable {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]

/-- **Elements whose values are a basis** (Volume 3, Corollary 2.2.4 of the handbook, as it is used in the proof of Volume 5, Theorem 2.2.1). Let `V` be an Abhyankar valuation of the function field `K/k`, and let `r` be the rational rank of its value group `Γ`. Then there are nonzero `x_1, ..., x_r ∈ K` whose values are a basis of `Γ` over `ℤ`. That is, the values are linearly independent over `ℤ`, and each value of `K` is the value of a Laurent monomial `x^a`. -/
theorem IsAbhyankarValuation.exists_laurentMonomial_basis (hK : IsFunctionField k K)
    (hV : IsAbhyankarValuation k V) {r : ℕ}
    (hr : Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) = r) :
    ∃ x : Fin r → K, (∀ i, x i ≠ 0) ∧
      (∀ a : Fin r → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0) ∧
      ∀ z : K, z ≠ 0 →
        ∃ a : Fin r → ℤ, V.valuation z = V.valuation (laurentMonomial x a) := by
  obtain ⟨b⟩ := hV.exists_basis_valueGroup hK hr
  have hx : ∀ i, ∃ z : K,
      V.valuation z = ((Additive.toMul (b i) : V.ValueGroupˣ) : V.ValueGroup) :=
    fun i => V.valuation_surjective _
  choose x hx using hx
  have hx0 : ∀ i, x i ≠ 0 := fun i h => by
    have := hx i
    rw [h, map_zero] at this
    exact (Additive.toMul (b i)).ne_zero this.symm
  refine ⟨x, hx0, (linearIndependent_valuation_iff V hx0).mp ?_, fun z hz =>
    exists_valuation_eq_laurentMonomial_of_basis V b hx hz⟩
  convert b.linearIndependent using 1
  funext i
  apply Additive.toMul.injective
  ext
  simp [hx i]

/-- **The monomial subfield with a basis of values, for given `y`** (the choice of the subfield in the proof of Volume 5, Theorem 2.2.1 of the handbook). Let `V` be an Abhyankar valuation of the function field `K/k`, with value group `Γ` of rational rank `r` and residue field of transcendence degree `t` over `k`. Let `y_1, ..., y_t ∈ V` have residues that are algebraically independent over `k`. Then there are `x_1, ..., x_r ∈ K` with the following properties, for `K₀ = k(x, y)`.

1. The `x_i` are not zero, and their values are linearly independent over `ℤ`.
2. Each nonzero `z ∈ K` has the value of an element of `K₀`. So the value group of the restriction `v₀` of `V` to `K₀` is `Γ`, and the ramification index of `K/K₀` is `e = 1`.
3. The elements `x_1, ..., x_r, y_1, ..., y_t` are algebraically independent over `k`.
4. The field `K` is a finite extension of `K₀`.
5. The restriction `v₀` is trivial on `k(y)`.
6. The restriction `v₀` is the monomial valuation of `K₀ = k(y)(x_1, ..., x_r)` over `k(y)` with the weights `v(x_i)`. -/
theorem IsAbhyankarValuation.exists_basis_isMonomialValuation_comap (hK : IsFunctionField k K)
    (hV : IsAbhyankarValuation k V) {r t : ℕ}
    (hr : Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) = r)
    (ht : Algebra.trdeg k (ResidueField V) = t) {y : Fin t → V}
    (hy : AlgebraicIndependent k fun j => residue V (y j)) :
    ∃ x : Fin r → K, (∀ i, x i ≠ 0) ∧
      (∀ a : Fin r → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0) ∧
      (∀ z : K, z ≠ 0 →
        ∃ c : IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K))),
          V.valuation (algebraMap
            (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K c) =
            V.valuation z) ∧
      AlgebraicIndependent k (Sum.elim x fun j => (y j : K)) ∧
      FiniteDimensional
        (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K ∧
      (∀ c ∈ IntermediateField.adjoin k
          (Set.range fun j => adjoinRangeElem k (Sum.elim x fun j => (y j : K)) (.inr j)),
        c ∈ V.comap (algebraMap
          (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K)) ∧
      IsMonomialValuation
        (IntermediateField.adjoin k
          (Set.range fun j => adjoinRangeElem k (Sum.elim x fun j => (y j : K)) (.inr j)))
        (V.comap (algebraMap
          (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K))
        (fun i => adjoinRangeElem k (Sum.elim x fun j => (y j : K)) (.inl i)) := by
  obtain ⟨x, hx0, hx, hxz⟩ := hV.exists_laurentMonomial_basis hK hr
  refine ⟨x, hx0, hx, fun z hz => ?_, algebraicIndependent_sumElim_of_laurentMonomial hx0 hx hy,
    finiteDimensional_adjoin_sumElim_of_isAbhyankarValuation hK hV hx0 hx hy
      (by rw [hr, Fintype.card_fin]) (by rw [ht, Fintype.card_fin]),
    mem_comap_adjoin_sumElim_of_residue hy, isMonomialValuation_comap_adjoin_sumElim hx0 hx⟩
  obtain ⟨a, ha⟩ := hxz z hz
  refine ⟨laurentMonomial
    (fun i => adjoinRangeElem k (Sum.elim x fun j => (y j : K)) (.inl i)) a, ?_⟩
  have hmK : algebraMap
      (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K
      (laurentMonomial (fun i => adjoinRangeElem k (Sum.elim x fun j => (y j : K)) (.inl i)) a) =
        laurentMonomial x a := by
    simp [laurentMonomial, map_prod, map_zpow₀]
  rw [hmK]
  exact ha.symm

/-- **The monomial subfield with a basis of values** (the choice of the subfield in the proof of Volume 5, Theorem 2.2.1 of the handbook, part on the value group). Let `V` be an Abhyankar valuation of the function field `K/k`, with value group `Γ` of rational rank `r` and residue field of transcendence degree `t` over `k`. Then there are `x_1, ..., x_r ∈ K` and `y_1, ..., y_t ∈ V` with all the properties of `Singularity.IsAbhyankarValuation.exists_isMonomialValuation_comap`, and moreover each value of `K` is the value of an element of `K₀ = k(x, y)`. So the values `v(x_i)` are a basis of `Γ`, the value group of the restriction of `V` to `K₀` is `Γ`, and the ramification index of `K/K₀` is 1. -/
theorem IsAbhyankarValuation.exists_isMonomialValuation_comap_basis (hK : IsFunctionField k K)
    (hV : IsAbhyankarValuation k V) :
    ∃ (r t : ℕ) (x : Fin r → K) (y : Fin t → V),
      Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) = r ∧
      Algebra.trdeg k (ResidueField V) = t ∧
      (∀ i, x i ≠ 0) ∧
      (∀ a : Fin r → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0) ∧
      (∀ z : K, z ≠ 0 →
        ∃ c : IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K))),
          V.valuation (algebraMap
            (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K c) =
            V.valuation z) ∧
      AlgebraicIndependent k (fun j => residue V (y j)) ∧
      AlgebraicIndependent k (Sum.elim x fun j => (y j : K)) ∧
      FiniteDimensional
        (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K ∧
      (∀ c ∈ IntermediateField.adjoin k
          (Set.range fun j => adjoinRangeElem k (Sum.elim x fun j => (y j : K)) (.inr j)),
        c ∈ V.comap (algebraMap
          (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K)) ∧
      IsMonomialValuation
        (IntermediateField.adjoin k
          (Set.range fun j => adjoinRangeElem k (Sum.elim x fun j => (y j : K)) (.inr j)))
        (V.comap (algebraMap
          (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K))
        (fun i => adjoinRangeElem k (Sum.elim x fun j => (y j : K)) (.inl i)) := by
  obtain ⟨r, t, _, y, hr, ht, -, -, hy, -⟩ := hV.exists_isMonomialValuation_comap hK
  obtain ⟨x, hx0, hx, hval, hind, hfin, hyV, hmon⟩ :=
    hV.exists_basis_isMonomialValuation_comap hK hr ht hy
  exact ⟨r, t, x, y, hr, ht, hx0, hx, hval, hy, hind, hfin, hyV, hmon⟩

/-- **A separating transcendence basis of residues** (the choice of `y` in the proof of Volume 5, Theorem 2.2.1 of the handbook). Let `V` be an Abhyankar valuation of the function field `K/k`, and assume that the residue field `Kv` is separably generated over `k`, that is, it has a separating transcendence basis. Let `t` be the transcendence degree of `Kv` over `k`. Then there are `y_1, ..., y_t ∈ V` whose residues are algebraically independent over `k`, such that `Kv` is separable over `k(ȳ_1, ..., ȳ_t)`. -/
theorem IsAbhyankarValuation.exists_isSeparable_residue (hK : IsFunctionField k K)
    (hV : IsAbhyankarValuation k V) (hsg : Algebra.IsSeparablyGenerated k (ResidueField V)) :
    ∃ (t : ℕ) (y : Fin t → V), Algebra.trdeg k (ResidueField V) = t ∧
      AlgebraicIndependent k (fun j => residue V (y j)) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (Set.range fun j => residue V (y j)))
        (ResidueField V) := by
  obtain ⟨_, t, _, _, -, ht, -⟩ := hV.exists_isMonomialValuation_comap hK
  obtain ⟨s, hs, hsep⟩ := hsg.isSeparable
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp (hs.cardinalMk_eq_trdeg.trans ht)
  have hy : ∀ j, ∃ a : V, residue V a = (e.symm j : ResidueField V) :=
    fun j => residue_surjective _
  choose y hy using hy
  have hrange : Set.range (fun j => residue V (y j)) = s := by
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      show residue V (y j) ∈ s
      rw [hy j]
      exact (e.symm j).2
    · intro hw
      exact ⟨e ⟨w, hw⟩,
        (hy (e ⟨w, hw⟩)).trans (congrArg Subtype.val (e.symm_apply_apply ⟨w, hw⟩))⟩
  refine ⟨t, y, ht, ?_, ?_⟩
  · convert hs.1.comp _ e.symm.injective using 1
    funext j
    exact hy j
  · rw [hrange]
    exact hsep

/-- **The choice of the subfield in the proof of Volume 5, Theorem 2.2.1 of the handbook.** Let `V` be an Abhyankar valuation of the function field `K/k` whose residue field `Kv` is separably generated over `k`, as in `Singularity.localUniformization_abhyankar`. Let `r` be the rational rank of the value group `Γ`, and let `t` be the transcendence degree of `Kv` over `k`. Then there are `x_1, ..., x_r ∈ K` and `y_1, ..., y_t ∈ V` with the following properties, for `K₀ = k(x, y)` and the restriction `v₀` of `V` to `K₀`.

1. The `x_i` are not zero, and their values are a basis of `Γ`: they are linearly independent over `ℤ`, and each value of `K` is the value of an element of `K₀`. So `e = 1` for `K/K₀`.
2. The residues `ȳ_j` are algebraically independent over `k`, and `Kv` is separable over `k(ȳ)`.
3. The residue of each element of `K₀ ∩ V` is in `k(ȳ)`. So the residue field of `v₀` is `k(ȳ)`, and `Kv` is separable over it.
4. The elements `x, y` are algebraically independent over `k`, and `K` is a finite extension of `K₀`.
5. The restriction `v₀` is trivial on `k(y)`, and it is the monomial valuation of `K₀ = k(y)(x_1, ..., x_r)` over `k(y)` with the weights `v(x_i)`.

The theorem does not prove local uniformization. The rest of the proof of Theorem 2.2.1 needs that the defect of `K/K₀` is 1 (Volume 5, Theorem 2.2.2) and the henselization, which are not in the library. -/
theorem IsAbhyankarValuation.exists_isMonomialValuation_comap_of_isSeparablyGenerated
    (hK : IsFunctionField k K) (hV : IsAbhyankarValuation k V)
    (hsg : Algebra.IsSeparablyGenerated k (ResidueField V)) :
    ∃ (r t : ℕ) (x : Fin r → K) (y : Fin t → V),
      Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) = r ∧
      Algebra.trdeg k (ResidueField V) = t ∧
      (∀ i, x i ≠ 0) ∧
      (∀ a : Fin r → ℤ, V.valuation (laurentMonomial x a) = 1 → a = 0) ∧
      (∀ z : K, z ≠ 0 →
        ∃ c : IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K))),
          V.valuation (algebraMap
            (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K c) =
            V.valuation z) ∧
      AlgebraicIndependent k (fun j => residue V (y j)) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (Set.range fun j => residue V (y j)))
        (ResidueField V) ∧
      (∀ (c : IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K))))
        (hc : (c : K) ∈ V),
        residue V ⟨c, hc⟩ ∈
          IntermediateField.adjoin k (Set.range fun j => residue V (y j))) ∧
      AlgebraicIndependent k (Sum.elim x fun j => (y j : K)) ∧
      FiniteDimensional
        (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K ∧
      (∀ c ∈ IntermediateField.adjoin k
          (Set.range fun j => adjoinRangeElem k (Sum.elim x fun j => (y j : K)) (.inr j)),
        c ∈ V.comap (algebraMap
          (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K)) ∧
      IsMonomialValuation
        (IntermediateField.adjoin k
          (Set.range fun j => adjoinRangeElem k (Sum.elim x fun j => (y j : K)) (.inr j)))
        (V.comap (algebraMap
          (IntermediateField.adjoin k (Set.range (Sum.elim x fun j => (y j : K)))) K))
        (fun i => adjoinRangeElem k (Sum.elim x fun j => (y j : K)) (.inl i)) := by
  obtain ⟨r, _, _, _, hr, -⟩ := hV.exists_isMonomialValuation_comap hK
  obtain ⟨t, y, ht, hy, hsep⟩ := hV.exists_isSeparable_residue hK hsg
  obtain ⟨x, hx0, hx, hval, hind, hfin, hyV, hmon⟩ :=
    hV.exists_basis_isMonomialValuation_comap hK hr ht hy
  exact ⟨r, t, x, y, hr, ht, hx0, hx, hval, hy, hsep,
    fun c hc => residue_mem_adjoin_of_mem_adjoin_sumElim hx0 hx hy c hc, hind, hfin, hyV, hmon⟩

end Abhyankar

end Singularity
