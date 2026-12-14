/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.T6Statements

/-!
# Local uniformization in the Abhyankar cell over an algebraically closed field

This file is part of the Lean work on Target T6 of milestone S15 (#687). It serves box B6: the Abhyankar cell `(n, 0)`. Let `k` be an algebraically closed field of characteristic `p > 0`, and let `K` be a function field over `k` of transcendence degree `n`. Let `V` be a valuation of `K/k` of rank 1, with rational rank `n` and a residue field that is algebraic over `k`. Then `V` has local uniformization. The file proves this with no other hypothesis.

## Main results

* `Singularity.T6AbhyankarCell.le_henselization_adjoin`: let `x` be a value basis of `V` with `K/k(x)` algebraic, and let the henselization of `k(x)` be algebraically maximal. Then `K` is in the henselization of `k(x)` (box B6.3).
* `Singularity.T6AbhyankarCell.hasLocalUniformization_abhyankar_algClosed`: a valuation of rank 1 in the Abhyankar cell `(n, 0)` over an algebraically closed field of characteristic `p > 0` has local uniformization (box B6.4).
* `Singularity.localUniformizationCellAlgClosed_abhyankar_holds`: the statement `Singularity.LocalUniformizationCellAlgClosed p n 0` holds for each `p`, so in characteristic 0 too (box A3). For a prime `p` the proof is box B6.4. For `p` not prime the field has characteristic 0, and the theorem of Knaf and Kuhlmann (`Singularity.localUniformization_abhyankar_holds`) gives it.

## The proof

1. The valuation is an Abhyankar valuation. Take `x_1, ..., x_n ∈ K` whose values are a basis of the value group `ℤ ^ n` (`Singularity.IsAbhyankarValuation.exists_laurentMonomial_basis`). The `x_i` are algebraically independent (`Singularity.algebraicIndependent_of_valuation_laurentMonomial`), so `K/k(x)` is finite. The restriction of `V` to `k(x)` is monomial. The residue field of `V` is `k`, so `K/k(x)` is immediate (box B6.1).
2. Take an algebraic closure `Ω` of `K` and an extension `W` of `V` to `Ω`. The henselization of `k(x)` in `Ω` is algebraically maximal (`Singularity.isAlgebraicallyMaximalIn_henselization_of_comap_eq`, box B6.2). This uses the rank 1 and the prime `p`.
3. Let `a ∈ K`. The field `k(x)^h(a)` is in the henselization `K^h`, so it is an immediate extension of `k(x)^h`. It is algebraic over `k(x)^h`, so it is equal to `k(x)^h`. Thus `K ⊆ k(x)^h`. Then `K/k(x)` is separable, and `k(x)` is dense in `K` (box B6.3).
4. The restriction of `V` to `k(x)` has local uniformization (`Singularity.hasLocalUniformization_of_isMonomialValuation`). The étale lift (`Singularity.T1EtaleLift.hasLocalUniformization_of_denseSubfield`) carries it to `K` (box B6.4).

The proof does not use the descent of Target T1.

## Notes

This file proves one cell of local uniformization. It does not prove local uniformization in characteristic `p` in dimension 4 or more, which is open.

## References

* The handbook, Volume 9, Section 13.7: Lemma 13.7.1, Lemma 13.7.2, Proposition 13.7.3, Proposition 13.7.4 and Theorem 13.7.5.
* The handbook, Volume 9, Section 3.53, Section 3.55 (fact (M1)), Lemma 4.5.1 and Theorem 4.6.15, part 1.
* The handbook, Volume 5, Theorem 2.2.1 and Corollary 4.5.6.
-/

open IntermediateField IsLocalRing

universe u

namespace Singularity

namespace T6AbhyankarCell

open T1DescentAssembly T1CompleteCase

section Henselization

variable {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K}
  {W : ValuationSubring Ω}

/-- **`K` is in the henselization of `k(x)`** (Volume 9, Proposition 13.7.4, part 1 of the handbook). Let `W ∩ K = V`, let the residue field of `V` be `k`, and let the values of `x_1, ..., x_n` be a basis of the value group of `V`. Let `K/k(x)` be algebraic, let each intermediate field of `Ω/k` be dense in its henselization, and let the henselization `k(x)^h` be algebraically maximal. Then `K ⊆ k(x)^h`. For `a ∈ K`, the field `k(x)^h(a)` is in `K^h`, so it has the values and the residues of `k(x)`. So it is an immediate algebraic extension of `k(x)^h`, and it is equal to `k(x)^h`. -/
theorem le_henselization_adjoin [Algebra k V] [IsScalarTower k V K]
    (hVW : W.comap (algebraMap K Ω) = V)
    (hres : Function.Surjective (algebraMap k (ResidueField V)))
    (hdense : ∀ (F : IntermediateField k Ω) (z y : Ω), z ∈ henselization W.valuation F → y ≠ 0 →
      ∃ c ∈ F, W.valuation (z - c) < W.valuation y)
    {n : ℕ} {x : Fin n → K} (hx : IsValueBasis V x)
    [Algebra.IsAlgebraic (adjoin k (Set.range x)) K]
    (hAM : IsAlgebraicallyMaximalIn
      (henselization W.valuation ((adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω)))
      W.valuation) :
    (IsScalarTower.toAlgHom k K Ω).fieldRange ≤
      henselization W.valuation ((adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω)) := by
  classical
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  set B₀ := adjoin k (Set.range x) with hB₀
  set B := B₀.map ι with hB
  set KB := henselization W.valuation B with hKB
  set H := henselization W.valuation ι.fieldRange with hH
  -- The inclusions `B ⊆ K_B ⊆ H` and `K ⊆ H`.
  have hBK : B ≤ ι.fieldRange := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := (IntermediateField.mem_map _).1 hz
    exact AlgHom.mem_fieldRange.2 ⟨a, rfl⟩
  have hBKB : B ≤ KB := (isHenselizationIn_henselization W.valuation _).le
  have hKBH : KB ≤ H := (isHenselizationIn_henselization W.valuation B).mono hBK
    (isHenselizationIn_henselization W.valuation _)
  have hKH : ι.fieldRange ≤ H := (isHenselizationIn_henselization W.valuation _).le
  -- The values and the residues of `H` are those of `B`.
  have hHB := fun u (hu : u ∈ H) => exists_mem_adjoin_of_mem_henselization hVW hres hx
    (hdense ι.fieldRange) hu
  intro α hαK
  obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hαK
  -- The element `ι a` is integral over `K_B`.
  have hint : IsIntegral KB (ι a) := by
    let φ : B₀ →+* KB := ((inclusion hBKB).comp (B₀.equivMap ι).toAlgHom).toRingHom
    exact IsIntegral.map_of_comp_eq φ (algebraMap K Ω) rfl
      (Algebra.IsAlgebraic.isAlgebraic (R := B₀) a).isIntegral
  -- The extension `K_B(ι a) / K_B` is immediate, so it is trivial.
  have : FiniteDimensional KB KB⟮ι a⟯ := adjoin.finiteDimensional hint
  have hsub : ∀ u ∈ KB⟮ι a⟯, u ∈ H := fun u hu =>
    (adjoin_simple_le_iff.2 (hKH hαK) : KB⟮ι a⟯ ≤ IntermediateField.extendScalars hKBH) hu
  have hbot := hAM KB⟮ι a⟯ inferInstance ⟨fun u hu hu0 => ?_, fun u hu hu1 => ?_⟩
  · have hmem := mem_adjoin_simple_self KB (ι a)
    rw [hbot] at hmem
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hmem
    rw [← hc]
    exact c.2
  · obtain ⟨b', hb', hv⟩ := (hHB u (hsub u hu)).1 hu0
    exact ⟨⟨b', hBKB hb'⟩, hv⟩
  · obtain ⟨b', hb', hv⟩ := (hHB u (hsub u hu)).2 hu1
    exact ⟨⟨b', hBKB hb'⟩, hv⟩

end Henselization

/-- **Local uniformization in the Abhyankar cell `(n, 0)`** (Volume 9, Theorem 13.7.5 of the handbook). Let `k` be an algebraically closed field of characteristic `p > 0`, and let `K` be a function field over `k` of transcendence degree `n`. Let `V` be a valuation subring of `K` that contains `k`, of dimension 1, with a residue field of transcendence degree 0 over `k` and a value group of rational rank `n`. Then `V` has local uniformization. -/
theorem hasLocalUniformization_abhyankar_algClosed (p : ℕ) [Fact p.Prime] {n : ℕ}
    {k K : Type*} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = n) (V : ValuationSubring K)
    [Algebra k V] [IsScalarTower k V K] (hdim : ringKrullDim V = 1)
    (h0 : residueTrdeg k V = 0) (hr : rationalRank V = n) : HasLocalUniformization k V := by
  classical
  -- Step 1: a basis of values `x`, and the field `B₀ = k(x)`.
  have hres : Function.Surjective (algebraMap k (ResidueField V)) :=
    (surjective_algebraMap_residueField_iff V).2 h0
  have hab : IsAbhyankarValuation k V :=
    (isAbhyankarValuation_iff_of_cell (r := n) (s := 0) (by rw [htr, add_zero]) V h0 hr).2 rfl
  obtain ⟨x, hx0, hxind, hxval⟩ := hab.exists_laurentMonomial_basis hK hr
  have hx : IsValueBasis V x := ⟨hx0, hxind, hxval⟩
  set B₀ := adjoin k (Set.range x) with hB₀
  have hindx : AlgebraicIndependent k x :=
    algebraicIndependent_of_valuation_laurentMonomial V hx0
      (fun _ hc => MonomialValuation.valuation_algebraMap_eq_one (V := V) hc) hxind
  have : FiniteDimensional B₀ K :=
    finiteDimensional_adjoin_of_algebraicIndependent hK hindx (by rw [htr, Fintype.card_fin])
  -- Step 2: the extension `W` of `V` to `Ω`, and the algebraic maximality of `k(x)^h`.
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure K) V
  have hdense : ∀ (F : IntermediateField k (AlgebraicClosure K)) (z y : AlgebraicClosure K),
      z ∈ henselization W.valuation F → y ≠ 0 → ∃ c ∈ F, W.valuation (z - c) < W.valuation y :=
    fun F _ _ hz hy => exists_valuation_sub_lt_of_mem_henselization W
      (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hdim he hy)
      F hz hy
  have hAM := isAlgebraicallyMaximalIn_henselization_of_comap_eq (k := k) p hW hdim hr hx
  -- Step 3: `K ⊆ k(x)^h`, so `K/k(x)` is separable and `k(x)` is dense in `K`.
  have hle := le_henselization_adjoin hW hres hdense hx hAM
  have : Algebra.IsSeparable B₀ K := isSeparable_of_le_henselization hle
  have hE : DenseSubfield V.valuation B₀.toSubfield :=
    denseSubfield_of_le_henselization hW hle (hdense _)
  -- Step 4: the monomial valuation on `k(x)`, and the étale lift.
  refine T1EtaleLift.hasLocalUniformization_of_denseSubfield hE ?_
  let : Algebra k (V.comap (algebraMap B₀ K)) :=
    ((algebraMap k B₀).codRestrict _ (T1LocalUniformization.algebraMap_mem_comap B₀)).toAlgebra
  have : IsScalarTower k (V.comap (algebraMap B₀ K)) B₀ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine hasLocalUniformization_of_isMonomialValuation (x := adjoinRangeElem k x)
    ⟨fun i h => hx0 i (congrArg Subtype.val h), adjoin_range_adjoinRangeElem (k := k) x,
      fun a ha => hxind a ?_⟩
  rwa [comap_valuation_eq_one_iff, map_laurentMonomial] at ha

end T6AbhyankarCell

/-- **The Abhyankar cell `(n, 0)` over an algebraically closed field** (Volume 9, Theorem 13.7.5 of the handbook). For each `p` and each `n`, the statement `Singularity.LocalUniformizationCellAlgClosed p n 0` holds, with no hypothesis. For a prime `p` this is `Singularity.T6AbhyankarCell.hasLocalUniformization_abhyankar_algClosed` for each valuation of the cell. Otherwise the field `k` has characteristic 0. The residue field of a valuation of the cell is algebraic over the perfect field `k`, so it is separable over `k`, and the theorem of Knaf and Kuhlmann (`Singularity.localUniformization_abhyankar_holds`) gives local uniformization. -/
theorem localUniformizationCellAlgClosed_abhyankar_holds (p n : ℕ) :
    LocalUniformizationCellAlgClosed.{u} p n 0 := by
  intro k K _ _ _ _ _ hK htr V _ _ hdim h0 hr
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    exact T6AbhyankarCell.hasLocalUniformization_abhyankar_algClosed p hK htr V hdim h0 hr
  · have : Algebra.IsAlgebraic k (ResidueField V) := (residueTrdeg_eq_zero_iff V).mp h0
    have : Algebra.IsSeparable k (ResidueField V) := Algebra.IsAlgebraic.isSeparable_of_perfectField
    exact localUniformization_abhyankar_holds k K hK V
      ((isAbhyankarValuation_iff_of_cell htr V h0 hr).mpr rfl) inferInstance

end Singularity
