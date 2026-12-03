/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalExchange
import Singularity.Valuation.T3Assembly
import Singularity.Valuation.T4HenselianRational
import Singularity.Valuation.T1HenselizationDense
import Singularity.Algebra.SeparatingBasis
import Singularity.Algebra.Regular
import Singularity.Valuation.T3InseparableBase
import Singularity.Valuation.LocalUniformizationMonomial

/-!
# Dense rational subfields and HR

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B6 of the proof tree, on rational complete fields. It proves Theorem 7.4.2 of Volume 9 of the handbook (Theorem 6.11.2) in the case `d = r + 1`, the last step HR(`F`) of Corollary 7.4.7 (Corollary 6.11.6), and Theorem 7.4.9 (Theorem 6.11.8). It uses the results on complete fields from `Singularity/Valuation/T3RationalComplete.lean` and `Singularity/Valuation/T3RationalExchange.lean`.

## Main results

* `Singularity.T3RationalDense.denseSubfield_of_le_henselization`: Theorem 7.4.2, part 1. If `K` lies in the henselization of `E = k(x, t)`, then `E` is dense in `K`.
* `Singularity.T3RationalDense.denseSubfield_adjoin_comp`: Theorem 7.4.2, part 1, the last claim. If `k(ζ)` is dense in `K`, then it is dense in the completion.
* `Singularity.T3RationalDense.isPBasisFamily_of_isAnalyticCompletion` and `Singularity.T3RationalDense.isSeparable_of_dense`: Theorem 7.4.2, part 2, the first claims. If `[K̂ : K̂^p] = p ^ (r + 1)` and `k(ζ)` is dense in `K` for `r + 1` elements `ζ`, then `ζ` is a `p`-basis of `K`, and `K` is separable over `k(ζ)`.
* `Singularity.T3RationalDense.hasRationalHenselianSubfield_of_dense`: Theorem 7.4.2, part 2. If the values of `x_1, ..., x_r` are independent and `k(x, t)` is dense in `K`, then HR(`K`) holds.
* `Singularity.T3RationalDense.hasRationalHenselianSubfield_iff_exists_dense`: Theorem 7.4.2, part 3, in the case `d = r + 1`. HR(`K`) holds if and only if some such `k(x, t)` is dense in `K`.
* `Singularity.T3RationalDense.hasRationalHenselianSubfield_of_dense_completion`: Corollary 7.4.7, the last step. If `k(ζ)` is dense in the completion for elements `ζ = (T, X)` of the completion with independent values of the `X_i`, then HR(`K`) holds.
* `Singularity.T3RationalDense.hasRationalHenselianSubfield_iff_isRationalCompleteField`: Theorem 7.4.9, part 1. HR(`K`) holds if and only if the completion is a rational complete field of rational rank `r` over `k`.
* `Singularity.T3RationalDense.hasRationalHenselianSubfield_iff_of_algEquiv`: Theorem 7.4.9, part 2. If the completions of `K` and `K'` are isomorphic over `k` by a map that scales the values, then HR(`K`) holds if and only if HR(`K'`) holds.

## The proof

For part 1 each `z ∈ K` is in the henselization of `E`, so it is a limit of elements of `E` (`exists_valuation_sub_lt_of_mem_henselization`). For part 2 the density of `k(ζ)` passes to the completion `K̂` (`denseSubfield_adjoin_comp`). So `ζ` is a `p`-basis of `K̂` (`isPBasisFamily_of_dense`). The `p`-monomials of `ζ` stay linearly independent in `K`, and `[K : K^p] = p ^ (r + 1)` (`finrank_pthPowers`), so `ζ` is a `p`-basis of `K`. Each element of `K` is then `∑ c_β ^ p ζ ^ β`, so the Kähler differentials of `K` over `k(ζ)` are `0`, and `K` is separable over `k(ζ)` (`isSeparable_adjoin_of_span`). The henselization of `E` contains each element that is separable over `E` and is a limit of elements of `E` (`mem_henselization_of_isSeparable`). This gives HR(`K`).

For Corollary 7.4.7 the exchange `exists_dense_algEquiv` gives elements `ζ'` of `K` with the values of `ζ` such that `k(ζ')` is dense in `K̂`. Then `k(ζ')` is dense in `K`, and part 2 applies. For Theorem 7.4.9 HR(`K`) gives a dense `k(t, x)` with `K` separable over it, so `t, x` are algebraically independent and form a rational coordinate system of `K̂`. The residue field of `V` is `k`, and the rational rank of `V` is `r`, so each value is a value of a Laurent monomial in `x` up to torsion (`exists_pow_valuation_eq`). In the other direction the coordinate system of `K̂` gives HR(`K`) by Corollary 7.4.7. For part 2 an isomorphism `σ` with `w' ∘ σ = w ^ c` maps a rational coordinate system to a rational coordinate system (`isRationalCompleteField_of_algEquiv`), and part 1 applies to both fields.

## The scope

* Theorem 7.4.2 is proved in the case `d = r + 1`, `[K̂ : K̂^p] = p ^ (r + 1)`, which is the case of Target T3. The completion is the data `IsAnalyticCompletion` of Target T3. Part 4 of Theorem 7.4.2 is in `hasRationalHenselianSubfield_of_dense_completion`.
* In Theorem 7.4.9, part 2, the condition `ν' ∘ σ = λ ν` on the additive valuations is the condition `w' ∘ σ = w ^ c` on the multiplicative valuations with values in `ℝ≥0`.
* The extension to `K(g^{1/p})` in Lemma 7.4.10 and Lemma 7.4.4, part 2 (Lemma 6.11.4, part 2), are not proved here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.2, Corollary 7.4.7 and Theorem 7.4.9, and the remark after Definition 7.4.8.
* The handbook, Volume 9, Section 6.11: Theorem 6.11.2, Corollary 6.11.6, Definition 6.11.7 and Theorem 6.11.8.
* The handbook, Volume 9, Section 7.2: fact (F3), the `p`-degree of a function field.
-/

open scoped NNReal Topology

open IntermediateField Module

namespace Singularity

namespace T3RationalDense

open T1DescentAssembly T2Assembly T3Assembly T3RationalComplete

/-! ### Completeness -/

section Complete

variable {L : Type*} [Field L] [Valued L ℝ≥0] [(Valued.v : Valuation L ℝ≥0).IsNontrivial]

/-- **Sequential completeness gives completeness.** Let `L` be a valued field of rank one. If each Cauchy sequence for the valuation has a limit (`IsSequentiallyComplete`), then `L` is complete for the uniform structure of the valuation. -/
theorem completeSpace_of_isSequentiallyComplete
    (h : IsSequentiallyComplete (Valued.v : Valuation L ℝ≥0)) : CompleteSpace L := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation L ℝ≥0)
  let := Valued.toNormedField L ℝ≥0
  refine Metric.complete_of_cauchySeq_tendsto fun a ha => ?_
  obtain ⟨x, hx⟩ := h a fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha (ε : ℝ) (by exact_mod_cast hε)
    refine ⟨N, fun i j hi hj => ?_⟩
    have h' := hN i hi j hj
    rw [dist_eq_norm, T3CompletionDegree.norm_eq] at h'
    exact_mod_cast h'
  refine ⟨x, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx (Real.toNNReal ε) (Real.toNNReal_pos.mpr hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, T3CompletionDegree.norm_eq]
  exact Real.lt_toNNReal_iff_coe_lt.mp (hN n hn)

end Complete

/-! ### Density -/

section Density

variable {K L Γ₀ Γ₁ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₁]

/-- **A larger subfield is dense.** -/
theorem denseSubfield_mono {v : Valuation L Γ₀} {E E' : Subfield L} (hE : DenseSubfield v E)
    (h : E ≤ E') : DenseSubfield v E' := fun z y hy => by
  obtain ⟨c, hc, hzc⟩ := hE z y hy
  exact ⟨c, h hc, hzc⟩

/-- **Density passes to a dense extension.** Volume 9, the transitivity of density in the proof of Theorem 7.4.2, part 2, of the handbook (Theorem 6.11.2). Let `ι : K → L` be a map of fields such that the restriction of the valuation `w` of `L` to `K` is equivalent to the valuation `v` of `K`, and such that `K` is dense in `L`. If `E` is dense in `K`, then the image of `E` is dense in `L`. -/
theorem denseSubfield_map (ι : K →+* L) {w : Valuation L Γ₀} {v : Valuation K Γ₁}
    (hequiv : (w.comap ι).IsEquiv v) (hK : DenseSubfield w ι.fieldRange) {E : Subfield K}
    (hE : DenseSubfield v E) : DenseSubfield w (E.map ι) := by
  intro z y hy
  obtain ⟨_, ⟨a, rfl⟩, hza⟩ := hK z y hy
  obtain ⟨_, ⟨b, rfl⟩, hyb⟩ := hK y y hy
  have hb : w (ι b) = w y := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]
    exact hyb
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, eq_comm, Valuation.zero_iff] at hb
    exact hy hb
  obtain ⟨e, he, hae⟩ := hE a b hb0
  have hae' : w (ι (a - e)) < w (ι b) :=
    (Valuation.isEquiv_iff_val_lt_val.mp hequiv).mpr hae
  refine ⟨ι e, ⟨e, he, rfl⟩, ?_⟩
  have hsplit : z - ι e = (z - ι a) + ι (a - e) := by
    rw [map_sub]
    ring
  rw [hsplit]
  exact Valuation.map_add_lt w hza (hb ▸ hae')

/-- **Density comes back from a dense extension.** Volume 9, Lemma 3.45.5, part 3, of the handbook, in the form of the proof of Corollary 7.4.7 (Corollary 6.11.6). Let `ι : K → L` be as in `denseSubfield_map`, and let `E` be a subfield of `K` whose image is dense in `L`. Then `E` is dense in `K`. -/
theorem denseSubfield_of_map (ι : K →+* L) {w : Valuation L Γ₀} {v : Valuation K Γ₁}
    (hequiv : (w.comap ι).IsEquiv v) {E : Subfield K} (hE : DenseSubfield w (E.map ι)) :
    DenseSubfield v E := by
  intro z y hy
  obtain ⟨_, ⟨e, he, rfl⟩, hze⟩ := hE (ι z) (ι y) ((map_ne_zero ι).mpr hy)
  refine ⟨e, he, (Valuation.isEquiv_iff_val_lt_val.mp hequiv).mp ?_⟩
  show w (ι (z - e)) < w (ι y)
  rw [map_sub]
  exact hze

/-- **A dense rational subfield of `K` is dense in the completion.** Volume 9, Theorem 7.4.2, part 1, of the handbook (Theorem 6.11.2, part 1), the last claim. Let `L` be a field over `K` such that the restriction of the valuation `w` of `L` to `K` is equivalent to `v`, and `K` is dense in `L`. If `k(ζ)` is dense in `K`, then `k(ζ)` is dense in `L`. -/
theorem denseSubfield_adjoin_comp {k : Type*} [Field k] [Algebra k K] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] {w : Valuation L Γ₀} {v : Valuation K Γ₁}
    (hequiv : (w.comap (algebraMap K L)).IsEquiv v) (hK : DenseSubfield w (algebraMap K L).fieldRange)
    {ι : Type*} (ζ : ι → K) (hd : DenseSubfield v (adjoin k (Set.range ζ)).toSubfield) :
    DenseSubfield w (adjoin k (Set.range (algebraMap K L ∘ ζ))).toSubfield := by
  refine denseSubfield_mono (denseSubfield_map (algebraMap K L) hequiv hK hd) ?_
  rintro _ ⟨e, he, rfl⟩
  have h : (IsScalarTower.toAlgHom k K L) e ∈
      adjoin k (⇑(IsScalarTower.toAlgHom k K L) '' Set.range ζ) := by
    rw [← IntermediateField.adjoin_map]
    exact ⟨e, he, rfl⟩
  rw [← Set.range_comp] at h
  exact h

end Density

/-! ### Theorem 7.4.2, part 1 -/

section PartOne

variable {r : ℕ} {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V]
  {W : ValuationSubring Ω}

/-- **HR gives a dense rational subfield.** Volume 9, Theorem 7.4.2, part 1, of the handbook (Theorem 6.11.2, part 1), for the field `K`. Let `(K, V)` be in the setting of Target T3, with `Ω` algebraic over `K`. If `K` lies in the henselization of `E = k(x, t)`, then `E` is dense in `K`. -/
theorem denseSubfield_of_le_henselization [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
    (hS : IsT2Setting r k K Ω V W) {S : Set K}
    (h : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤
      henselization W.valuation ((adjoin k S).map (IsScalarTower.toAlgHom k K Ω))) :
    DenseSubfield V.valuation (adjoin k S).toSubfield := by
  intro z y hy
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun e y he hy =>
    exists_valuation_pow_lt_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq he hy
  have hz : algebraMap K Ω z ∈ henselization W.valuation
      ((adjoin k S).map (IsScalarTower.toAlgHom k K Ω)) := h ⟨z, rfl⟩
  obtain ⟨c, hc, hzc⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ hz
    ((map_ne_zero (algebraMap K Ω)).mpr hy)
  obtain ⟨e, he, rfl⟩ := (IntermediateField.mem_map _).mp hc
  refine ⟨e, he, ?_⟩
  rw [valuation_lt_iff_of_comap_eq hS.comap_eq, map_sub]
  exact hzc

end PartOne

/-! ### Separability from a spanning family -/

section Separable

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP K p]
  {ι : Type*} [Fintype ι]

/-- **Spanning monomials give a separable extension.** Volume 9, Theorem 7.4.2, part 2, of the handbook (Theorem 6.11.2, part 2), the step from a `p`-basis to a separating transcendence basis. Let `K/k` be finitely generated of characteristic `p`, and let the `p`-monomials of `ζ` span `K` over `K^p`. Then `K` is separable over `k(ζ)`. Each element is `∑ c_β ^ p ζ ^ β`, so the derivations of `K` over `k(ζ)` vanish, and a finitely generated extension with no differentials is separable. -/
theorem isSeparable_adjoin_of_span [Algebra.EssFiniteType k K] (ζ : ι → K)
    (hspan : ∀ g : K, g ∈ Submodule.span (pthPowers K p) (Set.range (pmon p ζ))) :
    Algebra.IsSeparable (adjoin k (Set.range ζ)) K := by
  set E := adjoin k (Set.range ζ)
  have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp k E K
  have hD : ∀ g : K, KaehlerDifferential.D E K g = 0 := by
    intro g
    induction hspan g using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      have hmem : pmon p ζ β ∈ E := by
        rw [pmon_def, mon]
        refine prod_mem fun i _ => pow_mem (subset_adjoin k _ (Set.mem_range_self i)) _
      exact (KaehlerDifferential.D E K).map_algebraMap ⟨_, hmem⟩
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx =>
      obtain ⟨b, hb⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers c.2
      rw [Subfield.smul_def, smul_eq_mul, Derivation.leibniz, hx, smul_zero, zero_add, ← hb,
        Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul,
        smul_zero]
  have : Subsingleton (Ω[K⁄E]) := by
    refine ⟨fun ω ω' => ?_⟩
    have hω : ∀ ω : Ω[K⁄E], ω = 0 := by
      intro ω
      have hmem : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D E K)) := by
        rw [KaehlerDifferential.span_range_derivation]
        trivial
      induction hmem using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        exact hD g
      | zero => rfl
      | add x y _ _ hx hy => rw [hx, hy, add_zero]
      | smul c x _ hx => rw [hx, smul_zero]
    rw [hω ω, hω ω']
  have : Algebra.FormallyUnramified E K := ⟨this⟩
  exact Algebra.FormallyUnramified.isSeparable E K

end Separable

/-! ### The `p`-degree of a function field -/

section Degree

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **The `p`-degree of a function field.** Volume 9, fact (F3) of Section 7.2 of the handbook. Let `k` be perfect and let `K/k` be finitely generated of characteristic `p` and of transcendence degree `n`. Then `[K : K^p] = p ^ n`. -/
theorem finrank_pthPowers [PerfectField k] [Algebra.EssFiniteType k K] {n : ℕ}
    (hn : Algebra.trdeg k K = n) : finrank (pthPowers K p) K = p ^ n := by
  have h : (pthPowers K p).toSubring = (frobenius K p).range := by
    ext x
    rw [Subfield.mem_toSubring, ← SetLike.mem_coe, T3CompletionDegree.coe_pthPowers_eq_range,
      RingHom.mem_range]
    rfl
  have h' : finrank (pthPowers K p) K = finrank (pthPowers K p).toSubring K := rfl
  rw [h', h]
  exact Singularity.Algebra.finrank_frobenius_range_of_perfectField (k := k) hn

omit [Fact p.Prime] [CharP K p] in
/-- **Linear independence comes back from an extension.** If `ι : K → L` is a map of fields and the `p`-monomials of `ι ∘ ζ` are linearly independent over `L^p`, then the `p`-monomials of `ζ` are linearly independent over `K^p`. -/
theorem linearIndependent_pmon_of_map {L : Type*} [Field L] (f : K →+* L) {ι : Type*}
    [Fintype ι] (ζ : ι → K) (h : LinearIndependent (pthPowers L p) (pmon p (f ∘ ζ))) :
    LinearIndependent (pthPowers K p) (pmon p ζ) := by
  rw [linearIndependent_iff'] at h ⊢
  intro s g hg i hi
  let g' : (ι → Fin p) → pthPowers L p := fun β =>
    ⟨f (g β), T3CompletionDegree.map_mem_pthPowers f (g β).2⟩
  have hmon : ∀ β, pmon p (f ∘ ζ) β = f (pmon p ζ β) := fun β => by
    simp only [pmon_def, mon, map_prod, map_pow, Function.comp_apply]
  have h0 : ∑ β ∈ s, g' β • pmon p (f ∘ ζ) β = 0 := by
    have h1 : f (∑ β ∈ s, g β • pmon p ζ β) = 0 := by rw [hg, map_zero]
    rw [← h1, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    show f (g β) * pmon p (f ∘ ζ) β = f ((g β : K) * pmon p ζ β)
    rw [map_mul, hmon]
  have := h s g' h0 i hi
  have h2 : f (g i) = 0 := congrArg Subtype.val this
  exact Subtype.ext ((map_eq_zero f).mp h2)

end Degree

/-! ### Theorem 7.4.2, part 2 -/

section PartTwo

variable {k K L : Type*} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] {p : ℕ} [hp : Fact p.Prime] [ExpChar k p] [PerfectRing k p] [CharP K p]
  [CharP L p] [Valued L ℝ≥0] [(Valued.v : Valuation L ℝ≥0).IsNontrivial] [CompleteSpace L]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

omit [CharP K p] in
/-- **A `p`-basis of the completion gives a `p`-basis of `K`.** Volume 9, Theorem 7.4.2, part 2, of the handbook (Theorem 6.11.2, part 2), the step from `F̂` to `F`. Let `f : K → L` be a map of fields of characteristic `p`, let `f ∘ ζ` be a `p`-basis of `L`, and let `[K : K^p] = p ^ |ι|`. Then `ζ` is a `p`-basis of `K`. -/
theorem isPBasisFamily_of_map {L' : Type*} [Field L'] (f : K →+* L') {ζ : ι → K}
    (h : IsPBasisFamily p (f ∘ ζ)) (hdeg : finrank (pthPowers K p) K = p ^ Fintype.card ι) :
    IsPBasisFamily p ζ := by
  have hli := linearIndependent_pmon_of_map f ζ h.1
  have hpos : 0 < finrank (pthPowers K p) K := by
    rw [hdeg]
    exact pow_pos hp.out.pos _
  have : FiniteDimensional (pthPowers K p) K := Module.finite_of_finrank_pos hpos
  have hcard : Fintype.card (ι → Fin p) = finrank (pthPowers K p) K := by
    rw [hdeg, Fintype.card_fun, Fintype.card_fin]
  have htop := hli.span_eq_top_of_card_eq_finrank' hcard
  exact ⟨hli, fun g => htop ▸ Submodule.mem_top⟩

omit [CharP K p] in
/-- **A dense rational subfield gives a `p`-basis of `K` and of the completion.** Volume 9, Theorem 7.4.2, part 2, of the handbook (Theorem 6.11.2, part 2), the first claim. Let `L` be a complete valued field of rank one over `K`, such that the restriction of its valuation to `K` is equivalent to `v`, `K` is dense in `L`, and `[L : L^p] = p ^ |ι|`. Let `[K : K^p] = p ^ |ι|`, and let `k(ζ)` be dense in `K`. Then `ζ` is a `p`-basis of `L` and of `K`. -/
theorem isPBasisFamily_of_denseSubfield
    (hequiv : ((Valued.v : Valuation L ℝ≥0).comap (algebraMap K L)).IsEquiv v)
    (hK : DenseSubfield (Valued.v : Valuation L ℝ≥0) (algebraMap K L).fieldRange)
    (hdegL : finrank (pthPowers L p) L = p ^ Fintype.card ι)
    (hdegK : finrank (pthPowers K p) K = p ^ Fintype.card ι) (ζ : ι → K)
    (hd : DenseSubfield v (adjoin k (Set.range ζ)).toSubfield) :
    IsPBasisFamily p (algebraMap K L ∘ ζ) ∧ IsPBasisFamily p ζ := by
  have hL : IsPBasisFamily p (algebraMap K L ∘ ζ) :=
    isPBasisFamily_of_dense k (denseSubfield_adjoin_comp hequiv hK ζ hd) hdegL
  exact ⟨hL, isPBasisFamily_of_map (algebraMap K L) hL hdegK⟩

end PartTwo

/-! ### HR in the case `d = r + 1` -/

section HR

universe u

variable {p r : ℕ} [hp : Fact p.Prime] {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] {W : ValuationSubring Ω}

/-- **A valuation of rank one is not trivial.** If the valuation subring `V` has dimension 1, then some nonzero `a` has `v a < 1`. -/
theorem exists_valuation_lt_one (hV : ringKrullDim V = 1) :
    ∃ a : K, a ≠ 0 ∧ V.valuation a < 1 := by
  have hnf := Singularity.Algebra.not_isField_of_ringKrullDim_eq_one hV
  rw [IsLocalRing.isField_iff_maximalIdeal_eq] at hnf
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnf
  exact ⟨a, fun h => ha0 (Subtype.ext h), (ValuationSubring.valuation_lt_one_iff V a).mp ha⟩

omit [IsAlgClosed k] [CharP k p] [Algebra k V] in
/-- **Separability passes to the image in `Ω`.** If `K` is separable over an intermediate field `E` of `K/k`, then the image of each `a ∈ K` in `Ω` is separable over the image of `E`. -/
theorem isSeparable_map (E : IntermediateField k K) [Algebra.IsSeparable E K] (a : K) :
    IsSeparable (E.map (IsScalarTower.toAlgHom k K Ω)) (algebraMap K Ω a) := by
  set f := IsScalarTower.toAlgHom k K Ω
  set φ := IntermediateField.equivMap E f
  have hsep : (minpoly E a).Separable := Algebra.IsSeparable.isSeparable E a
  refine Polynomial.Separable.of_dvd (hsep.map (f := (φ : E →+* E.map f)))
    (minpoly.dvd _ _ ?_)
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap (E.map f) Ω).comp (φ : E →+* E.map f) =
      (algebraMap K Ω).comp (algebraMap E K) := by
    ext e
    rfl
  rw [hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]

/-- **A dense rational subfield gives a `p`-basis of `K`.** Volume 9, Theorem 7.4.2, part 2, of the handbook (Theorem 6.11.2, part 2), for the data of Target T3 with `d = r + 1`. Let `(K, V)` be in the setting of Target T3 with `[K̂ : K̂^p] = p ^ (r + 1)`, and let `ζ` be `r + 1` elements of `K` such that `k(ζ)` is dense in `K`. Then `ζ` is a `p`-basis of `K`. -/
theorem isPBasisFamily_of_isAnalyticCompletion (hD : IsT2Data r k K V)
    (hL : IsAnalyticCompletion p r V) (ζ : Fin (r + 1) → K)
    (hd : DenseSubfield V.valuation (adjoin k (Set.range ζ)).toSubfield) :
    IsPBasisFamily p ζ := by
  obtain ⟨L, _, _, w, hequiv, hcomp, hKd, hdeg⟩ := hL
  let : Valued L ℝ≥0 := Valued.mk' w
  obtain ⟨a, ha0, ha1⟩ := exists_valuation_lt_one hD.ringKrullDim_eq
  have hwa : w (algebraMap K L a) < 1 := (Valuation.isEquiv_iff_val_lt_one.mp hequiv).mpr ha1
  have : (Valued.v : Valuation L ℝ≥0).IsNontrivial :=
    ⟨⟨algebraMap K L a, (map_ne_zero w).mpr ((map_ne_zero _).mpr ha0), hwa.ne⟩⟩
  have := completeSpace_of_isSequentiallyComplete (L := L) hcomp
  let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : ExpChar k p := ExpChar.prime hp.out
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hD.isFunctionField
  have hdegK : finrank (pthPowers K p) K = p ^ Fintype.card (Fin (r + 1)) := by
    rw [Fintype.card_fin]
    exact finrank_pthPowers (k := k) hD.trdeg
  have hdegL : finrank (pthPowers L p) L = p ^ Fintype.card (Fin (r + 1)) := by
    rw [Fintype.card_fin]
    exact hdeg
  exact (isPBasisFamily_of_denseSubfield (k := k) (L := L) hequiv hKd hdegL hdegK ζ hd).2

/-- **A dense rational subfield gives a separating transcendence basis.** Volume 9, Theorem 7.4.2, part 2, of the handbook (Theorem 6.11.2, part 2), the second claim. In the setting of `isPBasisFamily_of_isAnalyticCompletion`, the field `K` is separable over `k(ζ)`. -/
theorem isSeparable_of_dense (hD : IsT2Data r k K V) (hL : IsAnalyticCompletion p r V)
    (ζ : Fin (r + 1) → K) (hd : DenseSubfield V.valuation (adjoin k (Set.range ζ)).toSubfield) :
    Algebra.IsSeparable (adjoin k (Set.range ζ)) K := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hD.isFunctionField
  exact isSeparable_adjoin_of_span (k := k) ζ (isPBasisFamily_of_isAnalyticCompletion hD hL ζ hd).2

omit [IsAlgClosed k] [CharP k p] in
/-- **The rational subfield has the full transcendence degree.** Volume 9, Theorem 7.4.9, part 1, of the handbook (Theorem 6.11.8, part 1), the first step. If `K` is algebraic over `k(ζ)` for `r + 1` elements `ζ` and `trdeg_k K = r + 1`, then `ζ` is algebraically independent over `k`. -/
theorem algebraicIndependent_of_isAlgebraic (hD : IsT2Data r k K V) (ζ : Fin (r + 1) → K)
    [Algebra.IsAlgebraic (adjoin k (Set.range ζ)) K] : AlgebraicIndependent k ζ := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ζ)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp inferInstance
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k ζ ?_).1
  rw [hD.trdeg]
  simp

omit [IsAlgClosed k] [CharP k p] in
/-- **The values of `K` up to torsion.** Volume 9, Theorem 7.4.9, part 1, of the handbook (Theorem 6.11.8, part 1), the step on the value group. Let `V` have the rational rank `r`, and let `x_1, ..., x_r` be nonzero with free values. Then for each `b ≠ 0` some power `b ^ n` with `n > 0` has the value of a Laurent monomial in `x`. -/
theorem exists_pow_valuation_eq (hD : IsT2Data r k K V) {x : Fin r → K} (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) {b : K} (hb : b ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Fin r → ℤ, V.valuation (b ^ n) = V.valuation (laurentMonomial x a) := by
  set g : Fin r → Additive V.ValueGroupˣ :=
    fun i => T3InseparableBase.addValue V (Units.mk0 (x i) (hx i))
  have hli : LinearIndependent ℤ g := (T3InseparableBase.hasFreeValues_iff' hx).mp hfree
  set gb := T3InseparableBase.addValue V (Units.mk0 b hb)
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) • gb ∈ Submodule.span ℤ (Set.range g) := by
    by_contra hne
    push Not at hne
    have hli' : LinearIndependent ℤ (Fin.cons gb g : Fin (r + 1) → Additive V.ValueGroupˣ) := by
      refine hli.finCons' gb g fun c y hy h => ?_
      by_contra hc
      rcases lt_or_gt_of_ne hc with hc' | hc'
      · apply hne (-c).toNat (by omega)
        have h1 : ((-c).toNat : ℤ) = -c := Int.toNat_of_nonneg (by omega)
        rw [h1, neg_smul, eq_neg_of_add_eq_zero_left h, neg_neg]
        exact hy
      · apply hne c.toNat (by omega)
        rw [Int.toNat_of_nonneg hc'.le, eq_neg_of_add_eq_zero_left h]
        exact neg_mem hy
    have hc := hli'.cardinal_lift_le_rank
    rw [Cardinal.mk_fin, Cardinal.lift_natCast, ← rationalRank_eq_rank_int, hD.rationalRank_eq,
      Cardinal.lift_natCast] at hc
    have h2 : r + 1 ≤ r := by exact_mod_cast hc
    omega
  obtain ⟨n, hn, hmem⟩ := hex
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  refine ⟨n, hn, a, ?_⟩
  have h1 : ∑ i, a i • g i =
      T3InseparableBase.addValue V (∏ i, Units.mk0 (x i) (hx i) ^ a i) := by
    simp [g, T3InseparableBase.addValue, map_prod, ofMul_prod]
  have h2 : (n : ℤ) • gb = T3InseparableBase.addValue V (Units.mk0 b hb ^ (n : ℤ)) := by
    rw [T3InseparableBase.addValue_zpow]
  rw [h1, h2] at ha
  have h3 := congrArg (fun z => ((Additive.toMul z : V.ValueGroupˣ) : V.ValueGroup)) ha
  rw [laurentMonomial_eq_units hx]
  simpa [T3InseparableBase.addValue] using h3.symm

/-- **A dense rational subfield gives HR.** Volume 9, Theorem 7.4.2, part 2, of the handbook (Theorem 6.11.2, part 2). Let `(K, V)` be in the setting of Target T3 with `[K̂ : K̂^p] = p ^ (r + 1)`. Let `x_1, ..., x_r ∈ K` be nonzero with values that are linearly independent, let `t ∈ K`, and let `E = k(x, t)` be dense in `K`. Then `(t, x)` is a `p`-basis of `K`, `K` is separable over `E`, and HR(`K`) holds with `x` and `t`. -/
theorem hasRationalHenselianSubfield_of_dense [IsAlgClosed Ω] (hS : IsT2Setting r k K Ω V W)
    (hL : IsAnalyticCompletion p r V) {x : Fin r → K} {t : K} (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x)
    (hd : DenseSubfield V.valuation (adjoin k (insert t (Set.range x))).toSubfield) :
    HasRationalHenselianSubfield r k K V W := by
  have hrange : Set.range (Fin.cons t x : Fin (r + 1) → K) = insert t (Set.range x) :=
    Fin.range_cons t x
  have hsep : Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K :=
    hrange ▸ isSeparable_of_dense hS.data hL _ (hrange ▸ hd)
  refine ⟨x, t, hx, hfree, ?_⟩
  rintro _ ⟨a, rfl⟩
  refine mem_henselization_of_isSeparable W _ (isSeparable_map _ a) fun c hc hc0 => ?_
  obtain ⟨c', hc', rfl⟩ := (IntermediateField.mem_map _).mp hc
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    exact hc0 (map_zero _)
  obtain ⟨e, he, hae⟩ := hd a c' hc'0
  refine ⟨IsScalarTower.toAlgHom k K Ω e, (IntermediateField.mem_map _).mpr ⟨e, he, rfl⟩, ?_⟩
  rw [valuation_lt_iff_of_comap_eq hS.comap_eq, map_sub] at hae
  exact hae

/-- **HR and dense rational subfields.** Volume 9, Theorem 7.4.2, part 3, of the handbook (Theorem 6.11.2, part 3), in the case `d = r + 1`. Let `(K, V)` be in the setting of Target T3 with `[K̂ : K̂^p] = p ^ (r + 1)`. Then HR(`K`) holds if and only if there are nonzero `x_1, ..., x_r ∈ K` with values that are linearly independent and `t ∈ K` such that `k(x, t)` is dense in `K`. -/
theorem hasRationalHenselianSubfield_iff_exists_dense [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
    (hS : IsT2Setting r k K Ω V W) (hL : IsAnalyticCompletion p r V) :
    HasRationalHenselianSubfield r k K V W ↔
      ∃ (x : Fin r → K) (t : K), (∀ i, x i ≠ 0) ∧ HasFreeValues V x ∧
        DenseSubfield V.valuation (adjoin k (insert t (Set.range x))).toSubfield := by
  constructor
  · rintro ⟨x, t, hx, hfree, h⟩
    exact ⟨x, t, hx, hfree, denseSubfield_of_le_henselization hS h⟩
  · rintro ⟨x, t, hx, hfree, hd⟩
    exact hasRationalHenselianSubfield_of_dense hS hL hx hfree hd

end HR

/-! ### Corollary 7.4.7, the last step -/

section Completion

universe u

variable {p r : ℕ} [hp : Fact p.Prime] {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] {W : ValuationSubring Ω}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] {w : Valuation L ℝ≥0}

/-- **A dense rational subfield of the completion gives HR.** Volume 9, Corollary 7.4.7 of the handbook (Corollary 6.11.6), the last step, and Theorem 7.4.2, part 4 (Theorem 6.11.2, part 4), for elements of the completion. Let `(K, V)` be in the setting of Target T3, and let `L` with the valuation `w` be a completion of `K` with `[L : L^p] = p ^ (r + 1)`. Let `ζ = (T, X_1, ..., X_r)` be elements of `L` such that the values of the `X_i` are nonzero and multiplicatively independent and `k(ζ)` is dense in `L`. Then HR(`K`) holds. -/
theorem hasRationalHenselianSubfield_of_dense_completion [IsAlgClosed Ω]
    (hS : IsT2Setting r k K Ω V W) (hequiv : (w.comap (algebraMap K L)).IsEquiv V.valuation)
    (hcomp : IsSequentiallyComplete w) (hK : DenseSubfield w (algebraMap K L).fieldRange)
    (hdeg : IsAnalyticRegime L p r) (ζ : Fin (r + 1) → L) (hζ0 : ∀ i : Fin r, w (ζ i.succ) ≠ 0)
    (hfree : ∀ a : Fin r → ℤ, ∏ i, w (ζ i.succ) ^ a i = 1 → a = 0)
    (hd : DenseSubfield w (adjoin k (Set.range ζ)).toSubfield) :
    HasRationalHenselianSubfield r k K V W := by
  let : Valued L ℝ≥0 := Valued.mk' w
  obtain ⟨a, ha0, ha1⟩ := exists_valuation_lt_one hS.data.ringKrullDim_eq
  have hwa : w (algebraMap K L a) < 1 := (Valuation.isEquiv_iff_val_lt_one.mp hequiv).mpr ha1
  have : (Valued.v : Valuation L ℝ≥0).IsNontrivial :=
    ⟨⟨algebraMap K L a, (map_ne_zero w).mpr ((map_ne_zero _).mpr ha0), hwa.ne⟩⟩
  have := completeSpace_of_isSequentiallyComplete (L := L) hcomp
  have : ExpChar k p := ExpChar.prime hp.out
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hdeg' : finrank (pthPowers L p) L = p ^ Fintype.card (Fin (r + 1)) := by
    rw [Fintype.card_fin]
    exact hdeg
  obtain ⟨ζ', hζ'R, hval, hd', -⟩ := exists_dense_algEquiv (K := L) k hd hdeg' hK
  choose η hη using fun i => hζ'R i
  have hηζ : (algebraMap K L ∘ η) = ζ' := funext hη
  set x : Fin r → K := Fin.tail η
  have hmap : (adjoin k (Set.range ζ')).toSubfield ≤
      (adjoin k (Set.range η)).toSubfield.map (algebraMap K L) := by
    have h := IntermediateField.adjoin_map k (Set.range η) (IsScalarTower.toAlgHom k K L)
    rw [← Set.range_comp] at h
    have hfun : (⇑(IsScalarTower.toAlgHom k K L) ∘ η) = ζ' := hηζ
    rw [hfun] at h
    rw [← h]
    rintro _ ⟨e, he, rfl⟩
    exact ⟨e, he, rfl⟩
  have hdK : DenseSubfield V.valuation (adjoin k (Set.range η)).toSubfield :=
    denseSubfield_of_map (algebraMap K L) hequiv (denseSubfield_mono hd' hmap)
  have hrange : Set.range η = insert (η 0) (Set.range x) := by
    rw [← Fin.range_cons, Fin.cons_self_tail]
  have hxv : ∀ i, w (algebraMap K L (x i)) = w (ζ i.succ) := fun i => by
    show w (algebraMap K L (η i.succ)) = _
    rw [hη]
    exact hval i.succ
  refine hasRationalHenselianSubfield_of_dense hS ⟨L, inferInstance, inferInstance, w, hequiv,
    hcomp, hK, hdeg⟩ (x := x) (t := η 0) (fun i h => hζ0 i ?_) (fun c hc => hfree c ?_)
    (hrange ▸ hdK)
  · rw [← hxv, h, map_zero, map_zero]
  · have h1 : (w.comap (algebraMap K L)) (laurentMonomial x c) = 1 :=
      (Valuation.isEquiv_iff_val_eq_one.mp hequiv).mpr hc
    rw [Valuation.comap_apply, laurentMonomial, map_prod, map_prod] at h1
    simpa only [map_zpow₀, hxv] using h1

/-- **The completion decides HR.** Volume 9, Theorem 7.4.9, part 1, of the handbook (Theorem 6.11.8, part 1). Let `(K, V)` be in the setting of Target T3, and let `L` with the valuation `w` be a completion of `K` with `[L : L^p] = p ^ (r + 1)`. Then HR(`K`) holds if and only if `L` is a rational complete field of rational rank `r` over `k`. -/
theorem hasRationalHenselianSubfield_iff_isRationalCompleteField [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K Ω] [IsScalarTower k V K] (hS : IsT2Setting r k K Ω V W)
    (hequiv : (w.comap (algebraMap K L)).IsEquiv V.valuation) (hcomp : IsSequentiallyComplete w)
    (hK : DenseSubfield w (algebraMap K L).fieldRange) (hdeg : IsAnalyticRegime L p r) :
    HasRationalHenselianSubfield r k K V W ↔ IsRationalCompleteField k w r := by
  have hL : IsAnalyticCompletion p r V :=
    ⟨L, inferInstance, inferInstance, w, hequiv, hcomp, hK, hdeg⟩
  have hval1 : ∀ c : K, V.valuation c = 1 ↔ w (algebraMap K L c) = 1 := fun c =>
    (Valuation.isEquiv_iff_val_eq_one.mp hequiv).symm
  constructor
  · rintro ⟨x, t, hx, hfree, h⟩
    set ζ : Fin (r + 1) → K := Fin.cons t x with hζ
    have hrange : Set.range ζ = insert t (Set.range x) := Fin.range_cons t x
    have hdK : DenseSubfield V.valuation (adjoin k (Set.range ζ)).toSubfield :=
      hrange ▸ denseSubfield_of_le_henselization hS h
    have hdL := denseSubfield_adjoin_comp hequiv hK ζ hdK
    have := isSeparable_of_dense hS.data hL ζ hdK
    have hind : AlgebraicIndependent k ζ := algebraicIndependent_of_isAlgebraic hS.data ζ
    have hxs : ∀ i : Fin r, (algebraMap K L ∘ ζ) i.succ = algebraMap K L (x i) := fun i => by
      simp [hζ]
    refine ⟨?_, ?_, hcomp, ?_, algebraMap K L ∘ ζ, ⟨le_top, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro c hc
      rw [IsScalarTower.algebraMap_apply k K L]
      refine (hval1 _).mp ?_
      rw [IsScalarTower.algebraMap_apply k V K]
      exact (ValuationSubring.valuation_eq_one_iff V _).mp ((isUnit_iff_ne_zero.mpr hc).map _)
    · obtain ⟨a, ha0, ha1⟩ := exists_valuation_lt_one hS.data.ringKrullDim_eq
      have hwa : w (algebraMap K L a) < 1 :=
        (Valuation.isEquiv_iff_val_lt_one.mp hequiv).mpr ha1
      exact ⟨algebraMap K L a, (map_ne_zero w).mpr ((map_ne_zero _).mpr ha0), hwa.ne⟩
    · intro y hy
      obtain ⟨_, ⟨a, rfl⟩, hya⟩ := hK y 1 one_ne_zero
      rw [map_one] at hya
      have hwa : w (algebraMap K L a) = 1 := by
        rw [← hy]
        refine Valuation.map_eq_of_sub_lt w ?_
        rw [Valuation.map_sub_swap, hy]
        exact hya
      have haV : a ∈ V := (ValuationSubring.valuation_le_one_iff V a).mp ((hval1 a).mpr hwa).le
      obtain ⟨c, hc⟩ := hS.data.residue_surjective (IsLocalRing.residue V ⟨a, haV⟩)
      refine ⟨c, ?_⟩
      have hmem : (⟨a, haV⟩ : V) - algebraMap k V c ∈ IsLocalRing.maximalIdeal V := by
        rw [← Ideal.Quotient.eq]
        exact hc.symm
      have hlt := (ValuationSubring.valuation_lt_one_iff V _).mp hmem
      have hlt' : w (algebraMap K L (a - algebraMap k K c)) < 1 := by
        refine (Valuation.isEquiv_iff_val_lt_one.mp hequiv).mpr ?_
        rw [IsScalarTower.algebraMap_apply k V K]
        exact hlt
      have hsplit : y - algebraMap k L c =
          (y - algebraMap K L a) + algebraMap K L (a - algebraMap k K c) := by
        rw [map_sub, ← IsScalarTower.algebraMap_apply]
        ring
      rw [hsplit]
      exact Valuation.map_add_lt w hya hlt'
    · exact hind.map' (f := IsScalarTower.toAlgHom k K L) (algebraMap K L).injective
    · intro i
      rw [hxs]
      exact (map_ne_zero w).mpr ((map_ne_zero _).mpr (hx i))
    · intro a ha
      refine hfree a ((hval1 _).mpr ?_)
      simp only [hxs] at ha
      simpa only [laurentMonomial, map_prod, map_zpow₀] using ha
    · intro z y hy
      obtain ⟨c, hc, hzc⟩ := hdL z.1 y.1 fun h => hy (Subtype.ext h)
      exact ⟨⟨c, trivial⟩, hc, hzc⟩
    · intro y hy
      obtain ⟨_, ⟨b, rfl⟩, hyb⟩ := hK y y hy
      have hb : w (algebraMap K L b) = w y := by
        refine Valuation.map_eq_of_sub_lt w ?_
        rw [Valuation.map_sub_swap]
        exact hyb
      have hb0 : b ≠ 0 := by
        rintro rfl
        rw [map_zero, map_zero, eq_comm, Valuation.zero_iff] at hb
        exact hy hb
      obtain ⟨n, hn, a, ha⟩ := exists_pow_valuation_eq hS.data hx hfree hb0
      refine ⟨n, hn, a, ?_⟩
      have h1 := hequiv.eq_iff.mpr ha
      simp only [Valuation.comap_apply, map_pow, laurentMonomial, map_prod, map_zpow₀] at h1
      simp only [hxs, ← hb]
      exact h1
  · rintro ⟨-, -, -, -, ζ, ⟨-, -, hζ0, hfree, hdense⟩, -⟩
    refine hasRationalHenselianSubfield_of_dense_completion hS hequiv hcomp hK hdeg ζ hζ0 hfree
      fun z y hy => ?_
    obtain ⟨c, hc, hzc⟩ := hdense ⟨z, trivial⟩ ⟨y, trivial⟩ fun h => hy (congrArg Subtype.val h)
    exact ⟨c.1, hc, hzc⟩

end Completion

/-! ### Theorem 7.4.9, part 2 -/

section Transport

variable {k L L' : Type*} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L']
  {w : Valuation L ℝ≥0} {w' : Valuation L' ℝ≥0}

/-- **Density in the whole field.** A subfield `E` is dense in `F` if and only if its trace on the subfield `⊤` is dense in `⊤`. -/
theorem denseSubfield_comap_top_iff {F : Type*} [Field F] {v : Valuation F ℝ≥0} {E : Subfield F} :
    DenseSubfield (v.comap (⊤ : Subfield F).subtype) (E.comap (⊤ : Subfield F).subtype) ↔
      DenseSubfield v E := by
  constructor
  · intro h z y hy
    obtain ⟨c, hc, hzc⟩ := h ⟨z, trivial⟩ ⟨y, trivial⟩ fun h => hy (congrArg Subtype.val h)
    exact ⟨c.1, hc, hzc⟩
  · intro h z y hy
    obtain ⟨c, hc, hzc⟩ := h z.1 y.1 fun h => hy (Subtype.ext h)
    exact ⟨⟨c, trivial⟩, hc, hzc⟩

/-- **Powers commute.** For `t ∈ ℝ≥0`, a real `c` and an integer `a`, `(t ^ c) ^ a = (t ^ a) ^ c`. -/
theorem rpow_zpow_comm (t : ℝ≥0) (c : ℝ) (a : ℤ) : (t ^ c) ^ a = (t ^ a) ^ c := by
  rw [← NNReal.rpow_intCast, ← NNReal.rpow_intCast t a, ← NNReal.rpow_mul, ← NNReal.rpow_mul,
    mul_comm]

/-- **A rational complete field is invariant under isomorphism.** Volume 9, the remark after Definition 7.4.8 of the handbook (Definition 6.11.7). Let `σ : L → L'` be an isomorphism of fields over `k` with `w' ∘ σ = w ^ c` for a real `c > 0`. If `L` with `w` is a rational complete field of rational rank `m`, then so is `L'` with `w'`, with the rational coordinate system `σ ∘ ζ`. -/
theorem isRationalCompleteField_of_algEquiv (σ : L ≃ₐ[k] L') {c : ℝ} (hc : 0 < c)
    (hσ : ∀ x, w' (σ x) = w x ^ c) {m : ℕ} (h : IsRationalCompleteField k w m) :
    IsRationalCompleteField k w' m := by
  obtain ⟨htriv, ⟨x₀, hx₀, hx₁⟩, hcomp, hres, ζ, ⟨-, hind, hζ0, hfree, hdense⟩, hval⟩ := h
  have hσ' : ∀ y, w' y = w (σ.symm y) ^ c := fun y => by
    rw [← hσ, AlgEquiv.apply_symm_apply]
  have hlt : ∀ a b : ℝ≥0, a ^ c < b ^ c ↔ a < b := fun a b => NNReal.rpow_lt_rpow_iff hc
  have heq : ∀ a b : ℝ≥0, a ^ c = b ^ c ↔ a = b := fun a b =>
    (NNReal.rpow_left_injective hc.ne').eq_iff
  have hc0 : ∀ a : ℝ≥0, a ^ c = 0 ↔ a = 0 := fun a =>
    ⟨fun h => (heq a 0).mp (h.trans (NNReal.zero_rpow hc.ne').symm), fun h => by
      rw [h, NNReal.zero_rpow hc.ne']⟩
  have hc1 : ∀ a : ℝ≥0, a ^ c = 1 ↔ a = 1 := fun a =>
    ⟨fun h => (heq a 1).mp (h.trans (NNReal.one_rpow c).symm), fun h => by
      rw [h, NNReal.one_rpow]⟩
  rw [denseSubfield_comap_top_iff] at hdense
  refine ⟨fun a ha => ?_, ⟨σ x₀, ?_, ?_⟩, ?_, fun y hy => ?_, σ ∘ ζ, ⟨le_top, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← AlgEquiv.commutes σ, hσ, htriv a ha, NNReal.one_rpow]
  · rw [hσ, Ne, hc0]
    exact hx₀
  · rw [hσ, Ne, hc1]
    exact hx₁
  · intro a ha
    obtain ⟨x, hx⟩ := hcomp (σ.symm ∘ a) fun ε hε => by
      obtain ⟨N, hN⟩ := ha (ε ^ c) (NNReal.rpow_pos hε)
      refine ⟨N, fun i j hi hj => ?_⟩
      have h1 := hN i j hi hj
      rw [hσ', map_sub, hlt] at h1
      exact h1
    refine ⟨σ x, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hx (ε ^ c⁻¹) (NNReal.rpow_pos hε)
    refine ⟨N, fun i hi => ?_⟩
    have h1 := (hlt _ _).mpr (hN i hi)
    rw [NNReal.rpow_inv_rpow hc.ne'] at h1
    rw [hσ', map_sub, AlgEquiv.symm_apply_apply]
    exact h1
  · rw [hσ', hc1] at hy
    obtain ⟨a, ha⟩ := hres _ hy
    refine ⟨a, ?_⟩
    rw [hσ', map_sub, AlgEquiv.commutes, ← NNReal.one_rpow c, hlt]
    exact ha
  · exact hind.map' (f := σ.toAlgHom) σ.injective
  · intro i
    rw [Function.comp_apply, hσ, Ne, hc0]
    exact hζ0 i
  · intro a ha
    refine hfree a ?_
    simp only [Function.comp_apply, hσ, rpow_zpow_comm, NNReal.finsetProd_rpow] at ha
    exact (hc1 _).mp ha
  · rw [denseSubfield_comap_top_iff]
    intro z y hy
    obtain ⟨e, he, hze⟩ := hdense (σ.symm z) (σ.symm y) ((map_ne_zero σ.symm).mpr hy)
    refine ⟨σ e, ?_, ?_⟩
    · have h1 : σ.toAlgHom e ∈ (adjoin k (Set.range ζ)).map σ.toAlgHom := ⟨e, he, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at h1
      exact h1
    · rw [hσ', hσ' y, map_sub, AlgEquiv.symm_apply_apply, hlt]
      exact hze
  · intro y hy
    obtain ⟨n, hn, a, ha⟩ := hval (σ.symm y) ((map_ne_zero σ.symm).mpr hy)
    refine ⟨n, hn, a, ?_⟩
    simp only [Function.comp_apply, hσ, hσ' y, rpow_zpow_comm, NNReal.finsetProd_rpow]
    rw [← zpow_natCast, rpow_zpow_comm, zpow_natCast, ha]

end Transport

section Iso

universe u

variable {p r : ℕ} [hp : Fact p.Prime] {k K Ω K' Ω' : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] {W : ValuationSubring Ω}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] {w : Valuation L ℝ≥0}
  [Field K'] [Algebra k K'] [Field Ω'] [Algebra K' Ω'] [Algebra k Ω'] [IsScalarTower k K' Ω']
  {V' : ValuationSubring K'} [Algebra k V'] {W' : ValuationSubring Ω'}
  {L' : Type u} [Field L'] [Algebra K' L'] [Algebra k L'] [IsScalarTower k K' L']
  {w' : Valuation L' ℝ≥0}

/-- **HR depends only on the completion.** Volume 9, Theorem 7.4.9, part 2, of the handbook (Theorem 6.11.8, part 2). Let `(K, V)` and `(K', V')` be in the setting of Target T3 with the same `r`, and let `L` and `L'` be their completions, with `[L : L^p] = p ^ (r + 1)` and `[L' : L'^p] = p ^ (r + 1)`. Let `σ : L → L'` be an isomorphism of fields over `k` with `w' ∘ σ = w ^ c` for a real `c > 0`. Then HR(`K`) holds if and only if HR(`K'`) holds. -/
theorem hasRationalHenselianSubfield_iff_of_algEquiv [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
    [IsScalarTower k V K] [IsAlgClosed Ω'] [Algebra.IsAlgebraic K' Ω'] [IsScalarTower k V' K'] (hS : IsT2Setting r k K Ω V W)
    (hequiv : (w.comap (algebraMap K L)).IsEquiv V.valuation) (hcomp : IsSequentiallyComplete w)
    (hK : DenseSubfield w (algebraMap K L).fieldRange) (hdeg : IsAnalyticRegime L p r)
    (hS' : IsT2Setting r k K' Ω' V' W')
    (hequiv' : (w'.comap (algebraMap K' L')).IsEquiv V'.valuation)
    (hcomp' : IsSequentiallyComplete w') (hK' : DenseSubfield w' (algebraMap K' L').fieldRange)
    (hdeg' : IsAnalyticRegime L' p r) (σ : L ≃ₐ[k] L') {c : ℝ} (hc : 0 < c)
    (hσ : ∀ x, w' (σ x) = w x ^ c) :
    HasRationalHenselianSubfield r k K V W ↔ HasRationalHenselianSubfield r k K' V' W' := by
  rw [hasRationalHenselianSubfield_iff_isRationalCompleteField hS hequiv hcomp hK hdeg,
    hasRationalHenselianSubfield_iff_isRationalCompleteField hS' hequiv' hcomp' hK' hdeg']
  refine ⟨isRationalCompleteField_of_algEquiv σ hc hσ,
    isRationalCompleteField_of_algEquiv σ.symm (inv_pos.mpr hc) fun y => ?_⟩
  rw [← NNReal.rpow_rpow_inv hc.ne' (w (σ.symm y)), ← hσ, AlgEquiv.apply_symm_apply]

end Iso

end T3RationalDense

end Singularity
