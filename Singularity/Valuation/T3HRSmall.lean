/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalDense
import Singularity.Valuation.T3CaseDAtMostM
import Singularity.Valuation.T3CompletionPBasis
import Singularity.Valuation.T1ResidueField
import Singularity.Valuation.ExtensionComparable
import Singularity.Valuation.T1PBasisExists

/-!
# Target T3: HR in the case `d ≤ r`

This file is a part of the proof of Target T3 (issue #673, box B6). It proves the named statement `Singularity.T3Assembly.HRSmall` from fact (F6) of Section 7.2 of Volume 9 of the handbook. The statement `HRSmall p r` says: in the setting of Target T3, if the `p`-degree of the completion of `K` is not `p ^ (r + 1)`, then HR(`K`) holds. The file connects the setting of `HRSmall` (a valuation subring `V` of `K` and an extension `W` to an algebraic closure `Ω`) with the setting of Theorem 7.3.12 (a valued field with values in `ℝ≥0` in a complete algebraically closed field `Ω'`).

## Main definitions

* `Singularity.T3HRSmall.CompletionIsAlgClosed`: fact (F6) of Section 7.2, the part on completions. The completion of an algebraically closed valued field of rank one is algebraically closed. This is the only named hypothesis of the file.

## Main results

* `Singularity.T3HRSmall.exists_valuation_nnreal`: a valuation with an archimedean value group has an equivalent valuation with values in `ℝ≥0`.
* `Singularity.T3HRSmall.mulArchimedean_of_comap_eq` and `Singularity.T3HRSmall.isNontrivial_of_comap_eq`: the extension `W` of `V` to `Ω` has rank one.
* `Singularity.T3HRSmall.exists_valuation_sub_coe_lt`: the field is dense in its completion.
* `Singularity.T3HRSmall.linearIndependent_logValue_iff`: free values are values with logarithms that are linearly independent over `ℚ`.
* `Singularity.T3HRSmall.exists_hasFreeValues` and `Singularity.T3HRSmall.not_hasFreeValues_succ`: the rational rank `r` gives `r` free values and no `r + 1` free values.
* `Singularity.T3HRSmall.le_of_not_isAnalyticCompletion`: `d ≤ r` from `¬ IsAnalyticCompletion p r V`.
* `Singularity.T3HRSmall.hasRationalHenselianSubfield_of_not_isAnalyticCompletion`: HR(`K`) in the case `d ≤ r` (Theorem 7.3.12, which is Theorem 6.8.3, with Lemma 7.2.3).
* `Singularity.T3HRSmall.hrSmall`: the named statement `HRSmall p r` from (F6).

## The proof

1. **The valuation with values in `ℝ≥0`.** The valuation subring `V` has dimension 1, so the value group of `W` is archimedean (`Singularity.exists_valuation_pow_lt_of_comap_eq`), and the valuation of `W` is not trivial. The library gives an order embedding of the value group into `ℝ≥0` (`Valuation.nonempty_rankOne_iff_mulArchimedean`). So there is `w : Ω → ℝ≥0` with `w x < w y` if and only if `W(x) < W(y)`. Its restriction to `K` is equivalent to `V`.
2. **The field `Ω'`.** Let `Ω'` be the completion of `Ω` for `w`. It is complete, it is algebraically closed by (F6), and `Ω` is dense in `Ω'`. Each value of `Ω` has a power that is a value of `K` (`Singularity.exists_pow_valuation_eq_algebraMap`), and the residue field of `Ω` is `k` (`Singularity.ResidueSurjective.of_isAlgebraic`). These properties go from `Ω` to `Ω'` by density. So `Ω'` has the value group `ℚΓ` and the residue field `k`.
3. **The rank.** The values of `x_1, ..., x_n` are free if and only if the logarithms of the values are linearly independent over `ℚ`. The rational rank of `V` is `r`, so there are `r` such elements and no `r + 1`.
4. **The bound `d ≤ r`.** Lemma 7.2.3 (`Singularity.T3CompletionDegree.exists_pDegree_completion_eq_pow`) gives `d ≤ r + 1` with `[K̂ : K̂^p] = p ^ d`. If `d = r + 1`, then the completion of `K` is a witness of `IsAnalyticCompletion p r V`.
5. **Theorem 7.3.12.** `Singularity.T3CaseDAtMostM.caseDAtMostM` gives `x` and `t` such that `(x, t)` is a `p`-basis of `K`, and the coordinates of HR. The field `K` is finite and separable over `k(x, t)` (`Singularity.T1PBasisExists.isSeparable_adjoin_of_isPBasis`), so it has a primitive element `a`. The field `k` is infinite, so some `λ ∈ k` is not in the finite exceptional set, and `t' = a + λ t` is good: `K` is separable over `E = k(x, t')`, and `E` is dense in `K` inside `Ω'`.
6. **The transport to `Ω`.** The density of `E` in `K` is a statement on elements of `K`, so it goes from `Ω'` back to `Ω`, where `w` and `W` have the same order. The separability and the density give `K ⊆ E^h` in `Ω` (`Singularity.T4HenselianRational.mem_henselization_of_isSeparable`). This is HR(`K`).

## The scope

* Fact (F6) of Section 7.2 is a quoted result [Kuh-book]. It enters as the named hypothesis `CompletionIsAlgClosed`. The other parts of (F6), the value group and the residue field of an algebraic closure, are proved here for the field `Ω'`.
* The wild condition of `HRSmall` is used only to show that `p` is a prime (`Singularity.T3Assembly.prime_of_wild`).
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 7.2: the Setting, fact (F6) and Lemma 7.2.3 (Lemma 6.1.3).
* The handbook, Volume 9, Section 7.3: Theorem 7.3.12 (Theorem 6.8.3).
* The handbook, Volume 9, Chapter 6: Lemma 6.1.3 and Theorem 6.8.3.
-/

open scoped NNReal

open IntermediateField Module Singularity.Algebra

namespace Singularity

namespace T3HRSmall

open T1DescentAssembly T2Assembly T3Assembly T3PBasisChoice T3CompletionDegree T3DenseGenerator
  T3ActionClosure T4HenselianRational

universe u

/-! ### Valuations with values in `ℝ≥0` -/

section RankOne

variable {R : Type*} [Ring R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **A rank one valuation with values in `ℝ≥0`.** If the value group of `v` is archimedean and `v` is not trivial, then there is a valuation `w` with values in `ℝ≥0` such that `w x < w y` if and only if `v x < v y`. The map is an order embedding of the value group of `v` into `ℝ≥0` (`Valuation.nonempty_rankOne_iff_mulArchimedean`). -/
theorem exists_valuation_nnreal [MulArchimedean Γ₀] (v : Valuation R Γ₀) [v.IsNontrivial] :
    ∃ w : Valuation R ℝ≥0, ∀ x y : R, w x < w y ↔ v x < v y := by
  have : MulArchimedean v.ValueGroup₀ :=
    MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  obtain ⟨h⟩ := Valuation.nonempty_rankOne_iff_mulArchimedean.2 this
  let f : v.ValueGroup₀ →*₀o ℝ≥0 :=
    { Valuation.RankOne.hom v with monotone' := (Valuation.RankOne.strictMono v).monotone }
  refine ⟨v.restrict.map f, fun x y => ?_⟩
  change Valuation.RankOne.hom v (v.restrict x) < Valuation.RankOne.hom v (v.restrict y) ↔ _
  rw [(Valuation.RankOne.strictMono v).lt_iff_lt, Valuation.restrict_lt_iff]

variable {Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₁] {w : Valuation R Γ₁}
  {v : Valuation R Γ₀}

/-- Two valuations with the same strict order have the same order. -/
theorem le_iff_of_lt_iff (h : ∀ x y : R, w x < w y ↔ v x < v y) (x y : R) :
    w x ≤ w y ↔ v x ≤ v y := by
  rw [← not_lt, ← not_lt, h]

/-- Two valuations with the same strict order have the same equalities. -/
theorem eq_iff_of_lt_iff (h : ∀ x y : R, w x < w y ↔ v x < v y) (x y : R) :
    w x = w y ↔ v x = v y := by
  rw [le_antisymm_iff, le_antisymm_iff, le_iff_of_lt_iff h, le_iff_of_lt_iff h]

/-- Two valuations with the same strict order are equivalent. -/
theorem isEquiv_of_lt_iff (h : ∀ x y : R, w x < w y ↔ v x < v y) : w.IsEquiv v :=
  le_iff_of_lt_iff h

end RankOne

/-! ### The extension `W` has rank one -/

section Archimedean

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {V : ValuationSubring K}
  {W : ValuationSubring Ω}

/-- **The value group of `W` is archimedean.** Let `Ω/K` be algebraic, and let `W ∩ K = V` with `V` of dimension 1. Then the value group of `W` is archimedean. The proof is the proof of `Singularity.T5Bridge.mulArchimedean_valueGroup`, with `Singularity.exists_valuation_pow_lt_of_comap_eq` in place of the lemma for `V`. -/
theorem mulArchimedean_of_comap_eq [Algebra.IsAlgebraic K Ω] (hW : W.comap (algebraMap K Ω) = V)
    (hV : ringKrullDim V = 1) : MulArchimedean W.ValueGroup := by
  refine ⟨fun γ g hg => ?_⟩
  obtain ⟨a, rfl⟩ := W.valuation_surjective γ
  obtain ⟨b, rfl⟩ := W.valuation_surjective g
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by simp⟩
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hg
  have hb' : W.valuation b⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hg
  obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_comap_eq hW hV hb' (inv_ne_zero ha)
  refine ⟨n, ?_⟩
  rw [map_inv₀, map_inv₀, inv_pow] at hn
  have ha0 : 0 < W.valuation a := zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 ha)
  have hbn : 0 < W.valuation b ^ n := pow_pos (zero_lt_one.trans hg) n
  exact ((inv_lt_inv₀ hbn ha0).1 hn).le

/-- **The valuation of `W` is not trivial.** If `W ∩ K = V` and `V` has dimension 1, then some element of `K` has a value in `Ω` that is not `0` and not `1`. -/
theorem isNontrivial_of_comap_eq (hW : W.comap (algebraMap K Ω) = V) (hV : ringKrullDim V = 1) :
    W.valuation.IsNontrivial := by
  obtain ⟨a, ha0, ha1⟩ := T3RationalDense.exists_valuation_lt_one hV
  have h1 : W.valuation (algebraMap K Ω a) < 1 := by
    have h := (valuation_lt_iff_of_comap_eq hW a 1).1 (by rwa [map_one])
    rwa [map_one, map_one] at h
  exact ⟨⟨algebraMap K Ω a,
    (map_ne_zero _).2 ((map_ne_zero_iff _ (algebraMap K Ω).injective).2 ha0), h1.ne⟩⟩

end Archimedean

/-! ### The completion -/

section Completion

variable {L : Type*} [Field L] [Valued L ℝ≥0] [(Valued.v : Valuation L ℝ≥0).IsNontrivial]

/-- **The field is dense in its completion.** For each `y` in the completion of `L` and each `γ > 0` there is `z ∈ L` with `v (y - z) < γ`. -/
theorem exists_valuation_sub_coe_lt (y : UniformSpace.Completion L) {γ : ℝ≥0} (hγ : 0 < γ) :
    ∃ z : L, Valued.v (y - z) < γ := by
  let := rankOne (Valued.v : Valuation (UniformSpace.Completion L) ℝ≥0)
  let := Valued.toNormedField (UniformSpace.Completion L) ℝ≥0
  obtain ⟨z, hz⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt y
    (show (0 : ℝ) < γ by exact_mod_cast hγ)
  rw [dist_eq_norm, norm_eq] at hz
  exact ⟨z, by exact_mod_cast hz⟩

/-- **A point near `y` has the value of `y`.** If `y ≠ 0` is in the completion of `L`, then some `z ∈ L` has the value of `y`, and `v (y - z) < v y`. -/
theorem exists_coe_valuation_eq {y : UniformSpace.Completion L} {γ : ℝ≥0}
    (hy : Valued.v y = γ) (hγ : 0 < γ) :
    ∃ z : L, Valued.v (y - z) < γ ∧ Valued.v z = γ := by
  obtain ⟨z, hz⟩ := exists_valuation_sub_coe_lt y hγ
  refine ⟨z, hz, ?_⟩
  rw [← Valued.valuedCompletion_apply, ← hy]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [Valuation.map_sub_swap, hy]
  exact hz

/-- **The field is a dense subfield of its completion.** -/
theorem denseSubfield_completion :
    DenseSubfield (Valued.v : Valuation (UniformSpace.Completion L) ℝ≥0)
      (UniformSpace.Completion.coeRingHom : L →+* UniformSpace.Completion L).fieldRange := by
  intro z y hy
  obtain ⟨c, hc⟩ := exists_valuation_sub_coe_lt z
    (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy))
  exact ⟨c, ⟨c, rfl⟩, hc⟩

end Completion

/-- **Fact (F6), the part on completions** (Volume 9, Section 7.2 of the handbook, fact (F6), quoted from [Kuh-book], F.-V. Kuhlmann, Valuation Theory, book in preparation). "If a valued field of rank one is algebraically closed, then so is its completion." Here a valued field of rank one is a field `L` with a valuation with values in `ℝ≥0` that is not trivial, and the completion is `UniformSpace.Completion L` with the valuation `Valued.valuedCompletion`. The library proves this only in characteristic 0 (`IsAlgClosed.of_denseRange`), so it is a named hypothesis here. `Singularity.T3CompletionAlgClosed.completionIsAlgClosed_holds` proves it in each characteristic (Proposition 7.3.18). -/
def CompletionIsAlgClosed : Prop :=
  ∀ (L : Type u) [Field L] [IsAlgClosed L] [Valued L ℝ≥0],
    (Valued.v : Valuation L ℝ≥0).IsNontrivial → IsAlgClosed (UniformSpace.Completion L)

/-! ### Free values and logarithms -/

section Free

variable {K : Type*} [Field K] {V : ValuationSubring K} [Valued K ℝ≥0]

/-- **Free values and the logarithms of the values.** Let the valuation of `K` with values in `ℝ≥0` have the order of `V`. For nonzero `z_1, ..., z_n`, the logarithms of the values are linearly independent over `ℚ` if and only if the values are free for `V`. -/
theorem linearIndependent_logValue_iff
    (hV : ∀ x y : K, Valued.v x < Valued.v y ↔ V.valuation x < V.valuation y) {n : ℕ}
    {z : Fin n → K} (hz : ∀ i, z i ≠ 0) :
    LinearIndependent ℚ (fun i => logValue (z i)) ↔ HasFreeValues V z := by
  have hpos : ∀ i, (0 : ℝ) < ((Valued.v (z i) : ℝ≥0) : ℝ) := fun i =>
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hz i)))
  have key : ∀ a : Fin n → ℤ, ∑ i, a i • logValue (z i) =
      Real.log ((Valued.v (laurentMonomial z a) : ℝ≥0) : ℝ) := fun a => by
    have hne : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ((Valued.v (z i ^ a i) : ℝ≥0) : ℝ) ≠ 0 := fun i _ => by
      rw [map_zpow₀, NNReal.coe_zpow]
      exact (zpow_pos (hpos i) _).ne'
    rw [laurentMonomial, map_prod, NNReal.coe_prod, Real.log_prod hne]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zpow₀, NNReal.coe_zpow, Real.log_zpow, zsmul_eq_mul, logValue]
  have hval : ∀ a : Fin n → ℤ,
      Valued.v (laurentMonomial z a) = 1 ↔ V.valuation (laurentMonomial z a) = 1 := fun a => by
    have h := eq_iff_of_lt_iff hV (laurentMonomial z a) 1
    rwa [map_one, map_one] at h
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  constructor
  · intro h a ha
    funext i
    refine h a ?_ i
    rw [key, (hval a).2 ha, NNReal.coe_one, Real.log_one]
  · intro h a ha
    rw [key] at ha
    have hlm : laurentMonomial z a ≠ 0 := laurentMonomial_ne_zero hz a
    have h1 : ((Valued.v (laurentMonomial z a) : ℝ≥0) : ℝ) = 1 :=
      Real.eq_one_of_pos_of_log_eq_zero
        (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hlm))) ha
    have h2 : Valued.v (laurentMonomial z a) = 1 := by exact_mod_cast h1
    exact congrFun (h a ((hval a).1 h2))

/-- **Linearly independent logarithms come from nonzero elements.** -/
theorem ne_zero_of_linearIndependent_logValue {n : ℕ} {z : Fin n → K}
    (h : LinearIndependent ℚ (fun i => logValue (z i))) (i : Fin n) : z i ≠ 0 := by
  intro hi
  apply h.ne_zero i
  change logValue (z i) = 0
  rw [hi]
  simp [logValue]

variable {r : ℕ}

/-- **`r` free values.** If the rational rank of `V` is `r`, then there are nonzero `e_1, ..., e_r ∈ K` with free values. -/
theorem exists_hasFreeValues (hr : rationalRank V = r) :
    ∃ e : Fin r → K, (∀ i, e i ≠ 0) ∧ HasFreeValues V e := by
  rw [rationalRank_eq_rank_int] at hr
  obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_rank hr.ge
  choose u hu using fun i => T3InseparableBase.addValue_surjective (V := V) (g i)
  refine ⟨fun i => (u i : K), fun i => (u i).ne_zero, ?_⟩
  rw [T3InseparableBase.hasFreeValues_iff' (fun i => (u i).ne_zero)]
  have hfun : (fun i => T3InseparableBase.addValue V (Units.mk0 ((u i : K)) (u i).ne_zero)) = g :=
    funext fun i => by rw [Units.mk0_val, hu]
  rw [hfun]
  exact hg

/-- **No `r + 1` free values.** If the rational rank of `V` is `r`, then no `r + 1` nonzero elements of `K` have free values. -/
theorem not_hasFreeValues_succ (hr : rationalRank V = r) (e : Fin (r + 1) → K)
    (he : ∀ i, e i ≠ 0) : ¬ HasFreeValues V e := by
  intro h
  have hc := ((T3InseparableBase.hasFreeValues_iff' he).1 h).cardinal_lift_le_rank
  rw [Cardinal.mk_fin, Cardinal.lift_natCast, ← rationalRank_eq_rank_int, hr,
    Cardinal.lift_natCast] at hc
  have h2 : r + 1 ≤ r := by exact_mod_cast hc
  omega

end Free

/-! ### The bound `d ≤ r` -/

section Bound

variable {p r : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] {V : ValuationSubring K}
  [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CharP K p]

/-- **The bound `d ≤ r`** (Volume 9, Lemma 7.2.3 of the handbook, which is Lemma 6.1.3). Let the valuation of `K` with values in `ℝ≥0` have the order of `V`, and let `[K : K^p] = p ^ (r + 1)`. If `IsAnalyticCompletion p r V` is false, then `[K̂ : K̂^p] = p ^ d` with `d ≤ r`. If `d = r + 1`, then the completion `K̂` is a witness of `IsAnalyticCompletion p r V`. -/
theorem le_of_not_isAnalyticCompletion
    (hV : ∀ x y : K, Valued.v x < Valued.v y ↔ V.valuation x < V.valuation y)
    (hm : IsAnalyticRegime K p r) (hnot : ¬ IsAnalyticCompletion p r V) :
    ∃ d ≤ r, pDegree (UniformSpace.Completion K) p = p ^ d := by
  obtain ⟨d, hd, hdeg, -⟩ := exists_pDegree_completion_eq_pow hm
  refine ⟨d, ?_, hdeg⟩
  by_contra hdr
  have hd' : d = r + 1 := by omega
  apply hnot
  letI : Algebra K (UniformSpace.Completion K) :=
    (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K).toAlgebra
  refine ⟨UniformSpace.Completion K, inferInstance, inferInstance, Valued.v, fun a b => ?_,
    T3CompletionEmbedding.isSequentiallyComplete_of_completeSpace, denseSubfield_completion, ?_⟩
  · change Valued.v (a : UniformSpace.Completion K) ≤ Valued.v (b : UniformSpace.Completion K) ↔ _
    rw [Valued.valuedCompletion_apply, Valued.valuedCompletion_apply]
    exact le_iff_of_lt_iff hV a b
  · change pDegree (UniformSpace.Completion K) p = p ^ (r + 1)
    rw [hdeg, hd']

end Bound

/-! ### HR in the case `d ≤ r` -/

section HR

variable {p r : ℕ} [hp : Fact p.Prime] {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V]
  [IsScalarTower k V K] {W : ValuationSubring Ω}

/-- **The residue field of `V` is `k`, in the form of `ResidueSurjective`.** For each `a ∈ K` with `v(a) ≤ 1` there is `c ∈ k` with `v(a - c) < 1`. -/
theorem residueSurjective_of_isT2Data (hD : IsT2Data r k K V) :
    ResidueSurjective V.valuation (algebraMap k K) := by
  intro a ha
  have haV : a ∈ V := (ValuationSubring.valuation_le_one_iff V a).mp ha
  obtain ⟨c, hc⟩ := hD.residue_surjective (IsLocalRing.residue V ⟨a, haV⟩)
  refine ⟨c, ?_⟩
  have hmem : (⟨a, haV⟩ : V) - algebraMap k V c ∈ IsLocalRing.maximalIdeal V := by
    rw [← Ideal.Quotient.eq]
    exact hc.symm
  have hlt := (ValuationSubring.valuation_lt_one_iff V _).mp hmem
  rw [IsScalarTower.algebraMap_apply k V K]
  exact hlt

omit [IsAlgClosed k] [CharP k p] in
/-- The elements of `k` other than `0` have the value `1` for `V`. -/
theorem valuation_algebraMap_eq_one {c : k} (hc : c ≠ 0) : V.valuation (algebraMap k K c) = 1 := by
  rw [IsScalarTower.algebraMap_apply k V K]
  exact (ValuationSubring.valuation_eq_one_iff V _).mp ((isUnit_iff_ne_zero.mpr hc).map _)

/-- **HR in the case `d ≤ r`** (Volume 9, Theorem 7.3.12 of the handbook, which is Theorem 6.8.3, with Lemma 7.2.3 and fact (F6) of Section 7.2). In the setting of Target T3, let the `p`-degree of the completion of `K` not be `p ^ (r + 1)`. Then HR(`K`) holds. The proof is in the module docstring. -/
theorem hasRationalHenselianSubfield_of_not_isAnalyticCompletion
    (hF6 : CompletionIsAlgClosed.{u}) (hS : IsT2Setting r k K Ω V W)
    (hnot : ¬ IsAnalyticCompletion p r V) : HasRationalHenselianSubfield r k K V W := by
  classical
  have hD := hS.data
  -- Step 1: a valuation `w` of `Ω` with values in `ℝ≥0` and the order of `W`.
  have : MulArchimedean W.ValueGroup := mulArchimedean_of_comap_eq hS.comap_eq hD.ringKrullDim_eq
  have : W.valuation.IsNontrivial := isNontrivial_of_comap_eq hS.comap_eq hD.ringKrullDim_eq
  obtain ⟨wΩ, hwΩ⟩ := exists_valuation_nnreal W.valuation
  set wK : Valuation K ℝ≥0 := wΩ.comap (algebraMap K Ω) with hwK
  have hwKV : ∀ a b : K, wK a < wK b ↔ V.valuation a < V.valuation b := fun a b => by
    rw [Valuation.comap_apply, Valuation.comap_apply, hwΩ,
      valuation_lt_iff_of_comap_eq hS.comap_eq]
  letI : Valued K ℝ≥0 := Valued.mk' wK
  letI : Valued Ω ℝ≥0 := Valued.mk' wΩ
  obtain ⟨a₀, ha₀, ha₀1⟩ := T3RationalDense.exists_valuation_lt_one hD.ringKrullDim_eq
  have hwa₀ : wK a₀ < 1 := by
    have h := (hwKV a₀ 1).2 (by rwa [map_one])
    rwa [map_one] at h
  have : (Valued.v : Valuation K ℝ≥0).IsNontrivial := ⟨⟨a₀, (map_ne_zero wK).2 ha₀, hwa₀.ne⟩⟩
  have : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial :=
    ⟨⟨algebraMap K Ω a₀, (map_ne_zero wK).2 ha₀, hwa₀.ne⟩⟩
  have hk : ∀ c : k, c ≠ 0 → wK (algebraMap k K c) = 1 := fun c hc => by
    have h := (eq_iff_of_lt_iff hwKV (algebraMap k K c) 1).2
      (by rw [valuation_algebraMap_eq_one hc, map_one])
    rwa [map_one] at h
  -- The characteristic and the finiteness.
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hD.isFunctionField
  have hm : IsAnalyticRegime K p r := T3RationalDense.finrank_pthPowers (k := k) hD.trdeg
  -- Step 2: the field `Ω'`.
  have : IsAlgClosed (UniformSpace.Completion Ω) := hF6 Ω inferInstance
  have : UniformContinuousConstSMul K Ω := ⟨fun c => by
    have h : (fun y : Ω => c • y) = fun y : Ω => algebraMap K Ω c • y :=
      funext fun y => (Algebra.smul_def c y).trans (smul_eq_mul _ _).symm
    rw [h]
    exact uniformContinuous_const_smul _⟩
  have : UniformContinuousConstSMul k Ω := ⟨fun c => by
    have h : (fun y : Ω => c • y) = fun y : Ω => algebraMap k Ω c • y :=
      funext fun y => (Algebra.smul_def c y).trans (smul_eq_mul _ _).symm
    rw [h]
    exact uniformContinuous_const_smul _⟩
  have hv : ∀ y : K, Valued.v (algebraMap K (UniformSpace.Completion Ω) y) = Valued.v y :=
    fun y => Valued.valuedCompletion_apply (algebraMap K Ω y)
  have hres : ResidueSurjective wΩ ((algebraMap K Ω).comp (algebraMap k K)) :=
    ResidueSurjective.of_isAlgebraic (v := wK) (w := wΩ) (fun _ => rfl) hk
      ((residueSurjective_of_isT2Data hD).of_isEquiv
        (fun a b => (le_iff_of_lt_iff hwKV a b).symm))
  have hΩval : ∀ y : UniformSpace.Completion Ω, y ≠ 0 →
      ∃ n : ℕ, 0 < n ∧ ∃ z : K, Valued.v y ^ n = Valued.v z := by
    intro y hy
    obtain ⟨z, -, hzy⟩ := exists_coe_valuation_eq (y := y) rfl
      (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy))
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [map_zero] at hzy
      exact ((Valuation.ne_zero_iff _).2 hy) hzy.symm
    obtain ⟨n, hn, c, hc⟩ :=
      exists_pow_valuation_eq_algebraMap (w := wΩ) hz0 (Algebra.IsAlgebraic.isAlgebraic (R := K) z)
    refine ⟨n, hn, c, ?_⟩
    rw [← hzy, ← map_pow]
    exact hc
  have hΩres : ∀ y : UniformSpace.Completion Ω, Valued.v y = 1 →
      ∃ c : k, Valued.v (y - algebraMap k (UniformSpace.Completion Ω) c) < 1 := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := exists_coe_valuation_eq hy zero_lt_one
    obtain ⟨c, hc⟩ := hres z hzy.le
    refine ⟨c, ?_⟩
    have h2 : Valued.v ((z : UniformSpace.Completion Ω) -
        algebraMap k (UniformSpace.Completion Ω) c) < 1 := by
      change Valued.v ((z : UniformSpace.Completion Ω) -
        ((algebraMap k Ω c : Ω) : UniformSpace.Completion Ω)) < 1
      rw [← UniformSpace.Completion.coe_sub, Valued.valuedCompletion_apply]
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply] at hc
      exact hc
    have hsplit : y - algebraMap k (UniformSpace.Completion Ω) c =
        (y - z) + ((z : UniformSpace.Completion Ω) - algebraMap k (UniformSpace.Completion Ω) c) := by
      ring
    rw [hsplit]
    exact Valuation.map_add_lt _ hz h2
  -- Step 3: the rank.
  have hrk : ∃ e : Fin r → K, (∀ i, e i ≠ 0) ∧ LinearIndependent ℚ fun i => logValue (e i) := by
    obtain ⟨e, he0, hfree⟩ := exists_hasFreeValues hD.rationalRank_eq
    exact ⟨e, he0, (linearIndependent_logValue_iff hwKV he0).2 hfree⟩
  have hrank : ∀ e : Fin (r + 1) → K, ¬ LinearIndependent ℚ fun i => logValue (e i) :=
    fun e he => not_hasFreeValues_succ hD.rationalRank_eq e
      (ne_zero_of_linearIndependent_logValue he)
      ((linearIndependent_logValue_iff hwKV (ne_zero_of_linearIndependent_logValue he)).1 he)
  -- Step 4: the bound `d ≤ r`.
  obtain ⟨d, hdr, hdeg⟩ := le_of_not_isAnalyticCompletion hwKV hm hnot
  -- Step 5: Theorem 7.3.12.
  have hkp : ∀ c : k, ∃ c' : k, c' ^ p = c := fun c => IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  have htrdeg : Algebra.trdeg k K ≤ r + 1 := by
    rw [hD.trdeg]
    norm_num
  obtain ⟨x, hli, -, ⟨t, ht, hpb⟩, -, hHR⟩ :=
    T3CaseDAtMostM.caseDAtMostM (k := k) (F := K) (Ω := UniformSpace.Completion Ω) hkp hv hk
      hD.isFunctionField htrdeg hm hdeg hdr hrk hrank hΩval hΩres
  set B : Finset K := insert t (Finset.univ.image x) with hB
  have : Algebra.IsSeparable (adjoin k (B : Set K)) K :=
    T1PBasisExists.isSeparable_adjoin_of_isPBasis hpb
  have : FiniteDimensional (adjoin k (B : Set K)) K := by
    obtain ⟨S, hS'⟩ := hD.isFunctionField
    have htop : adjoin (adjoin k (B : Set K)) (S : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro a _
      have ha : a ∈ adjoin k (S : Set K) := hS' ▸ IntermediateField.mem_top
      exact (adjoin_le_iff.2 (subset_adjoin (adjoin k (B : Set K)) (S : Set K)) :
        adjoin k (S : Set K) ≤ (adjoin (adjoin k (B : Set K)) (S : Set K)).restrictScalars k) ha
    have : FiniteDimensional (adjoin k (B : Set K)) (adjoin (adjoin k (B : Set K)) (S : Set K)) :=
      finiteDimensional_adjoin fun a _ => (Algebra.IsSeparable.isSeparable _ a).isIntegral
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (adjoin k (B : Set K)) K
  have hgen : adjoin k (insert α (insert t ((Finset.univ.image x : Finset K) : Set K))) = ⊤ := by
    rw [← Finset.coe_insert, ← hB, ← Set.union_singleton, ← IntermediateField.adjoin_adjoin_left,
      hα, IntermediateField.restrictScalars_top]
  obtain ⟨Λ, hΛ, hΛl⟩ := hHR t α ht hpb hgen
  obtain ⟨l, hl⟩ := hΛ.infinite_compl.nonempty
  obtain ⟨-, hsep', happrox, -⟩ := hΛl l hl
  set t' := α + algebraMap k K l * t with ht'
  have hset : ((insert t' (Finset.univ.image x) : Finset K) : Set K) = insert t' (Set.range x) := by
    rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hset] at hsep' happrox
  -- Step 6: the transport to `Ω`.
  have hx0 := ne_zero_of_linearIndependent_logValue hli
  refine ⟨x, t', hx0, (linearIndependent_logValue_iff hwKV hx0).1 hli, ?_⟩
  rintro _ ⟨y, rfl⟩
  refine mem_henselization_of_isSeparable W _ (T3RationalDense.isSeparable_map _ y)
    fun c hc hc0 => ?_
  obtain ⟨c', hc', rfl⟩ := (IntermediateField.mem_map _).mp hc
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    exact hc0 (map_zero _)
  have hpos : 0 < Valued.v (algebraMap K (UniformSpace.Completion Ω) c') := by
    rw [hv]
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc'0)
  obtain ⟨y₀, hy₀, hlt⟩ := happrox y _ hpos
  obtain ⟨e, he, rfl⟩ := Subfield.mem_map.1 hy₀
  refine ⟨IsScalarTower.toAlgHom k K Ω e, (IntermediateField.mem_map _).mpr ⟨e, he, rfl⟩, ?_⟩
  rw [← map_sub, hv, hv] at hlt
  have h := (hwKV _ _).1 hlt
  rw [valuation_lt_iff_of_comap_eq hS.comap_eq, map_sub] at h
  exact h

end HR

/-- **The named statement `HRSmall` from (F6)** (Volume 9, Theorem 7.3.12 of the handbook, which is Theorem 6.8.3, with Lemma 7.2.3). Fact (F6) of Section 7.2, in the form `CompletionIsAlgClosed`, gives `Singularity.T3Assembly.HRSmall p r` for each `p` and `r`. The wild condition gives that `p` is a prime (`Singularity.T3Assembly.prime_of_wild`), and `hasRationalHenselianSubfield_of_not_isAnalyticCompletion` gives HR(`K`). -/
theorem hrSmall {p r : ℕ} (hF6 : CompletionIsAlgClosed.{u}) : HRSmall.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS hwild hnot
  have : Fact p.Prime := ⟨prime_of_wild k V hS.data.rationalRank_eq hwild⟩
  exact hasRationalHenselianSubfield_of_not_isAnalyticCompletion hF6 hS hnot

end T3HRSmall

end Singularity
