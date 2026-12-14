/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The conjugation theorem

Appendix A.4.8 of Volume 10 of the handbook [EP, Theorem 3.2.15]. Let `L / K` be a normal algebraic extension. Any two valuation rings `W₁` and `W₂` of `L` with the same restriction to `K` are conjugate: there is `g ∈ Aut(L / K)` with `W₂ = g⁻¹(W₁)`. The book cites it without proof.

## Main results

* `Charts.exists_algEquiv_eq_comap`: the conjugation theorem.
* `Charts.Conjugation.exists_eq_comap_of_isGalois`: the conjugation theorem for a Galois extension.
* `Charts.Conjugation.le_of_forall_mem_nonunits`: a valuation ring of an algebraic extension is determined by its restriction `O` to the base and by its maximal ideal on the ring `B` of elements that lie in every valuation ring over `O`.

## The proof

Let `O` be the common restriction to `K`, and `B` the ring of elements of `L` that lie in every valuation ring of `L` whose restriction to `K` contains `O`. An element `x` of a valuation ring `W` over `O` is a quotient `c / b` with `b, c ∈ B` and `b` a unit of `W`: scale a polynomial `∑ aᵢ Xⁱ` with root `x` so that all `aᵢ ∈ O` and some `aᵢ` is a unit, let `j` be the largest index with `aⱼ` a unit, and take `b = ∑_{i ≥ j} aᵢ x^{i-j}` and `c = x b`. Both are polynomials over `O` in `x` and, by the equation, in `x⁻¹`, so they lie in every valuation ring over `O`, and `b ≡ aⱼ` modulo the maximal ideal of `W`. So two valuation rings over `O` with the same maximal ideal on `B` are equal.

For a Galois extension the group `Gal(L / K)` is profinite and acts continuously on `B`, with the discrete topology. Its fixed points lie in `K`, so the two prime ideals of `B` cut out by `W₁` and `W₂` have the same restriction to the fixed points, and the profinite form of the transitivity of the Galois action on primes, `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`, makes them conjugate. For a normal extension, apply this to the separable closure `Kₛ` of `K` in `L`, lift the automorphism of `Kₛ` to `L`, and use that `L / Kₛ` is purely inseparable: a valuation ring of `L` is determined by its restriction to `Kₛ`, since a power `x^{q^n}` of each `x ∈ L` lies in `Kₛ`.
-/

open scoped Pointwise

namespace Singularity

namespace Charts

namespace Conjugation

section Center

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- The elements of `M` that lie in every valuation ring of `M` whose restriction to `K` contains `O`. -/
def center (M : Type*) [Field M] [Algebra K M] (O : ValuationSubring K) : Subring M :=
  ⨅ V : {V : ValuationSubring M // O ≤ V.comap (algebraMap K M)}, V.1.toSubring

theorem mem_center {O : ValuationSubring K} {x : M} :
    x ∈ center M O ↔ ∀ V : ValuationSubring M, O ≤ V.comap (algebraMap K M) → x ∈ V := by
  simp [center, Subring.mem_iInf]

/-- An element lies in the nonunits of `V.comap f` exactly when its image lies in the nonunits of `V`. -/
theorem mem_nonunits_comap {K M : Type*} [Field K] [Field M] (V : ValuationSubring M) (f : K →+* M)
    {x : K} : x ∈ (V.comap f).nonunits ↔ f x ∈ V.nonunits := by
  simp only [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀,
    map_eq_zero]

/-- An element `x` of a valuation ring `V` of an algebraic extension `M / K` with restriction `O` is a quotient `c / b` with `b, c` in the center ring of `O` and `b` a unit of `V`. -/
theorem exists_mul_eq [Algebra.IsAlgebraic K M] {V : ValuationSubring M} {O : ValuationSubring K}
    (hV : V.comap (algebraMap K M) = O) {x : M} (hx : x ∈ V) :
    ∃ b ∈ center M O, ∃ c ∈ center M O, b ∉ V.nonunits ∧ x * b = c := by
  rcases eq_or_ne x 0 with rfl | hx0
  · refine ⟨1, one_mem _, 0, zero_mem _, ?_, by simp⟩
    simp [ValuationSubring.mem_nonunits_iff_or]
  obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  obtain ⟨m, hm, hmax⟩ := p.support.exists_max_image (fun i ↦ O.valuation (p.coeff i))
    (Polynomial.nonempty_support_iff.2 hp0)
  have hpm : p.coeff m ≠ 0 := Polynomial.mem_support_iff.1 hm
  set q := Polynomial.C (p.coeff m)⁻¹ * p with hq
  have hqx : Polynomial.aeval x q = 0 := by simp [hq, hpx]
  have hqO : ∀ i, O.valuation (q.coeff i) ≤ 1 := by
    intro i
    rw [hq, Polynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hi : i ∈ p.support
    · rw [inv_mul_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hpm)), mul_one]
      exact hmax i hi
    · rw [Polynomial.notMem_support_iff.1 hi]
      simp
  have hqm : O.valuation (q.coeff m) = 1 := by
    rw [hq, Polynomial.coeff_C_mul, inv_mul_cancel₀ hpm, map_one]
  set n := q.natDegree
  have hmn : m ≤ n := Polynomial.le_natDegree_of_ne_zero fun h0 ↦ by simp [h0] at hqm
  set S := (Finset.range (n + 1)).filter fun i ↦ O.valuation (q.coeff i) = 1
  obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image id
    ⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hmn), hqm⟩⟩
  obtain ⟨hjn, hj1⟩ := Finset.mem_filter.1 hjS
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hjn)
  have hlt : ∀ i, j < i → O.valuation (q.coeff i) < 1 := by
    intro i hi
    refine lt_of_le_of_ne (hqO i) fun h1 ↦ ?_
    by_cases hin : i ≤ n
    · exact absurd (hjmax i (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hin), h1⟩))
        (not_le.2 hi)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hin), map_zero] at h1
      exact zero_ne_one h1
  set a : ℕ → M := fun i ↦ algebraMap K M (q.coeff i) with ha
  set b := ∑ i ∈ Finset.Ico j (n + 1), a i * x ^ (i - j) with hb
  -- the equation `∑_{i < j} aᵢ xⁱ + x^j b = 0`
  have hrel : ∑ i ∈ Finset.range j, a i * x ^ i + x ^ j * b = 0 := by
    rw [hb, Finset.mul_sum, ← hqx, Polynomial.aeval_eq_sum_range,
      ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hjn)]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Algebra.smul_def, mul_left_comm, ← pow_add,
        Nat.add_sub_cancel' (Finset.mem_Ico.1 hi).1]
  have hxj : x ^ j ≠ 0 := pow_ne_zero _ hx0
  have hb' : b = -∑ i ∈ Finset.range j, a i * x⁻¹ ^ (j - i) := by
    refine mul_left_cancel₀ hxj ?_
    have h1 : x ^ j * b = -∑ i ∈ Finset.range j, a i * x ^ i :=
      eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact hrel)
    rw [h1, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := (Finset.mem_range.1 hi).le
    have hu : x ^ (j - i) * x⁻¹ ^ (j - i) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    calc a i * x ^ i = a i * x ^ i * (x ^ (j - i) * x⁻¹ ^ (j - i)) := by rw [hu, mul_one]
      _ = x ^ j * (a i * x⁻¹ ^ (j - i)) := by
        rw [show x ^ j = x ^ i * x ^ (j - i) by rw [← pow_add, Nat.add_sub_cancel' hij]]
        ring
  have hc' : x * b = -∑ i ∈ Finset.range j, a i * x⁻¹ ^ (j - i - 1) := by
    rw [hb', mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij := Finset.mem_range.1 hi
    obtain ⟨d, hd⟩ : ∃ d, j - i = d + 1 := ⟨j - i - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel, pow_succ]
    have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    linear_combination (a i * x⁻¹ ^ d) * hxx
  have haO : ∀ i, q.coeff i ∈ O := fun i ↦ O.mem_of_valuation_le_one _ (hqO i)
  have haV : ∀ V' : ValuationSubring M, O ≤ V'.comap (algebraMap K M) → ∀ i, a i ∈ V' :=
    fun V' hV' i ↦ hV' (haO i)
  refine ⟨b, ?_, x * b, ?_, ?_, rfl⟩
  · refine mem_center.2 fun V' hV' ↦ ?_
    rcases V'.mem_or_inv_mem x with hx' | hx'
    · exact sum_mem fun i _ ↦ mul_mem (haV V' hV' i) (pow_mem hx' _)
    · rw [hb']
      exact neg_mem (sum_mem fun i _ ↦ mul_mem (haV V' hV' i) (pow_mem hx' _))
  · refine mem_center.2 fun V' hV' ↦ ?_
    rcases V'.mem_or_inv_mem x with hx' | hx'
    · exact mul_mem hx' (sum_mem fun i _ ↦ mul_mem (haV V' hV' i) (pow_mem hx' _))
    · rw [hc']
      exact neg_mem (sum_mem fun i _ ↦ mul_mem (haV V' hV' i) (pow_mem hx' _))
  · -- `b = aⱼ + r` with `r` in the maximal ideal of `V` and `aⱼ` a unit
    have hnu : ∀ i, j < i → a i ∈ V.nonunits := fun i hi ↦ by
      rw [ha, ← mem_nonunits_comap, hV, ValuationSubring.mem_nonunits_iff]
      exact hlt i hi
    have hr : ∑ i ∈ Finset.Ico (j + 1) (n + 1), a i * x ^ (i - j) ∈ V.nonunits := by
      refine sum_mem fun i hi ↦ ?_
      rw [ValuationSubring.mem_nonunits_iff, map_mul]
      exact mul_lt_one_of_lt_of_le ((ValuationSubring.mem_nonunits_iff _).1
        (hnu i (Finset.mem_Ico.1 hi).1)) ((V.valuation_le_one_iff _).2 (pow_mem hx _))
    have haj : a j ∉ V.nonunits := by
      rw [ha, ← mem_nonunits_comap, hV, ValuationSubring.mem_nonunits_iff, hj1]
      exact lt_irrefl 1
    intro hbn
    rw [hb, Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hjn), Nat.sub_self, pow_zero,
      mul_one] at hbn
    exact haj (by simpa using sub_mem hbn hr)

/-- Let `M / K` be algebraic, `O` a valuation ring of `K`, `V` a valuation ring of `M` with restriction `O`, and `W` a valuation ring of `M` whose restriction contains `O`. If every element of the center ring of `O` in the maximal ideal of `W` is in the maximal ideal of `V`, then `V ⊆ W`. -/
theorem le_of_forall_mem_nonunits [Algebra.IsAlgebraic K M] {V W : ValuationSubring M}
    {O : ValuationSubring K} (hV : V.comap (algebraMap K M) = O)
    (hW : O ≤ W.comap (algebraMap K M))
    (h : ∀ b ∈ center M O, b ∈ W.nonunits → b ∈ V.nonunits) : V ≤ W := by
  intro x hx
  obtain ⟨b, hb, c, hc, hbV, hxb⟩ := exists_mul_eq hV hx
  have hbW : b ∉ W.nonunits := fun hbW ↦ hbV (h b hb hbW)
  rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hbW
  have : x = c * b⁻¹ := by rw [← hxb, mul_inv_cancel_right₀ hbW.1]
  rw [this]
  exact mul_mem (mem_center.1 hc W hW) hbW.2

end Center

section Galois

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

theorem comap_comap_algEquiv (V : ValuationSubring M) (g : M ≃ₐ[K] M) :
    (V.comap (g : M →+* M)).comap (algebraMap K M) = V.comap (algebraMap K M) := by
  rw [ValuationSubring.comap_comap]
  congr 1
  exact RingHom.ext fun a ↦ g.commutes a

instance (O : ValuationSubring K) : IsInvariantSubring (M ≃ₐ[K] M) (center M O) where
  smul_mem g x hx := by
    rw [mem_center] at hx ⊢
    intro V hV
    exact hx (V.comap (g : M →+* M)) (by rwa [comap_comap_algEquiv])

/-- **The conjugation theorem for a Galois extension.** Two valuation rings of a Galois extension `M / K` with the same restriction to `K` are conjugate under `Gal(M / K)`. -/
theorem exists_eq_comap_of_isGalois [IsGalois K M] (V₁ V₂ : ValuationSubring M)
    (h : V₁.comap (algebraMap K M) = V₂.comap (algebraMap K M)) :
    ∃ g : M ≃ₐ[K] M, V₂ = V₁.comap (g : M →+* M) := by
  set O := V₁.comap (algebraMap K M) with hO
  let B := center M O
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (M ≃ₐ[K] M) B := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    have := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := K) (b : M))
    refine Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin K {(b : M)}).fixingSubgroup) ?_
      (IntermediateField.fixingSubgroup_isOpen _)
    intro g hg
    rw [MulAction.mem_stabilizer_iff]
    exact Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _
      (IntermediateField.mem_adjoin_simple_self K _))
  let A := FixedPoints.subalgebra ℤ B (M ≃ₐ[K] M)
  have : Algebra.IsInvariant A B (M ≃ₐ[K] M) := ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
  have hB : ∀ {V : ValuationSubring M}, V.comap (algebraMap K M) = O → B ≤ V.toSubring :=
    fun hV _ hx ↦ mem_center.1 hx _ hV.ge
  let P₁ : Ideal B := (IsLocalRing.maximalIdeal V₁).comap (Subring.inclusion (hB rfl))
  let P₂ : Ideal B := (IsLocalRing.maximalIdeal V₂).comap (Subring.inclusion (hB h.symm))
  have hP₁ : ∀ b : B, b ∈ P₁ ↔ (b : M) ∈ V₁.nonunits := fun b ↦ by
    rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
    exact ⟨fun hb ↦ ⟨_, hb⟩, fun ⟨_, hb⟩ ↦ hb⟩
  have hP₂ : ∀ b : B, b ∈ P₂ ↔ (b : M) ∈ V₂.nonunits := fun b ↦ by
    rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
    exact ⟨fun hb ↦ ⟨_, hb⟩, fun ⟨_, hb⟩ ↦ hb⟩
  have : P₁.IsPrime := Ideal.IsPrime.comap _
  have : P₂.IsPrime := Ideal.IsPrime.comap _
  have hunder : P₁.under A = P₂.under A := by
    ext a
    change algebraMap A B a ∈ P₁ ↔ algebraMap A B a ∈ P₂
    rw [hP₁, hP₂]
    obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed ((a : B) : M)).2
      fun g ↦ congrArg Subtype.val (a.2 g)
    change ((a : B) : M) ∈ V₁.nonunits ↔ ((a : B) : M) ∈ V₂.nonunits
    rw [← hk, ← mem_nonunits_comap, ← mem_nonunits_comap, ← hO, h]
  obtain ⟨g, hg⟩ :=
    Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := M ≃ₐ[K] M) P₁ P₂ hunder
  set W := V₁.comap ((g⁻¹ : M ≃ₐ[K] M) : M →+* M) with hW
  have hWO : W.comap (algebraMap K M) = O := comap_comap_algEquiv V₁ g⁻¹
  have key : ∀ b ∈ B, b ∈ V₂.nonunits ↔ b ∈ W.nonunits := fun b hb ↦ by
    rw [hW, mem_nonunits_comap]
    change b ∈ V₂.nonunits ↔ ((g⁻¹ • (⟨b, hb⟩ : B) : B) : M) ∈ V₁.nonunits
    rw [← hP₁, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      ← hg, hP₂]
  exact ⟨g⁻¹, le_antisymm (le_of_forall_mem_nonunits h.symm hWO.ge fun b hb ↦ (key b hb).2)
    (le_of_forall_mem_nonunits hWO h.le fun b hb ↦ (key b hb).1)⟩

end Galois

/-- Over a purely inseparable extension `E / F`, a valuation ring of `E` is determined by its restriction to `F`. -/
theorem eq_of_comap_eq_of_isPurelyInseparable {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsPurelyInseparable F E] {W W' : ValuationSubring E}
    (h : W.comap (algebraMap F E) = W'.comap (algebraMap F E)) : W = W' := by
  ext x
  obtain ⟨q, _⟩ := ExpChar.exists F
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem F q x
  have hn : q ^ n ≠ 0 := pow_ne_zero _ (expChar_pos F q).ne'
  have key : ∀ U : ValuationSubring E, x ∈ U ↔ algebraMap F E y ∈ U := fun U ↦ by
    rw [← U.valuation_le_one_iff, ← U.valuation_le_one_iff, hy, map_pow, pow_le_one_iff hn]
  rw [key W, key W']
  exact SetLike.ext_iff.1 h y

end Conjugation

/-- **The conjugation theorem**, Appendix A.4.8 of Volume 10 of the handbook [EP, Theorem 3.2.15]. Let `L / K` be a normal algebraic extension. Any two valuation rings `W₁` and `W₂` of `L` with the same restriction to `K` are conjugate: there is `g ∈ Aut(L / K)` with `W₂ = g⁻¹(W₁)`, that is, `w₂ = w₁ ∘ g` for the valuations.

The separable closure `Kₛ` of `K` in `L` is Galois over `K`, so the restrictions of `W₁` and `W₂` to `Kₛ` are conjugate by some `σ ∈ Gal(Kₛ / K)` (`Conjugation.exists_eq_comap_of_isGalois`). Lift `σ` to `g ∈ Aut(L / K)`. Then `W₂` and `g⁻¹(W₁)` have the same restriction to `Kₛ`, and `L / Kₛ` is purely inseparable, so they are equal (`Conjugation.eq_of_comap_eq_of_isPurelyInseparable`). -/
theorem exists_algEquiv_eq_comap (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    (W₁ W₂ : ValuationSubring L)
    (h : W₁.comap (algebraMap K L) = W₂.comap (algebraMap K L)) :
    ∃ g : L ≃ₐ[K] L, W₂ = W₁.comap (g : L →+* L) := by
  let Ks := separableClosure K L
  have hc : ∀ W : ValuationSubring L,
      (W.comap (algebraMap Ks L)).comap (algebraMap K Ks) = W.comap (algebraMap K L) :=
    fun W ↦ by rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  obtain ⟨σ, hσ⟩ := Conjugation.exists_eq_comap_of_isGalois (K := K)
    (W₁.comap (algebraMap Ks L)) (W₂.comap (algebraMap Ks L)) (by rw [hc, hc, h])
  refine ⟨σ.liftNormal L, Conjugation.eq_of_comap_eq_of_isPurelyInseparable (F := Ks) ?_⟩
  rw [hσ, ValuationSubring.comap_comap, ValuationSubring.comap_comap]
  congr 1
  exact RingHom.ext fun x ↦ (σ.liftNormal_commutes L x).symm

end Charts

end Singularity
