/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GluingRegular
import Singularity.Algebra.T6DimensionFormula
import Singularity.Valuation.T6Coarsening

/-!
# The gluing lemma with the valuation and the blowup chart

This file is part of the Lean work on Target T6 (milestone S15, issue #687). It proves box B4 of the proof tree: Lemma 3.43.5 of Volume 9 of the handbook, the gluing lemma. Box B5 (Proposition 3.43.8) uses it in Step (iii) of its proof. Steps 2 to 4 of the lemma are pure commutative algebra, and they are `Singularity.Algebra.isRegularLocalRing_of_gluing_span`. This file adds Steps 1 and 5, the valuation, and the blowup chart.

Let `K/k` be a function field, and let `V ⊆ V₁` be valuation rings of `K`. So `V₁` is a coarsening of `V`. Let `A ⊆ V` be an affine model of `K/k`, and let `𝔭 = 𝔪_V ∩ A` and `q = 𝔪_{V₁} ∩ A` be the centers. Then `q ⊆ 𝔭`. The local ring `R = A_𝔭` is the ring of the handbook, and `q R` is its prime `𝔭` of the handbook. Assume that `A_q` is regular and that `R/q R` is regular. The lemma gives an affine model `A' = A[y_1/a, ..., y_r/a]` with `A ⊆ A' ⊆ V` such that the local ring of `A'` at the center of `V` is regular. The local ring of `A'` at the center of `V₁` is `A_q`.

The statement uses `Subalgebra k K` and `Singularity.valuationCenter`, as in `Singularity.HasRegularCenter`. This is the form that Step (iii) of the proof of Proposition 3.43.8 uses: there the model `A_2` and the coarsening `V₁` are given, and the gluing gives the model `A'`.

## Main results

* `Singularity.T6Gluing.exists_mul_mem_span_of_isRegularLocalRing`: the data of the lemma. If `A_q` is regular and `r = ht q`, then there are `y_1, ..., y_r ∈ q` and `a ∉ q` with `a q ⊆ (y_1, ..., y_r)`.
* `Singularity.T6Gluing.valuation_div_lt_one`: Step 1. If `ν₁(y) > 0` and `ν₁(a) = 0`, then `ν(y/a) > 0`.
* `Singularity.T6Gluing.chart`: the chart `A[f_1, ..., f_r]` of a blowup, as a `k`-subalgebra of `K`.
* `Singularity.T6Gluing.isAffineModel_chart`: the chart of an affine model is an affine model.
* `Singularity.T6Gluing.exists_sub_mem_span_chart`: each element of the chart is congruent to an element of `A` modulo `(f_1, ..., f_r)`.
* `Singularity.T6Gluing.bijective_localRingHom_of_forall_exists`: Step 5. If each element of `A'` has the form `c/a^n` with `c ∈ A` and `a ∉ q`, then `A_q → A'_{q'}` is bijective.
* `Singularity.T6Gluing.exists_isRegularLocalRing_of_gluing`: the gluing lemma, Lemma 3.43.5.
* `Singularity.T6Gluing.hasRegularCenter_of_gluing`: the gluing lemma as a regular center for each subset of `A`. This is the form for box B5.

## The proof

The data. The maximal ideal of `A_q` has `r = ht q` generators, because `A_q` is regular. We clear the denominators and get `y_1, ..., y_r ∈ q` whose images generate `q A_q`. For each generator `z_j` of `q` there is `d_j ∉ q` with `d_j z_j ∈ (y_1, ..., y_r)`. Let `a` be the product of the `d_j`.

Step 1. The element `a` is a unit of `V₁`, because `a ∉ q`. So `ν₁(y_i/a) = ν₁(y_i) > 0`. The maximal ideal of `V₁` lies in the maximal ideal of `V`, because `V ⊆ V₁`. So `y_i/a` lies in the maximal ideal of `V`, and the chart `A' = A[y_1/a, ..., y_r/a]` lies in `V`.

Steps 2 to 4. Let `𝔭'` be the center of `V` on `A'`, and let `S = A'_{𝔭'}`. We apply `Singularity.Algebra.isRegularLocalRing_of_gluing_span` to the map `R → S` and the elements `y_i/a` of `S`. We check its hypotheses. If `a z = Σ c_i y_i`, then `z = Σ c_i (y_i/a)`, so `q S ⊆ (y/a)`. The map `R → S/(y/a)` is surjective, because `A' = A + (y/a) A'`. For the dimensions, `dim R/q R + r ≤ ht 𝔭 = dim R` by `Singularity.Algebra.height_add_ringKrullDim_quotient_le`. The rings `A/𝔭` and `A'/𝔭'` are isomorphic, because `A' = A + (y/a) A'` and `(y/a) ⊆ 𝔭'`. So the residue fields at `𝔭` and `𝔭'` have the same transcendence degree over `k`. The rings `A` and `A'` have the same fraction field `K`. The dimension formula D1 (`Singularity.Algebra.height_add_trdeg_residueField`) then gives `ht 𝔭 = ht 𝔭'`, so `dim R = dim S`.

Step 5. Let `q'` be the center of `V₁` on `A'`. Then `q = q' ∩ A`. Each element of `A'` has the form `c/a^n` with `c ∈ A`, and `a ∉ q`. So the map `A_q → A'_{q'}` is injective, because `A'` is a domain, and it is surjective, because `a` is a unit in `A_q`.

## References

* The handbook, Volume 9, Section 3.43: Lemma 3.43.5 and its proof, Steps 1 to 5. Step (iii) of the proof of Proposition 3.43.8.
* The handbook, Volume 9, Section 3.43: Lemma 3.43.2, the dimension formula D1.
-/

open IsLocalRing

namespace Singularity

namespace T6Gluing

/-! ### The parameters of the ring at the center of the coarsening -/

section Parameters

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]

/-- **The parameters `y_i` and the element `a`** (Volume 9, proof of Lemma 3.43.5 of the handbook, before Step 1). Let `A` be a Noetherian domain, and let `q` be a prime of `A` such that `A_q` is a regular local ring. Let `r` be the height of `q`. Then there are `y_1, ..., y_r ∈ q` and `a ∉ q` with `a z ∈ (y_1, ..., y_r)` for each `z ∈ q`. The images of the `y_i` generate the maximal ideal of `A_q`. For each generator `z_j` of `q`, there is `d_j ∉ q` with `d_j z_j ∈ (y_1, ..., y_r)`, and `a` is the product of the `d_j`. -/
theorem exists_mul_mem_span_of_isRegularLocalRing (q : Ideal A) [q.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime q)] :
    ∃ (r : ℕ) (y : Fin r → A) (a : A), (∀ i, y i ∈ q) ∧ a ∉ q ∧
      (∀ z ∈ q, a * z ∈ Ideal.span (Set.range y)) ∧ (r : ℕ∞) = q.height := by
  classical
  set L := Localization.AtPrime q
  obtain ⟨t, htcard, htspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal L).fg_of_isNoetherianRing
  have htspan : Ideal.span (t : Set L) = maximalIdeal L := htspan
  have hfrac : ∀ x : L, ∃ (c : A) (s : q.primeCompl), x * algebraMap A L s = algebraMap A L c :=
    fun x => by
      obtain ⟨⟨c, s⟩, h⟩ := IsLocalization.surj q.primeCompl x
      exact ⟨c, s, h⟩
  choose num den hnd using hfrac
  let e : Fin t.card ≃ t := t.equivFin.symm
  let y : Fin t.card → A := fun i => num (e i)
  have hinj : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L q.primeCompl_le_nonZeroDivisors
  have hmax : Ideal.span (Set.range fun i => algebraMap A L (y i)) = maximalIdeal L := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change algebraMap A L (num (e i)) ∈ maximalIdeal L
      rw [← hnd]
      exact Ideal.mul_mem_right _ _ (htspan ▸ Ideal.subset_span (e i).2)
    · rw [← htspan, Ideal.span_le]
      intro x hx
      have hu : IsUnit (algebraMap A L (den x)) := IsLocalization.map_units L (den x)
      have hx' : x = algebraMap A L (num x) * ↑(hu.unit⁻¹) := by
        rw [← hnd x, mul_assoc, hu.mul_val_inv, mul_one]
      rw [hx']
      refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨e.symm ⟨x, hx⟩, ?_⟩)
      simp [y]
  have hyq : ∀ i, y i ∈ q := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L q (y i)).mp
      (hmax ▸ Ideal.subset_span ⟨i, rfl⟩)
  have hloc : ∀ z ∈ q, ∃ d : A, d ∉ q ∧ d * z ∈ Ideal.span (Set.range y) := by
    intro z hz
    have hz' : algebraMap A L z ∈ (Ideal.span (Set.range y)).map (algebraMap A L) := by
      rw [Ideal.map_span, ← Set.range_comp, Function.comp_def, hmax]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L q z).mpr hz
    obtain ⟨⟨⟨c, hc⟩, ⟨d, hd⟩⟩, h⟩ :=
      (IsLocalization.mem_map_algebraMap_iff q.primeCompl L).mp hz'
    refine ⟨d, hd, ?_⟩
    have h' : d * z = c := hinj (by rw [map_mul, mul_comm]; exact h)
    rw [h']
    exact hc
  choose! d hd using hloc
  obtain ⟨G, hG⟩ := q.fg_of_isNoetherianRing
  have hGq : ∀ z ∈ G, z ∈ q := fun z hz => hG ▸ Ideal.subset_span hz
  set a : A := ∏ z ∈ G, d z
  have ha : a ∈ q.primeCompl := prod_mem fun z hz => (hd z (hGq z hz)).1
  have hGz : ∀ z ∈ G, a * z ∈ Ideal.span (Set.range y) := by
    intro z hz
    change (∏ z ∈ G, d z) * z ∈ _
    rw [← Finset.mul_prod_erase G d hz, mul_comm (d z), mul_assoc]
    exact Ideal.mul_mem_left _ _ (hd z (hGq z hz)).2
  refine ⟨t.card, y, a, hyq, ha, fun z hz => ?_, ?_⟩
  · rw [← hG] at hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hGz x hx
    | zero => simp
    | add x z _ _ hx hz =>
      rw [mul_add]
      exact add_mem hx hz
    | smul c x _ hx =>
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left _ c hx
  · have h1 : ((maximalIdeal L).spanFinrank : WithBot ℕ∞) = ringKrullDim L :=
      IsRegularLocalRing.spanFinrank_maximalIdeal
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q L, ← htcard] at h1
    exact_mod_cast h1

end Parameters

/-! ### Step 1: the new parameters lie in the maximal ideal of `V` -/

section StepOne

variable {K : Type*} [Field K]

/-- **Step 1 of the gluing lemma** (Volume 9, Lemma 3.43.5 of the handbook). Let `V ⊆ V₁` be valuation rings of `K`. Let `y` have `ν₁(y) > 0` and let `a` have `ν₁(a) = 0`. Then `y/a` lies in the maximal ideal of `V₁`, and so in the maximal ideal of `V`. -/
theorem valuation_div_lt_one {V V₁ : ValuationSubring K} (h : V ≤ V₁) {y a : K}
    (hy : V₁.valuation y < 1) (ha : V₁.valuation a = 1) : V.valuation (y / a) < 1 := by
  have h1 : V₁.valuation (y / a) < 1 := by
    rw [map_div₀, ha, div_one]
    exact hy
  exact (ValuationSubring.mem_nonunits_iff (A := V)).mp
    ((ValuationSubring.nonunits_le_nonunits.mpr h)
      ((ValuationSubring.mem_nonunits_iff (A := V₁)).mpr h1))

end StepOne

/-! ### The blowup chart -/

section Chart

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The chart `A[f_1, ..., f_r]` of a blowup: the `k`-subalgebra of `K` generated by `A` and the elements `f_i`. In the gluing lemma `f_i = y_i/a` (Volume 9, Lemma 3.43.5 of the handbook). -/
def chart (A : Subalgebra k K) {r : ℕ} (f : Fin r → K) : Subalgebra k K :=
  Algebra.adjoin k ((A : Set K) ∪ Set.range f)

variable (A : Subalgebra k K) {r : ℕ} (f : Fin r → K)

theorem le_chart : A ≤ chart A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_chart (i : Fin r) : f i ∈ chart A f := Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

/-- The generator `f_i` as an element of the chart. -/
def chartGen (i : Fin r) : chart A f := ⟨f i, mem_chart A f i⟩

/-- The chart of a finitely generated algebra is finitely generated. -/
theorem fg_chart (hA : A.FG) : (chart A f).FG := by
  classical
  obtain ⟨g, hg⟩ := hA
  refine ⟨g ∪ Finset.univ.image f, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
    rcases hx with hx | hx
    · exact le_chart A f (hg ▸ Algebra.subset_adjoin hx)
    · obtain ⟨i, rfl⟩ := hx
      exact mem_chart A f i
  · rw [chart, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · rw [← hg] at hx
      exact Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left) hx
    · exact Algebra.subset_adjoin
        (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ i))))

omit [Algebra k K] in
/-- A subalgebra that contains a subalgebra with the fraction field `K` has the fraction field `K`. -/
private theorem isFractionRing_of_le' [Algebra k K] {A L : Subalgebra k K} [IsFractionRing A K]
    (h : A ≤ L) : IsFractionRing L K := by
  have : FaithfulSMul L K :=
    (faithfulSMul_iff_algebraMap_injective L K).mpr Subtype.val_injective
  refine IsFractionRing.of_field L K fun z => ?_
  obtain ⟨x, y, -, hxy⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨Subalgebra.inclusion h x, Subalgebra.inclusion h y, hxy.symm⟩

/-- The chart of an affine model is an affine model. -/
theorem isAffineModel_chart (hA : IsAffineModel A) : IsAffineModel (chart A f) := by
  have := hA.2
  exact ⟨fg_chart A f hA.1, isFractionRing_of_le' (le_chart A f)⟩

/-- If `A` and the elements `f_i` lie in a valuation ring `V`, then the chart lies in `V`. -/
theorem chart_mem {V : ValuationSubring K} (hAV : ∀ a : A, (a : K) ∈ V) (hf : ∀ i, f i ∈ V) :
    ∀ b : chart A f, (b : K) ∈ V := by
  let W : Subalgebra k K :=
    { V.toSubring with algebraMap_mem' := fun c => hAV (algebraMap k A c) }
  have hle : chart A f ≤ W := by
    rw [chart, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · exact hAV ⟨x, hx⟩
    · exact hf i
  exact fun b => hle b.2

/-- **The chart modulo the new parameters.** Each element `b` of the chart `A[f_1, ..., f_r]` is congruent to an element `c` of `A` modulo the ideal `(f_1, ..., f_r)` of the chart. So the map `A → A[f]/(f)` is surjective (Volume 9, Step 2 of the proof of Lemma 3.43.5 of the handbook). -/
theorem exists_sub_mem_span_chart (b : chart A f) :
    ∃ c : A, b - Subalgebra.inclusion (le_chart A f) c ∈
      Ideal.span (Set.range (chartGen A f)) := by
  obtain ⟨b, hb⟩ := b
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · refine ⟨⟨x, hx⟩, ?_⟩
      have : (⟨x, Algebra.subset_adjoin (Or.inl hx)⟩ : chart A f) -
          Subalgebra.inclusion (le_chart A f) ⟨x, hx⟩ = 0 := by
        apply Subtype.ext
        simp
      rw [this]
      exact zero_mem _
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact Ideal.subset_span ⟨i, rfl⟩
  | algebraMap c =>
    refine ⟨algebraMap k A c, ?_⟩
    have : (⟨algebraMap k K c, Subalgebra.algebraMap_mem _ c⟩ : chart A f) -
        Subalgebra.inclusion (le_chart A f) (algebraMap k A c) = 0 := by
      apply Subtype.ext
      simp
    rw [this]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    obtain ⟨c, hc⟩ := ihx
    obtain ⟨d, hd⟩ := ihy
    refine ⟨c + d, ?_⟩
    have : (⟨x + y, add_mem hx hy⟩ : chart A f) - Subalgebra.inclusion (le_chart A f) (c + d) =
        ((⟨x, hx⟩ : chart A f) - Subalgebra.inclusion (le_chart A f) c) +
          ((⟨y, hy⟩ : chart A f) - Subalgebra.inclusion (le_chart A f) d) := by
      rw [map_add]
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add]
      ring
    rw [this]
    exact add_mem hc hd
  | mul x y hx hy ihx ihy =>
    obtain ⟨c, hc⟩ := ihx
    obtain ⟨d, hd⟩ := ihy
    refine ⟨c * d, ?_⟩
    have : (⟨x * y, mul_mem hx hy⟩ : chart A f) - Subalgebra.inclusion (le_chart A f) (c * d) =
        ((⟨x, hx⟩ : chart A f) - Subalgebra.inclusion (le_chart A f) c) * ⟨y, hy⟩ +
          Subalgebra.inclusion (le_chart A f) c *
            ((⟨y, hy⟩ : chart A f) - Subalgebra.inclusion (le_chart A f) d) := by
      rw [map_mul]
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul]
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_left _ _ hd)

/-- **The chart lies in `A[1/a]`.** Let `a ∈ A` with `f_i a ∈ A` for each `i`. Then for each element `b` of the chart there are `c ∈ A` and `n` with `b a^n = c` (Volume 9, Step 5 of the proof of Lemma 3.43.5 of the handbook). -/
theorem exists_mul_pow_eq_chart {a : A} (hf : ∀ i, f i * a ∈ A) (b : chart A f) :
    ∃ (c : A) (n : ℕ), (b : K) * (a : K) ^ n = c := by
  obtain ⟨b, hb⟩ := b
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · exact ⟨⟨x, hx⟩, 0, by simp⟩
    · exact ⟨⟨f i * a, hf i⟩, 1, by simp⟩
  | algebraMap c => exact ⟨algebraMap k A c, 0, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨c, n, hc⟩ := ihx
    obtain ⟨d, m, hd⟩ := ihy
    refine ⟨c * a ^ m + d * a ^ n, n + m, ?_⟩
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, SubmonoidClass.coe_pow] at hc hd ⊢
    rw [← hc, ← hd]
    ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨c, n, hc⟩ := ihx
    obtain ⟨d, m, hd⟩ := ihy
    refine ⟨c * d, n + m, ?_⟩
    simp only [Subalgebra.coe_mul] at hc hd ⊢
    rw [← hc, ← hd]
    ring

end Chart

/-! ### Step 5: the localization at the center of the coarsening -/

section StepFive

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **Step 5 of the gluing lemma, the commutative algebra** (Volume 9, Lemma 3.43.5 of the handbook). Let `A ⊆ A'` be `k`-subalgebras of `K`, let `q'` be a prime of `A'`, and let `q = q' ∩ A`. Let `a ∈ A \ q` be such that each element of `A'` has the form `c/a^n` with `c ∈ A`. Then the map `A_q → A'_{q'}` is bijective. -/
theorem bijective_localRingHom_of_forall_exists {A A' : Subalgebra k K} (h : A ≤ A')
    (q : Ideal A) [q.IsPrime] (q' : Ideal A') [q'.IsPrime]
    (hq : q = q'.comap (Subalgebra.inclusion h : A →+* A')) {a : A} (ha : a ∉ q)
    (hA' : ∀ b : A', ∃ (c : A) (n : ℕ), (b : K) * (a : K) ^ n = c) :
    Function.Bijective (Localization.localRingHom q q' (Subalgebra.inclusion h : A →+* A') hq) := by
  set ι : A →+* A' := (Subalgebra.inclusion h : A →+* A')
  have hι : ∀ x : A, ((ι x : A') : K) = (x : K) := fun _ => rfl
  have hιq : ∀ x : A, ι x ∈ q' ↔ x ∈ q := fun x => by rw [hq, Ideal.mem_comap]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨⟨m, hm⟩, hmc⟩ := hx
    have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ q'.zero_mem)
    have hc : ι c = 0 := (mul_eq_zero.mp hmc).resolve_left hm0
    have hc' : c = 0 := Subtype.ext (by rw [← hι, hc]; rfl)
    rw [hc']
    exact IsLocalization.mk'_zero s
  · intro x
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective q'.primeCompl x
    obtain ⟨c₁, n₁, h₁⟩ := hA' b
    obtain ⟨c₂, n₂, h₂⟩ := hA' t
    have hc₂ : c₂ ∉ q := by
      intro hc
      rw [← hιq] at hc
      have : ι c₂ = t * ι a ^ n₂ := Subtype.ext (by simp [hι, ← h₂])
      rw [this] at hc
      rcases Ideal.IsPrime.mem_or_mem inferInstance hc with ht | ht
      · exact t.2 ht
      · exact ha ((hιq a).mp (Ideal.IsPrime.mem_of_pow_mem inferInstance n₂ ht))
    have hs : a ^ n₁ * c₂ ∈ q.primeCompl :=
      mul_mem (pow_mem (show a ∈ q.primeCompl from ha) n₁) (show c₂ ∈ q.primeCompl from hc₂)
    refine ⟨IsLocalization.mk' _ (c₁ * a ^ n₂) ⟨a ^ n₁ * c₂, hs⟩, ?_⟩
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_iff_eq]
    congr 1
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, map_mul, map_pow, SubmonoidClass.coe_pow]
    change ((t : A') : K) * ((c₁ : K) * (a : K) ^ n₂) = (a : K) ^ n₁ * (c₂ : K) * (b : K)
    rw [← h₁, ← h₂]
    ring

end StepFive

/-! ### The gluing lemma -/

section Gluing

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- An element `b` of `A` is in the center `𝔪_V ∩ A` if and only if `v(b) < 1`. -/
private theorem mem_center_iff {V : ValuationSubring K} {A : Subalgebra k K}
    {h : ∀ a : A, (a : K) ∈ V} {b : A} :
    b ∈ valuationCenter V A h ↔ V.valuation (b : K) < 1 := by
  unfold valuationCenter
  rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

/-- Let `A` be a `k`-subalgebra of `K` with fraction field `K`. Then `trdeg_k A = trdeg_k K`. -/
private theorem trdeg_toENat_eq_of_isFractionRing (A : Subalgebra k K) [IsFractionRing A K] :
    (Algebra.trdeg k A).toENat = (Algebra.trdeg k K).toENat := by
  have : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective A K).mpr Subtype.val_injective
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  exact (Singularity.Algebra.trdeg_toENat_eq_of_isAlgebraic k A K).symm

/-- **The gluing lemma** (Volume 9, Lemma 3.43.5 of the handbook, in the affine form that Proposition 3.43.8 uses). Let `V ⊆ V₁` be valuation rings of `K`, and let `A ⊆ V` be an affine model of `K/k`. Let `𝔭 = 𝔪_V ∩ A` and `q = 𝔪_{V₁} ∩ A` be the centers of `V` and `V₁` on `A`. Assume that `A_q` is regular and that `A_𝔭/q A_𝔭` is regular. Then there is an affine model `A'` with `A ⊆ A' ⊆ V` such that the local ring of `A'` at the center of `V` is regular, and the local ring of `A'` at the center of `V₁` is `A_q`.

The model is the chart `A' = A[y_1/a, ..., y_r/a]`. The local ring of `A` at `𝔭` is the ring `R` of the handbook, and the local ring of `A'` at its center is `R'`. -/
theorem exists_isRegularLocalRing_of_gluing {V V₁ : ValuationSubring K} (hVV₁ : V ≤ V₁)
    {A : Subalgebra k K} (hAV : ∀ a : A, (a : K) ∈ V) (hA : IsAffineModel A)
    (hreg₁ : IsRegularLocalRing
      (Localization.AtPrime (valuationCenter V₁ A fun a => hVV₁ (hAV a))))
    (hreg₂ : IsRegularLocalRing (Localization.AtPrime (valuationCenter V A hAV) ⧸
      (valuationCenter V₁ A fun a => hVV₁ (hAV a)).map
        (algebraMap A (Localization.AtPrime (valuationCenter V A hAV))))) :
    ∃ (A' : Subalgebra k K) (hA'V : ∀ a : A', (a : K) ∈ V), A ≤ A' ∧ IsAffineModel A' ∧
      IsRegularLocalRing (Localization.AtPrime (valuationCenter V A' hA'V)) ∧
      Nonempty (Localization.AtPrime (valuationCenter V₁ A' fun a => hVV₁ (hA'V a)) ≃+*
        Localization.AtPrime (valuationCenter V₁ A fun a => hVV₁ (hAV a))) := by
  classical
  set P := valuationCenter V A hAV with hPdef
  set q := valuationCenter V₁ A (fun a => hVV₁ (hAV a)) with hqdef
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA.1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨r, y, a, hyq, haq, hspan, hr⟩ := exists_mul_mem_span_of_isRegularLocalRing q
  have ha0 : (a : K) ≠ 0 := by
    intro h0
    apply haq
    have : a = 0 := Subtype.ext h0
    rw [this]
    exact q.zero_mem
  have hva : V₁.valuation (a : K) = 1 :=
    le_antisymm (V₁.valuation_le_one ⟨_, hVV₁ (hAV a)⟩) (not_lt.mp fun h => haq (mem_center_iff.mpr h))
  -- Step 1.
  have hya : ∀ i, V.valuation ((y i : K) / a) < 1 := fun i =>
    valuation_div_lt_one hVV₁ (mem_center_iff.mp (hyq i)) hva
  set f : Fin r → K := fun i => (y i : K) / a with hfdef
  have hAA' : A ≤ chart A f := le_chart A f
  have hA'V : ∀ b : chart A f, (b : K) ∈ V :=
    chart_mem A f hAV fun i => (V.valuation_le_one_iff _).mp (hya i).le
  have hA' : IsAffineModel (chart A f) := isAffineModel_chart A f hA
  set ι : A →+* chart A f := (Subalgebra.inclusion hAA' : A →+* chart A f) with hιdef
  have hι : ∀ x : A, ((ι x : chart A f) : K) = (x : K) := fun _ => rfl
  have hfa : ∀ i, f i * a ∈ A := fun i => by
    rw [hfdef]
    simp only [div_mul_cancel₀ _ ha0]
    exact (y i).2
  refine ⟨chart A f, hA'V, hAA', hA', ?_, ?_⟩
  · -- Steps 2 to 4.
    set P' := valuationCenter V (chart A f) hA'V with hP'def
    have hPP' : P = P'.comap ι := by
      ext b
      rw [Ideal.mem_comap, mem_center_iff, mem_center_iff, hι]
    have hqP : q ≤ P := fun b hb => by
      rw [mem_center_iff] at hb ⊢
      exact (ValuationSubring.mem_nonunits_iff (A := V)).mp
        ((ValuationSubring.nonunits_le_nonunits.mpr hVV₁)
          ((ValuationSubring.mem_nonunits_iff (A := V₁)).mpr hb))
    let R := Localization.AtPrime P
    let S := Localization.AtPrime P'
    let φ : R →+* S := Localization.localRingHom P P' ι hPP'
    have : Algebra.FiniteType k (chart A f) := (Subalgebra.fg_iff_finiteType _).mp hA'.1
    have : IsNoetherianRing (chart A f) := Algebra.FiniteType.isNoetherianRing k _
    have : IsNoetherianRing S := IsLocalization.isNoetherianRing P'.primeCompl S inferInstance
    let y' : Fin r → S := fun i => algebraMap (chart A f) S (chartGen A f i)
    have hfP' : ∀ i, chartGen A f i ∈ P' := fun i => mem_center_iff.mpr (hya i)
    have hIP' : Ideal.span (Set.range (chartGen A f)) ≤ P' := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hfP' i
    have hy' : ∀ i, y' i ∈ maximalIdeal S := fun i =>
      (IsLocalization.AtPrime.to_map_mem_maximal_iff S P' _).mpr (hfP' i)
    have hJ : Ideal.span (Set.range y') =
        (Ideal.span (Set.range (chartGen A f))).map (algebraMap (chart A f) S) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    -- The inclusion `𝔭 S ⊆ (y')`.
    have hpJ : (q.map (algebraMap A R)).map φ ≤ Ideal.span (Set.range y') := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap, Ideal.mem_comap, Localization.localRingHom_to_map]
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp (hspan z hz)
      have hcK : ∑ i, (c i : K) * (y i : K) = (a : K) * z := by
        have := congrArg (fun x : A => (x : K)) hc
        simpa using this
      have hzι : ι z = ∑ i, ι (c i) * chartGen A f i := by
        apply Subtype.ext
        simp only [hι, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
        change (z : K) = ∑ i, (c i : K) * ((y i : K) / a)
        simp only [mul_div_assoc', ← Finset.sum_div, hcK]
        field_simp
      rw [hzι, map_sum]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    -- The map `R → S/(y')` is surjective.
    have hsurj : Function.Surjective
        ((Ideal.Quotient.mk (Ideal.span (Set.range y'))).comp φ) := by
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective P'.primeCompl x
      obtain ⟨c, hc⟩ := exists_sub_mem_span_chart A f b
      obtain ⟨d, hd⟩ := exists_sub_mem_span_chart A f t
      have hc' : b - ι c ∈ Ideal.span (Set.range (chartGen A f)) := hc
      have hd' : (t : chart A f) - ι d ∈ Ideal.span (Set.range (chartGen A f)) := hd
      have hdP : d ∈ P.primeCompl := by
        intro hdP
        apply t.2
        have hdP' : ι d ∈ P' := by
          rw [hPP'] at hdP
          exact hdP
        have := P'.add_mem (hIP' hd') hdP'
        rwa [sub_add_cancel] at this
      refine ⟨IsLocalization.mk' R c ⟨d, hdP⟩, ?_⟩
      rw [RingHom.comp_apply, Localization.localRingHom_mk', Ideal.Quotient.eq,
        ← IsLocalization.mk'_sub, IsLocalization.mk'_eq_mul_mk'_one, hJ]
      refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
      have : ι c * t - b * ι d = ι c * (t - ι d) - (b - ι c) * ι d := by ring
      rw [this]
      exact sub_mem (Ideal.mul_mem_left _ _ hd') (Ideal.mul_mem_right _ _ hc')
    -- The inequality of dimensions.
    have hqdisj : Disjoint (P.primeCompl : Set A) q := by
      rw [Set.disjoint_left]
      intro b hb hbq
      exact hb (hqP hbq)
    have : (q.map (algebraMap A R)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl R q inferInstance hqdisj
    have hht : (q.map (algebraMap A R)).height = q.height :=
      IsLocalization.height_map_of_disjoint P.primeCompl q hqdisj
    have h1 := Singularity.Algebra.height_add_ringKrullDim_quotient_le (q.map (algebraMap A R))
    have h2 : ringKrullDim R = P.height := IsLocalization.AtPrime.ringKrullDim_eq_height P R
    have h3 : ringKrullDim S = P'.height := IsLocalization.AtPrime.ringKrullDim_eq_height P' S
    have h4 : P.height = P'.height := by
      -- The residue fields have the same transcendence degree.
      let g : A →ₐ[k] chart A f ⧸ P' :=
        (Ideal.Quotient.mkₐ k P').comp (Subalgebra.inclusion hAA')
      have hgsurj : Function.Surjective g := by
        intro x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨c, hc⟩ := exists_sub_mem_span_chart A f b
        refine ⟨c, ?_⟩
        change Ideal.Quotient.mk P' (Subalgebra.inclusion hAA' c) = Ideal.Quotient.mk P' b
        rw [Ideal.Quotient.eq]
        rw [← neg_mem_iff, neg_sub]
        exact hIP' hc
      have hker : RingHom.ker g = P := by
        ext b
        rw [RingHom.mem_ker, hPP', Ideal.mem_comap]
        change Ideal.Quotient.mk P' (Subalgebra.inclusion hAA' b) = 0 ↔ _
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rfl
      let e : (A ⧸ P) ≃ₐ[k] (chart A f ⧸ P') :=
        (Ideal.quotientEquivAlgOfEq k hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hgsurj)
      have hκ : (Algebra.trdeg k P.ResidueField).toENat =
          (Algebra.trdeg k P'.ResidueField).toENat := by
        rw [Singularity.Algebra.trdeg_residueField_eq_quotient k P (Localization.AtPrime P),
          Singularity.Algebra.trdeg_residueField_eq_quotient k P' (Localization.AtPrime P'),
          e.trdeg_eq]
      have := hA.2
      have := hA'.2
      have hT : (Algebra.trdeg k A).toENat = (Algebra.trdeg k (chart A f)).toENat := by
        rw [trdeg_toENat_eq_of_isFractionRing A, trdeg_toENat_eq_of_isFractionRing (chart A f)]
      have e1 := Singularity.Algebra.height_add_trdeg_residueField k P
      have e2 := Singularity.Algebra.height_add_trdeg_residueField k P'
      rw [← hT, ← hκ] at e2
      obtain ⟨n, -, hn⟩ := exists_ringKrullDim_eq_and_trdeg_eq k A
      rw [hn, Cardinal.toENat_nat] at e1 e2
      have e1' : P.height + (Algebra.trdeg k P.ResidueField).toENat = n := by
        exact_mod_cast e1
      have e2' : P'.height + (Algebra.trdeg k P.ResidueField).toENat = n := by
        exact_mod_cast e2
      have hne : (Algebra.trdeg k P.ResidueField).toENat ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top n) (e1' ▸ le_add_self)
      exact WithTop.add_right_cancel hne (e1'.trans e2'.symm)
    have hdim : ringKrullDim (R ⧸ q.map (algebraMap A R)) + r ≤ ringKrullDim S := by
      have hrc : ((r : ℕ) : WithBot ℕ∞) = ((q.map (algebraMap A R)).height : WithBot ℕ∞) := by
        rw [hht, ← hr]
        rfl
      rw [hrc, add_comm, h3, ← h4, ← h2]
      exact h1
    have := hreg₂
    exact (Singularity.Algebra.isRegularLocalRing_of_gluing_span (q.map (algebraMap A R)) φ y'
      hy' hpJ hsurj hdim).2.1
  · -- Step 5.
    set q' := valuationCenter V₁ (chart A f) (fun b => hVV₁ (hA'V b))
    have hqq' : q = q'.comap ι := by
      ext b
      rw [Ideal.mem_comap, mem_center_iff, mem_center_iff, hι]
    exact ⟨(RingEquiv.ofBijective _ (bijective_localRingHom_of_forall_exists hAA' q q' hqq' haq
      (exists_mul_pow_eq_chart A f hfa))).symm⟩

/-- **The gluing lemma in the form of a regular center** (Volume 9, Step (iii) of the proof of Proposition 3.43.8 of the handbook). Under the hypotheses of `exists_isRegularLocalRing_of_gluing`, the valuation ring `V` has a regular center on an affine model that contains each subset `s` of `A`. -/
theorem hasRegularCenter_of_gluing {V V₁ : ValuationSubring K} (hVV₁ : V ≤ V₁)
    {A : Subalgebra k K} (hAV : ∀ a : A, (a : K) ∈ V) (hA : IsAffineModel A)
    (hreg₁ : IsRegularLocalRing
      (Localization.AtPrime (valuationCenter V₁ A fun a => hVV₁ (hAV a))))
    (hreg₂ : IsRegularLocalRing (Localization.AtPrime (valuationCenter V A hAV) ⧸
      (valuationCenter V₁ A fun a => hVV₁ (hAV a)).map
        (algebraMap A (Localization.AtPrime (valuationCenter V A hAV)))))
    {s : Set K} (hs : s ⊆ A) : HasRegularCenter k V s := by
  obtain ⟨A', hA'V, hAA', hA', hreg, -⟩ :=
    exists_isRegularLocalRing_of_gluing hVV₁ hAV hA hreg₁ hreg₂
  exact ⟨A', hA'V, hA', fun x hx => hAA' (hs hx), hreg⟩

end Gluing

end T6Gluing

end Singularity
