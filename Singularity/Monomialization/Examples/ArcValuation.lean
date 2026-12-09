/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Examples.AbhyankarPoint
import Singularity.Charts.Examples.TerminalPair
import Singularity.Charts.IsometricEmbedding
import Singularity.Charts.Regularity
import Singularity.Monomialization.Abhyankar.Main
import Singularity.Monomialization.Induction.Relative
import Singularity.Monomialization.OneVariable.Disc
import Singularity.Monomialization.Thick.Arc

/-!
# The arc valuation

Example 14.4.7 of Volume 10 of the handbook, with the example after Definition 14.2.1 and Example 17.2.5. Let `x = t` and let `f ∈ t k[[t]]` be transcendental over `k(x)`. The arc valuation of `K = k(x, y)` is `y ↦ f`, so `K = k(x, f)` is a subfield of `k((x)) ⊆ Ω`.

* Step 1, the invariants. The field `K` lies in `k((x))` and contains `x`, so `|K^×| = |x|^ℤ` (`valueSet_eq_range_zpow`) and `κ_K = k` (`adjoin_residueSet_eq_bot`). The chart `(k[x, f]_{(x, f)}; x; f; )` is a monomial chart of `K` (`isMonomialChart_arc`), so `rr(K) = 1`, `s(K) = 0` and `cork(K) = 2 - 1 - 0 = 1` (`ratRank_arc`, `residueTrdeg_arc`, `corank_arc`).
* Step 2, a terminal pair and a state. `(k(x), y)` is a terminal pair for `K` with `l(T) = K` (`arc_terminalPair`, an instance of `isTerminalPair_adjoin_pair` of Example 17.2.6), it is a state since `|f| < 1` (`isState_arc`), and its distance is `0` (`distance_arc`).
* Step 3, the base. `k(x)` has transcendence degree `1` and corank `0` (`corank_base`), so it has LM by Theorem 13.4.5 (`hasLM_base`).
* Step 4, a chart for `ψ = y^2 - x^2`, for `f = x + x^3 + x^4 h_0` with `h_0 ∈ x k[[x]]` transcendental over `k(x)`. Then `f` is transcendental (`transcendental_arcPoint`). Put `ζ = (y - x) / x^3 = 1 + x h_0`, so `|ζ - 1| ≤ |x|^2` (`absVal_zeta_sub_one_le`). The chart `(k[x, ζ]_{(x, ζ - 1)}; x; ζ - 1; )` is a monomial chart of `K` (`isMonomialChart_arcPoint`), so its ring is a regular local ring of dimension `2` with parameters `x, ζ - 1` (Lemma 20.1.3(b)), and its model contains `k[x, y]` (`adjoin_le_model_arcPoint`). For `p ≠ 2`, `ψ = x^4 ζ (2 + x^2 ζ)` is a unit times `x^4` (`isMonomial_psi_of_two_ne_zero`); for `p = 2`, `ψ = x^6 ζ^2` is a unit times `x^6` (`isMonomial_psi_of_two_eq_zero`).

## Main definitions

* `laurentEmbedding k κ`: the embedding `k((x)) → Ω`.
* `laurentField k κ`: its image, the subfield `k((x))` of `Ω`.

## Choices

The book's `h_0` lies in `x 𝔽_p[[x]]`, which gives elements transcendental over `k(x)` (Remark 14.1.7). Here `h_0` is any element of `k((x))` with `ord h_0 ≥ 1` that is transcendental over `k[x]`, and `f` any element of `k((x))` with `|f| < 1` transcendental over `k[x]`; transcendence over `k[x]` and over `k(x)` are the same. The model `k[x, ζ - 1]` of the chart of Step 4 is the book's `B = k[x, ζ]`. The remark after the example, that `ζ - 1` is not a unit times a power of `x`, is not formalized.
-/

open HahnSeries

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/- The `k`-algebra structure on `Ω` coming from `k → κ`, the one of `Chart`, rather than the one through power series. -/
attribute [local instance 2000] HahnSeries.instAlgebra

section LaurentField

variable (k κ) in
/-- The embedding `k((x)) → Ω = κ((t^ℝ))`, `x ↦ t`: integer exponents are read in `ℝ` and coefficients are mapped by `k → κ`. -/
noncomputable def laurentEmbedding : LaurentSeries k →+* HahnSeries ℝ κ :=
  (mapCoeff (algebraMap k κ)).comp
    (embDomainRingHom (Int.castAddHom ℝ) (by simpa using Int.cast_injective) fun _ _ => by simp)

variable (k κ) in
/-- The subfield `k((x))` of `Ω`, the image of `laurentEmbedding`. -/
noncomputable def laurentField : IntermediateField k (HahnSeries ℝ κ) :=
  { (laurentEmbedding k κ).fieldRange with
    algebraMap_mem' := fun c => ⟨HahnSeries.C c, by
      simp only [laurentEmbedding, RingHom.comp_apply, embDomainRingHom_C, mapCoeff_C,
        HahnSeries.algebraMap_apply]⟩ }

/-- The coefficient of `t^n`, `n ∈ ℤ`, of the image of `g ∈ k((x))` is the image of the coefficient of `x^n`. -/
theorem coeff_laurentEmbedding_intCast (g : LaurentSeries k) (n : ℤ) :
    (laurentEmbedding k κ g).coeff n = algebraMap k κ (g.coeff n) := by
  change algebraMap k κ ((embDomainRingHom (Int.castAddHom ℝ) _ _ g).coeff
    (Int.castAddHom ℝ n)) = _
  rw [embDomainRingHom_apply, embDomain_mk_coeff]

/-- The image of `g ∈ k((x))` is supported in `ℤ`. -/
theorem coeff_laurentEmbedding_of_notMem (g : LaurentSeries k) {γ : ℝ}
    (hγ : γ ∉ Set.range ((↑) : ℤ → ℝ)) : (laurentEmbedding k κ g).coeff γ = 0 := by
  change algebraMap k κ ((embDomainRingHom (Int.castAddHom ℝ) _ _ g).coeff γ) = 0
  rw [embDomainRingHom_apply, embDomain_of_notMem_range fun ⟨n, hn⟩ => hγ ⟨n, hn⟩, map_zero]

/-- An element of `k((x)) ⊆ Ω` has its support in `ℤ` and its coefficients in `k`. -/
theorem coeff_of_mem_laurentField {w : HahnSeries ℝ κ} (hw : w ∈ laurentField k κ) {γ : ℝ}
    (hγ : w.coeff γ ≠ 0) : (∃ n : ℤ, γ = n) ∧ w.coeff γ ∈ Set.range (algebraMap k κ) := by
  obtain ⟨g, rfl⟩ := RingHom.mem_fieldRange.1 hw
  by_cases h : γ ∈ Set.range ((↑) : ℤ → ℝ)
  · obtain ⟨n, rfl⟩ := h
    exact ⟨⟨n, rfl⟩, g.coeff n, (coeff_laurentEmbedding_intCast g n).symm⟩
  · exact absurd (coeff_laurentEmbedding_of_notMem g h) hγ

/-- The element `x = t` lies in `k((x))`. -/
theorem single_mem_laurentField : single (1 : ℝ) (1 : κ) ∈ laurentField k κ := by
  refine RingHom.mem_fieldRange.2 ⟨single 1 1, ?_⟩
  ext γ
  by_cases h : γ ∈ Set.range ((↑) : ℤ → ℝ)
  · obtain ⟨n, rfl⟩ := h
    rw [coeff_laurentEmbedding_intCast, coeff_single, coeff_single]
    by_cases hn : n = 1
    · simp [hn]
    · simp [hn, Int.cast_eq_one]
  · rw [coeff_laurentEmbedding_of_notMem _ h, coeff_single_of_ne]
    rintro rfl
    exact h ⟨1, Int.cast_one⟩

/-- An element of `k((x))` has rational exponents and coefficients in `k`. -/
theorem mem_ratSeries_of_mem_laurentField {w : HahnSeries ℝ κ} (hw : w ∈ laurentField k κ) :
    w ∈ ratSeries k κ := fun r => by
  by_cases h : w.coeff r = 0
  · rw [h]
    exact ⟨Subring.zero_mem _, fun h' => absurd rfl h'⟩
  · obtain ⟨⟨n, rfl⟩, c, hc⟩ := coeff_of_mem_laurentField hw h
    exact ⟨⟨c, hc⟩, fun _ => ⟨n, Rat.cast_intCast n⟩⟩

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- **Example 14.4.7, Step 1**, the values. A subfield `L ⊆ k((x))` of `Ω` that contains `x` has value group `|L^×| = |x|^ℤ`. -/
theorem valueSet_eq_range_zpow (hL : L ≤ laurentField k κ) (hx : single (1 : ℝ) (1 : κ) ∈ L) :
    valueSet L = Set.range fun n : ℤ => absVal (single (1 : ℝ) (1 : κ)) ^ n := by
  ext t
  constructor
  · rintro ⟨c, hc, hc0, rfl⟩
    obtain ⟨⟨n, hn⟩, -⟩ := coeff_of_mem_laurentField (hL hc) fun h => hc0 (coeff_order_eq_zero.1 h)
    refine ⟨n, ?_⟩
    beta_reduce
    rw [← map_zpow₀, single_one_zpow, absVal_of_ne_zero (single_ne_zero one_ne_zero),
      absVal_of_ne_zero hc0, order_single one_ne_zero, hn]
  · rintro ⟨n, rfl⟩
    exact ⟨_, zpow_mem hx n, zpow_ne_zero n (single_ne_zero one_ne_zero), map_zpow₀ absVal _ n⟩

/-- **Example 14.4.7, Step 1**, the residues. A subfield `L ⊆ k((x))` of `Ω` has residue field `κ_L = k`. -/
theorem adjoin_residueSet_eq_bot (hL : L ≤ laurentField k κ) :
    IntermediateField.adjoin k (residueSet L) = ⊥ := by
  refine le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨f, ⟨hf, -⟩, rfl⟩
  refine IntermediateField.mem_bot.2 ?_
  by_cases h : residue f = 0
  · exact ⟨0, by rw [h, map_zero]⟩
  · exact (coeff_of_mem_laurentField (hL hf) h).2

end LaurentField

section Base

/-- The chart `(k[x]_{(x)}; x; ;)` is a monomial chart of `k(x)`. -/
theorem isMonomialChart_base :
    IsMonomialChart (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)})
      (AbhyankarPoint.monomialChart k fun _ : Fin 1 => single (1 : ℝ) (1 : κ)) := by
  have h := AbhyankarPoint.isMonomialChart_monomialChart (k := k)
    (z := fun _ : Fin 1 => single (1 : ℝ) (1 : κ))
    (fun _ => single_ne_zero one_ne_zero) (fun _ => absVal_x_lt_one)
    (linearIndependent_unique_iff.2 (by
      change (single (1 : ℝ) (1 : κ)).order ≠ 0
      rw [order_x]
      exact one_ne_zero))
  rwa [Set.range_const] at h

/-- The field `k(x)` is a function field in `Ω`. -/
theorem isFunctionFieldIn_base :
    IsFunctionFieldIn (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)}) :=
  ⟨⟨{single (1 : ℝ) (1 : κ)}, by rw [Finset.coe_singleton]⟩,
    single 1 1, IntermediateField.subset_adjoin k _ (Set.mem_singleton _),
    (map_ne_zero _).2 (single_ne_zero one_ne_zero), absVal_x_lt_one.ne⟩

/-- **Example 14.4.7, Step 3**: the base `k(x)` has corank `0`. -/
theorem corank_base : corank (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)}) = 0 :=
  isMonomialChart_base.card_y_eq_cork.symm

/-- **Example 14.4.7, Step 3**: over a perfect field `k`, with `Ω` algebraically closed, the base `k(x)` has LM by Theorem 13.4.5, given Theorem 13.4.3 (`GeneralizedStability`). -/
theorem hasLM_base [PerfectField k] [IsAlgClosed (HahnSeries ℝ κ)]
    (hS : GeneralizedStability k κ) :
    HasLM (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)}) :=
  lm_of_corank_eq_zero hS isFunctionFieldIn_base corank_base

end Base

section Arc

variable {f : HahnSeries ℝ κ} (hf : f ∈ laurentField k κ) (hf1 : absVal f < 1)
  (hfx : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ))) f)
include hf hf1 hfx

/-- **Example 14.4.7, Step 1.** For `f ∈ k((x))` with `|f| < 1`, transcendental over `k[x]`, the chart `(k[x, f]_{(x, f)}; x; f; )` is a monomial chart of `K = k(x, f)`. -/
theorem isMonomialChart_arc :
    IsMonomialChart (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), f}) (chart k f) := by
  have hf0 : f ≠ 0 := fun h => hfx (h ▸ isAlgebraic_zero)
  refine isMonomialChart_chart (mem_ratSeries_of_mem_laurentField hf) ?_ transcendental_x hfx
  have h := hf1
  rw [absVal_of_ne_zero hf0, Real.toNNReal_lt_one, Real.exp_lt_one_iff] at h
  linarith

/-- **Example 14.4.7, Step 1**: `rr(K) = 1`. -/
theorem ratRank_arc : ratRank (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), f}) = 1 :=
  (isMonomialChart_arc hf hf1 hfx).r_eq.symm.trans Nat.cast_one

/-- **Example 14.4.7, Step 1**: `s(K) = 0`. -/
theorem residueTrdeg_arc :
    residueTrdeg (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), f}) = 0 :=
  (isMonomialChart_arc hf hf1 hfx).s_eq.symm.trans Nat.cast_zero

/-- **Example 14.4.7, Step 1**: `cork(K) = 2 - 1 - 0 = 1`. -/
theorem corank_arc : corank (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), f}) = 1 :=
  (isMonomialChart_arc hf hf1 hfx).card_y_eq_cork.symm

omit hf1 in
/-- **Example 14.4.7, Step 2**, the example after Definition 14.2.1 and **Example 17.2.5**: for `f ∈ k((x))` transcendental over `k[x]`, `(k(x), f)` is a terminal pair for `K = k(x, f)`, with `k(x)(f) = K`. Both fields have `rr = 1` and `s = 0`, and `trdeg_k k(x) + 1 = 2 = trdeg_k K`. -/
theorem arc_terminalPair :
    IsTerminalPair (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), f})
      (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)}) f :=
  isTerminalPair_adjoin_pair (mem_ratSeries_of_mem_laurentField hf) hfx

/-- **Example 14.4.7, Step 2**: since `|f| < 1`, `(k(x), f)` is a state (Lemma 14.3.4 with `N = 0`). -/
theorem isState_arc : IsState (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)}) f where
  isFunctionFieldIn := isFunctionFieldIn_base
  transcendental := (arc_terminalPair hf hfx).transcendental
  ratRank_eq := by rw [adjoinOne_adjoin_x]; exact (arc_terminalPair hf hfx).ratRank_eq.symm
  residueTrdeg_eq := by
    rw [adjoinOne_adjoin_x]; exact (arc_terminalPair hf hfx).residueTrdeg_eq.symm
  absVal_lt_or := Or.inl hf1

omit hf1 hfx in
/-- **Example 14.4.7, Step 2** and Example 14.3.6(a): the state `(k(x), f)` has distance `δ = 0`, since the truncations of `f` lie in `k(x)`. -/
theorem distance_arc : distance (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)}) f = 0 := by
  have hx := IntermediateField.subset_adjoin k {single (1 : ℝ) (1 : κ)} (Set.mem_singleton _)
  have hl : IntermediateField.adjoin k {single (1 : ℝ) (1 : κ)} ≤ laurentField k κ :=
    IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 single_mem_laurentField)
  have h := (forall_exists_absVal_sub_lt_iff (x := ⟨_, hx⟩) rfl
    (fun w _ hγ => coeff_of_mem_laurentField (hl w.2) hγ) f).2
    fun _ hγ => coeff_of_mem_laurentField hf hγ
  refine le_antisymm (not_lt.1 fun hpos => ?_) bot_le
  obtain ⟨w, hw⟩ := h _ hpos
  exact (distance_le w.2).not_gt hw

end Arc

section Example

variable {h₀ : HahnSeries ℝ κ}

/-- If `h_0` is transcendental over `k[x]`, so is `x h_0`. -/
theorem transcendental_x_mul
    (hhx : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ))) h₀) :
    Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ)))
      (single (1 : ℝ) (1 : κ) * h₀) := fun h =>
  hhx (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (single_ne_zero one_ne_zero))
    (isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨(), rfl⟩⟩ :
      Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ)))) h)

/-- **Example 14.4.7**: `f = x + x^3 + x^4 h_0` is transcendental over `k[x]`, since `h_0 = (f - x - x^3) / x^4` is. -/
theorem transcendental_arcPoint
    (hhx : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ))) h₀) :
    Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ)))
      (single (1 : ℝ) (1 : κ) + single 1 1 ^ 3 + single 1 1 ^ 4 * h₀) := fun h => by
  have hx : IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ)))
      (single (1 : ℝ) (1 : κ)) := isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨(), rfl⟩⟩ :
        Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ)))
  have h' := h.sub (hx.add (hx.pow 3))
  rw [add_sub_cancel_left] at h'
  exact hhx (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero 4 (single_ne_zero one_ne_zero))) (hx.pow 4) h')

/-- `k(x, x h_0) = k(x, f)` for `f = x + x^3 + x^4 h_0`. -/
theorem adjoin_x_mul_eq :
    IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), single 1 1 * h₀} =
      IntermediateField.adjoin k
        {single (1 : ℝ) (1 : κ), single 1 1 + single 1 1 ^ 3 + single 1 1 ^ 4 * h₀} := by
  set x : HahnSeries ℝ κ := single 1 1
  have hx0 : x ≠ 0 := single_ne_zero one_ne_zero
  have hw : x * h₀ = (x + x ^ 3 + x ^ 4 * h₀ - x - x ^ 3) / x ^ 3 := by
    field_simp
    ring
  have hf : x + x ^ 3 + x ^ 4 * h₀ = x + x ^ 3 + x ^ 3 * (x * h₀) := by ring
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2
    ⟨IntermediateField.subset_adjoin k _ (Set.mem_insert _ _), Set.singleton_subset_iff.2 ?_⟩))
    (IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2
      ⟨IntermediateField.subset_adjoin k _ (Set.mem_insert _ _), Set.singleton_subset_iff.2 ?_⟩))
  · have hxK := IntermediateField.subset_adjoin k {x, x + x ^ 3 + x ^ 4 * h₀} (Set.mem_insert _ _)
    have hfK := IntermediateField.subset_adjoin k {x, x + x ^ 3 + x ^ 4 * h₀}
      (Set.mem_insert_of_mem _ rfl)
    rw [SetLike.mem_coe, hw]
    exact div_mem (sub_mem (sub_mem hfK hxK) (pow_mem hxK 3)) (pow_mem hxK 3)
  · have hxK := IntermediateField.subset_adjoin k {x, x * h₀} (Set.mem_insert _ _)
    have hwK := IntermediateField.subset_adjoin k {x, x * h₀} (Set.mem_insert_of_mem _ rfl)
    rw [SetLike.mem_coe, hf]
    exact add_mem (add_mem hxK (pow_mem hxK 3)) (mul_mem (pow_mem hxK 3) hwK)

variable (hh : h₀ ∈ laurentField k κ) (hh1 : 1 ≤ h₀.order)
  (hhx : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ))) h₀)
include hh1 hhx

/-- **Example 14.4.7, Step 4**: `ζ - 1 = h / x^3 = x h_0` has `|ζ - 1| ≤ |x|^2 < 1`. -/
theorem absVal_zeta_sub_one_le :
    absVal (single (1 : ℝ) (1 : κ) * h₀) ≤ absVal (single (1 : ℝ) (1 : κ)) ^ 2 := by
  have hh0 : h₀ ≠ 0 := fun h => hhx (h ▸ isAlgebraic_zero)
  have hle : absVal h₀ ≤ absVal (single (1 : ℝ) (1 : κ)) := by
    rw [absVal_of_ne_zero hh0, absVal_of_ne_zero (single_ne_zero one_ne_zero), order_x]
    exact Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 (neg_le_neg hh1))
  rw [map_mul, sq]
  gcongr

include hh in
/-- **Example 14.4.7, Step 4**, the chart. The chart `(k[x, ζ]_{(x, ζ - 1)}; x; ζ - 1; )`, with `ζ - 1 = x h_0`, is a monomial chart of `K = k(x, f)`. So its ring is a regular local ring of dimension `2` with regular system of parameters `x, ζ - 1` (Lemma 20.1.3(b), `IsMonomialChart.isRegularLocalRing`, `IsMonomialChart.ringKrullDim_ring`). -/
theorem isMonomialChart_arcPoint :
    IsMonomialChart
      (IntermediateField.adjoin k
        {single (1 : ℝ) (1 : κ), single 1 1 + single 1 1 ^ 3 + single 1 1 ^ 4 * h₀})
      (chart k (single 1 1 * h₀)) := by
  have hh0 : h₀ ≠ 0 := fun h => hhx (h ▸ isAlgebraic_zero)
  rw [← adjoin_x_mul_eq (h₀ := h₀)]
  refine isMonomialChart_chart (Subalgebra.mul_mem _ x_mem_ratSeries
    (mem_ratSeries_of_mem_laurentField hh)) ?_ transcendental_x (transcendental_x_mul hhx)
  rw [order_mul (single_ne_zero one_ne_zero) hh0, order_x]
  linarith

omit hh1 hhx in
/-- **Example 14.4.7, Step 4**: the model `k[x, ζ]` of the chart contains `A = k[x, y]`, since `y = x + x^3 ζ`. -/
theorem adjoin_le_model_arcPoint :
    Algebra.adjoin k {single (1 : ℝ) (1 : κ), single 1 1 + single 1 1 ^ 3 + single 1 1 ^ 4 * h₀} ≤
      (chart k (single 1 1 * h₀)).model := by
  set x : HahnSeries ℝ κ := single 1 1
  have hx : x ∈ (chart k (x * h₀)).model := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hw : x * h₀ ∈ (chart k (x * h₀)).model := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  refine Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hx, Set.singleton_subset_iff.2 ?_⟩)
  rw [SetLike.mem_coe, show x + x ^ 3 + x ^ 4 * h₀ = x + x ^ 3 + x ^ 3 * (x * h₀) by ring]
  exact add_mem (add_mem hx (pow_mem hx 3)) (mul_mem (pow_mem hx 3) hw)

/-- The element `ζ = 1 + x h_0` is a unit of the ring of the chart, and `x^2 ζ` has `|x^2 ζ| < 1`. -/
theorem isUnitIn_zeta :
    IsUnitIn (chart k (single (1 : ℝ) (1 : κ) * h₀)).ring (1 + single 1 1 * h₀) ∧
      absVal (single (1 : ℝ) (1 : κ) ^ 2 * (1 + single 1 1 * h₀)) < 1 := by
  set x : HahnSeries ℝ κ := single 1 1
  have hw1 : absVal (x * h₀) < 1 :=
    (absVal_zeta_sub_one_le hh1 hhx).trans_lt (pow_lt_one₀ zero_le absVal_x_lt_one two_ne_zero)
  have hA : ∀ a ∈ (chart k (x * h₀)).model, absVal a ≤ 1 := fun a ha =>
    absVal_le_one_of_mem absVal_x_lt_one.le hw1.le ha
  have hζ1 : absVal (1 + x * h₀) = 1 :=
    (absVal.map_add_eq_of_lt_left (hw1.trans_eq (map_one _).symm)).trans (map_one _)
  refine ⟨(isUnitIn_localRing_iff hA).2 ⟨mem_localRing_of_mem (add_mem (one_mem _)
    (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))), hζ1⟩, ?_⟩
  rw [map_mul, hζ1, mul_one, map_pow]
  exact pow_lt_one₀ zero_le absVal_x_lt_one two_ne_zero

/-- **Example 14.4.7, Step 4**, `p ≠ 2`: `ψ = y^2 - x^2 = x^4 ζ (2 + x^2 ζ)` is a unit of the chart times `x^4`. -/
theorem isMonomial_psi_of_two_ne_zero (h2 : (2 : k) ≠ 0) :
    IsMonomial (chart k (single (1 : ℝ) (1 : κ) * h₀))
      ((single 1 1 + single 1 1 ^ 3 + single 1 1 ^ 4 * h₀) ^ 2 - single 1 1 ^ 2) := by
  set x : HahnSeries ℝ κ := single 1 1
  obtain ⟨hζ, hlt⟩ := isUnitIn_zeta hh1 hhx
  have hw1 : absVal (x * h₀) < 1 :=
    (absVal_zeta_sub_one_le hh1 hhx).trans_lt (pow_lt_one₀ zero_le absVal_x_lt_one two_ne_zero)
  have hA : ∀ a ∈ (chart k (x * h₀)).model, absVal a ≤ 1 := fun a ha =>
    absVal_le_one_of_mem absVal_x_lt_one.le hw1.le ha
  have h2Ω : absVal (2 : HahnSeries ℝ κ) = 1 := by
    simpa only [map_ofNat] using AbhyankarPoint.absVal_algebraMap (κ := κ) h2
  have hu : IsUnitIn (chart k (x * h₀)).ring (2 + x ^ 2 * (1 + x * h₀)) := by
    refine (isUnitIn_localRing_iff hA).2 ⟨mem_localRing_of_mem (add_mem ?_ (mul_mem
      (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) 2) (add_mem (one_mem _)
        (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))))), ?_⟩
    · simp
    · rw [absVal.map_add_eq_of_lt_left (hlt.trans_eq h2Ω.symm), h2Ω]
  refine ⟨(1 + x * h₀) * (2 + x ^ 2 * (1 + x * h₀)), isUnitIn_mul hζ hu, fun _ => 4, ?_⟩
  show _ = _ * ∏ _i : Fin 1, x ^ (4 : ℤ)
  rw [Fin.prod_univ_one, zpow_ofNat]
  ring

/-- **Example 14.4.7, Step 4**, `p = 2`: `ψ = y^2 - x^2 = x^6 ζ^2` is a unit of the chart times `x^6`. -/
theorem isMonomial_psi_of_two_eq_zero (h2 : (2 : k) = 0) :
    IsMonomial (chart k (single (1 : ℝ) (1 : κ) * h₀))
      ((single 1 1 + single 1 1 ^ 3 + single 1 1 ^ 4 * h₀) ^ 2 - single 1 1 ^ 2) := by
  set x : HahnSeries ℝ κ := single 1 1
  have hζ := (isUnitIn_zeta hh1 hhx).1
  have h2Ω : (2 : HahnSeries ℝ κ) = 0 := by
    rw [← map_ofNat (algebraMap k (HahnSeries ℝ κ)) 2, h2, map_zero]
  refine ⟨(1 + x * h₀) ^ 2, by rw [sq]; exact isUnitIn_mul hζ hζ, fun _ => 6, ?_⟩
  show _ = _ * ∏ _i : Fin 1, x ^ (6 : ℤ)
  rw [Fin.prod_univ_one, zpow_ofNat]
  linear_combination (x ^ 4 * (1 + x * h₀)) * h2Ω

end Example

end Singularity.Monomialization
