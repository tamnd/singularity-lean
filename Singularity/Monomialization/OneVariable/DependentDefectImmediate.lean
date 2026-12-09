/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Examples.KuhlmannInvariants
import Singularity.Monomialization.OneVariable.DependentDefectExample

/-!
# A dependent Artin-Schreier defect extension, the defect of step 3

Example 16.1.5 of Volume 10 of the handbook, the rest of step 3. Let `E_0`, `H = k((u^{ℤ[1/p]}))` and `s` be as in `OneVariable/DependentDefectExample.lean`, which proves that `ψ_s = X^p - uX - u^{-1}` is the minimal polynomial of `s` over `E_0^h`. Here:

* `ψ_s` is separable, since `ψ_s' = -u ≠ 0`, so `s` is separable over `E_0^h` (`isSeparable_of_absVal_sub`, `isSeparable_kuhlmannS`), and `[E_0^h(s) : E_0^h] = p` (`finrank_adjoin_of_absVal_sub`, `finrank_adjoin_kuhlmannS`).
* `E_0^h(s)` lies in `H`, so its value group is `ℤ[1/p]` and its residue field is `k`, and `E_0^h(s)/E_0^h` is immediate (`isImmediate_adjoin_of_mem_kuhlmannH`, `isImmediate_adjoin_kuhlmannS`). Its defect is `p` (`defect_adjoin_kuhlmannS`).

The immediacy comes from a criterion for the Hahn field `k((t^G))` inside `Ω`, for any subgroup `G` of `ℝ` (`hahnField`, `mem_hahnField_iff`, `isImmediate_of_forall_mem_hahnField`): if `K ⊆ L ⊆ k((t^G))` and every `g ∈ G` is the order of some `c ∈ K`, then `L/K` is immediate. Step 4 uses it again for `G = ℤ[1/p] + ℤ/(p - 1)`.

## Main definitions

* `hahnField k κ G`: the Hahn field `k((t^G))` as a subfield of `Ω = κ((t^ℝ))`.

## Main results

* `isImmediate_of_forall_mem_hahnField`: the immediacy criterion.
* `isSeparable_kuhlmannS`, `finrank_adjoin_kuhlmannS`, `isImmediate_adjoin_kuhlmannS` and `defect_adjoin_kuhlmannS`: Example 16.1.5, step 3: `E_0^h(s)/E_0^h` is separable and immediate of degree `p`, so its defect is `p`.

## Choices

The value group of `E_0` is fact 2 of Example 16.1.2 (`valueGroup_kuhlmannBase`), and `E_0^h ⊆ H` is fact 3 (`kuhlmannBaseHenselization`); both need `Ω` algebraically closed. The book computes the defect by the fundamental equality; here the defect is `[L : K]/(e f)` (`defect`, Definition 4.4.2), and immediacy gives `e = f = 1`.

## What is not proved

Steps 4 and 5 of Example 16.1.5. Fact 4 of Example 16.1.2 is a hypothesis.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase

section HahnField

variable (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

/-- The embedding `k((t^G)) → Ω = κ((t^ℝ))` for a subgroup `G` of `ℝ`: exponents in `G` are read in `ℝ` and coefficients are mapped by `k → κ`. -/
noncomputable def hahnEmbedding (G : AddSubgroup ℝ) : HahnSeries G k →+* HahnSeries ℝ κ :=
  (mapCoeff (algebraMap k κ)).comp
    (embDomainRingHom G.subtype G.subtype_injective fun _ _ => id Iff.rfl)

/-- The Hahn field `k((t^G))` as a subfield of `Ω`, the image of `hahnEmbedding`. -/
noncomputable def hahnField (G : AddSubgroup ℝ) : IntermediateField k (HahnSeries ℝ κ) :=
  { (hahnEmbedding k κ G).fieldRange with
    algebraMap_mem' := fun c => ⟨HahnSeries.C c, by
      simp only [hahnEmbedding, RingHom.comp_apply, embDomainRingHom_C, mapCoeff_C,
        HahnSeries.algebraMap_apply]⟩ }

variable {k κ} {G : AddSubgroup ℝ}

/-- The coefficient of `t^g`, `g ∈ G`, of the image of `x` is the image of the coefficient of `x` at `g`. -/
theorem coeff_hahnEmbedding (x : HahnSeries G k) (g : G) :
    (hahnEmbedding k κ G x).coeff g = algebraMap k κ (x.coeff g) := by
  change algebraMap k κ ((embDomainRingHom G.subtype _ _ x).coeff (G.subtype g)) = _
  rw [embDomainRingHom_apply, embDomain_mk_coeff]

/-- The image of `x` is supported in `G`. -/
theorem coeff_hahnEmbedding_of_notMem (x : HahnSeries G k) {γ : ℝ} (hγ : γ ∉ G) :
    (hahnEmbedding k κ G x).coeff γ = 0 := by
  change algebraMap k κ ((embDomainRingHom G.subtype _ _ x).coeff γ) = 0
  rw [embDomainRingHom_apply, embDomain_of_notMem_range fun ⟨g, hg⟩ => hγ (hg ▸ g.2), map_zero]

/-- A series of `Ω` lies in `k((t^G))` if and only if each of its non-zero coefficients sits at an exponent in `G` and is the image of an element of `k`. -/
theorem mem_hahnField_iff {z : HahnSeries ℝ κ} :
    z ∈ hahnField k κ G ↔
      ∀ γ, z.coeff γ ≠ 0 → γ ∈ G ∧ z.coeff γ ∈ Set.range (algebraMap k κ) := by
  constructor
  · rintro ⟨x, rfl⟩ γ hγ
    by_cases hγ' : γ ∈ G
    · exact ⟨hγ', x.coeff ⟨γ, hγ'⟩, (coeff_hahnEmbedding x ⟨γ, hγ'⟩).symm⟩
    · exact (hγ (coeff_hahnEmbedding_of_notMem x hγ')).elim
  · intro hz
    have hr : ∀ γ, z.coeff γ ∈ Set.range (algebraMap k κ) := fun γ => by
      by_cases h0 : z.coeff γ = 0
      · exact ⟨0, by rw [h0, map_zero]⟩
      · exact (hz γ h0).2
    choose a ha using hr
    have hs : ∀ γ, a γ ≠ 0 → z.coeff γ ≠ 0 := fun γ hγ => by
      rw [← ha]
      exact (_root_.map_ne_zero _).2 hγ
    refine ⟨⟨fun g => a g, Set.isPWO_iff_exists_monotone_subseq.2 fun f hf => ?_⟩, ?_⟩
    · obtain ⟨g, hg⟩ := Set.isPWO_iff_exists_monotone_subseq.1 z.isPWO_support
        (fun n => (f n : ℝ)) fun n => (mem_support _ _).2 (hs _ (hf n))
      exact ⟨g, fun m n hmn => hg hmn⟩
    · ext γ
      by_cases hγ : γ ∈ G
      · exact (coeff_hahnEmbedding _ ⟨γ, hγ⟩).trans (ha γ)
      · rw [coeff_hahnEmbedding_of_notMem _ hγ]
        by_contra h0
        exact hγ (hz γ (Ne.symm h0)).1

/-- A non-zero element of `k((t^G))` has its order in `G`, and its leading coefficient is the image of an element of `k`. -/
theorem order_mem_of_mem_hahnField {z : HahnSeries ℝ κ} (hz : z ∈ hahnField k κ G) (hz0 : z ≠ 0) :
    z.order ∈ G ∧ ∃ a : k, algebraMap k κ a = z.coeff z.order :=
  mem_hahnField_iff.1 hz _ (mt coeff_order_eq_zero.1 hz0)

/-- `K(x) ⊆ k((t^G))` for a subfield `K ⊆ k((t^G))` and `x ∈ k((t^G))`. -/
theorem mem_hahnField_of_mem_adjoin {K : IntermediateField k (HahnSeries ℝ κ)}
    (hK : K ≤ hahnField k κ G) {x : HahnSeries ℝ κ} (hx : x ∈ hahnField k κ G) {y : HahnSeries ℝ κ}
    (hy : y ∈ IntermediateField.adjoin K {x}) : y ∈ hahnField k κ G :=
  (IntermediateField.adjoin_simple_le_iff.2 hx :
    IntermediateField.adjoin K {x} ≤ IntermediateField.extendScalars hK) hy

/-- **The immediacy criterion for a Hahn field.** Let `K ⊆ L` be subfields of `Ω` with `L ⊆ k((t^G))`, and let every `g ∈ G` be the order of some non-zero `c ∈ K`. Then `L/K` is immediate for the restriction of the absolute value of `Ω`: a non-zero `y ∈ L` has its order `g ∈ G` and its leading coefficient in `k`, so a multiple `c ∈ K` of an element of order `g` has `|y - c| < |y|` (Theorem 4.6.4(a)). -/
theorem isImmediate_of_forall_mem_hahnField {K : IntermediateField k (HahnSeries ℝ κ)}
    {L : IntermediateField K (HahnSeries ℝ κ)} (hL : ∀ y ∈ L, y ∈ hahnField k κ G)
    (hK : ∀ g ∈ G, ∃ c ∈ K, c ≠ 0 ∧ c.order = g) :
    IsImmediate K (absVal.valuationSubring.comap L.val.toRingHom) := by
  refine isImmediate_of_forall_exists_absVal_sub_lt fun y hy hy0 => ?_
  obtain ⟨hyo, a, ha⟩ := order_mem_of_mem_hahnField (hL y hy) hy0
  obtain ⟨c, hc, hc0, hco⟩ := hK _ hyo
  have hcL : c ∈ L := L.algebraMap_mem ⟨c, hc⟩
  obtain ⟨-, γ, hγ⟩ := order_mem_of_mem_hahnField (hL c hcL) hc0
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hγ
    exact mt coeff_order_eq_zero.1 hc0 hγ.symm
  have hcoeff : ∀ j, (algebraMap k (HahnSeries ℝ κ) (a / γ) * c).coeff j =
      algebraMap k κ (a / γ) * c.coeff j := fun j => by
    rw [HahnSeries.algebraMap_apply, C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨algebraMap k (HahnSeries ℝ κ) (a / γ) * c,
    mul_mem (IntermediateField.algebraMap_mem _ _) hc,
    absVal_sub_lt_of_coeff_eq hy0 (fun j hj => ?_) ?_⟩
  · rw [hcoeff, coeff_eq_zero_of_lt_order (by rw [hco]; exact hj), mul_zero]
  · rw [hcoeff, ← ha, ← hco, ← hγ, ← map_mul, div_mul_cancel₀ _ hγ0]

end HahnField

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] {u s : HahnSeries ℝ κ}

omit hp [CharP k p] [PerfectRing k p] in
/-- `H = k((u^{ℤ[1/p]}))` is the Hahn field `k((t^G))` for `G = ℤ[1/p]`. -/
theorem mem_hahnField_zInvP_iff {z : HahnSeries ℝ κ} :
    z ∈ hahnField k κ (zInvP p) ↔ z ∈ kuhlmannH k κ p :=
  mem_hahnField_iff.trans mem_kuhlmannH_iff.symm

/-- Example 16.1.2, fact 3, for `Ω` algebraically closed: `E_0^h ⊆ H`. -/
theorem henselizationIn_kuhlmannBase_le_hahnField [IsAlgClosed (HahnSeries ℝ κ)] :
    henselizationIn (kuhlmannBase k κ p) ≤ hahnField k κ (zInvP p) := fun _ hz =>
  mem_hahnField_zInvP_iff.2 (kuhlmannBaseHenselization (k := k) (κ := κ) (p := p) hz)

/-- Example 16.1.2, fact 2, for `Ω` algebraically closed: every `g ∈ ℤ[1/p]` is the order of a non-zero element of `E_0`. -/
theorem exists_mem_kuhlmannBase_order_eq [IsAlgClosed (HahnSeries ℝ κ)] {g : ℝ}
    (hg : g ∈ zInvP p) : ∃ c ∈ kuhlmannBase k κ p, c ≠ 0 ∧ c.order = g := by
  rw [← valueGroup_kuhlmannBase (k := k) (κ := κ), mem_valueGroup] at hg
  exact hg

/-- Example 16.1.5, step 3, immediacy, for any element of `H`: let `Ω` be algebraically closed. For `x ∈ H` the extension `E_0^h(x)/E_0^h` is immediate, since `E_0^h(x) ⊆ H` (fact 3). -/
theorem isImmediate_adjoin_of_mem_kuhlmannH [IsAlgClosed (HahnSeries ℝ κ)]
    {x : HahnSeries ℝ κ} (hx : x ∈ kuhlmannH k κ p) :
    IsImmediate (henselizationIn (kuhlmannBase k κ p)) (absVal.valuationSubring.comap
      (IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p)) {x}).val.toRingHom) :=
  isImmediate_of_forall_mem_hahnField
    (fun _ hy => mem_hahnField_of_mem_adjoin henselizationIn_kuhlmannBase_le_hahnField
      (mem_hahnField_zInvP_iff.2 hx) hy)
    fun _ hg => by
      obtain ⟨c, hc, hc0, hco⟩ := exists_mem_kuhlmannBase_order_eq (k := k) (κ := κ) hg
      exact ⟨c, le_henselizationIn _ hc, hc0, hco⟩

/-- If `|s - c| > 1` for every `c ∈ E_0^h`, then `s ∉ E_0^h`. -/
theorem notMem_of_absVal_sub
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c)) :
    s ∉ henselizationIn (kuhlmannBase k κ p) := fun h => by
  have h1 := hsc s h
  rw [sub_self, map_zero] at h1
  exact (not_lt.2 zero_le_one) h1

variable [CharP κ p]

/-- Example 16.1.5, step 3: for `Ω` algebraically closed, if `s^p = u^{-1} + us` and `|s - c| > 1` for every `c ∈ E_0^h`, then `s` is integral over `E_0^h`. -/
theorem isIntegral_of_absVal_sub [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c)) :
    IsIntegral (henselizationIn (kuhlmannBase k κ p)) s := by
  by_contra h
  have h1 := natDegree_minpoly_of_absVal_sub hu hs hsc
  rw [minpoly.eq_zero h, natDegree_zero] at h1
  exact hp.out.ne_zero h1.symm

/-- **Example 16.1.5, step 3, the degree.** For `Ω` algebraically closed, if `s^p = u^{-1} + us` and `|s - c| > 1` for every `c ∈ E_0^h`, then `[E_0^h(s) : E_0^h] = p`. -/
theorem finrank_adjoin_of_absVal_sub [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c)) :
    Module.finrank (henselizationIn (kuhlmannBase k κ p))
      (IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p)) {s}) = p := by
  rw [IntermediateField.adjoin.finrank (isIntegral_of_absVal_sub hu hs hsc),
    natDegree_minpoly_of_absVal_sub hu hs hsc]

/-- **Example 16.1.5, step 3, separability.** For `Ω` algebraically closed, if `s^p = u^{-1} + us` and `|s - c| > 1` for every `c ∈ E_0^h`, then `s` is separable over `E_0^h`: its minimal polynomial `ψ_s = X^p - uX - u^{-1}` has the derivative `-u ≠ 0`. -/
theorem isSeparable_of_absVal_sub [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c)) :
    IsSeparable (henselizationIn (kuhlmannBase k κ p)) s := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  rw [IsSeparable, ← Polynomial.separable_map (algebraMap _ (HahnSeries ℝ κ)),
    minpoly_of_absVal_sub hu hs hsc, separable_def]
  have hd : derivative (X ^ p - (Polynomial.C u * X + Polynomial.C u⁻¹) :
      (HahnSeries ℝ κ)[X]) = -Polynomial.C u := by
    simp [derivative_X_pow, CharP.cast_eq_zero]
  rw [hd]
  exact ⟨0, -Polynomial.C u⁻¹, by
    rw [zero_mul, zero_add, neg_mul_neg, ← Polynomial.C_mul, inv_mul_cancel₀ hu0, Polynomial.C_1]⟩

omit [CharP κ p] in
/-- **Example 16.1.5, step 3, immediacy.** Let `Ω` be algebraically closed. Then `E_0^h(s)/E_0^h` is immediate for the series `s` of step 1: `E_0^h(s) ⊆ H`, so its value group is `ℤ[1/p]` and its residue field is `k`. -/
theorem isImmediate_adjoin_kuhlmannS [IsAlgClosed (HahnSeries ℝ κ)] :
    IsImmediate (henselizationIn (kuhlmannBase k κ p)) (absVal.valuationSubring.comap
      (IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p))
        {kuhlmannS κ p}).val.toRingHom) :=
  isImmediate_adjoin_of_mem_kuhlmannH kuhlmannS_mem_kuhlmannH

/-- **Example 16.1.5, step 3, separability.** For `Ω` algebraically closed and given fact 4 of Example 16.1.2, the series `s` of step 1 is separable over `E_0^h`. -/
theorem isSeparable_kuhlmannS [IsAlgClosed (HahnSeries ℝ κ)] (hD : KuhlmannBaseDefect k κ p) :
    IsSeparable (henselizationIn (kuhlmannBase k κ p)) (kuhlmannS κ p) :=
  isSeparable_of_absVal_sub rfl kuhlmannS_pow (one_lt_absVal_kuhlmannS_sub hD)

/-- **Example 16.1.5, step 3, the degree.** For `Ω` algebraically closed and given fact 4 of Example 16.1.2, `[E_0^h(s) : E_0^h] = p` for the series `s` of step 1. -/
theorem finrank_adjoin_kuhlmannS [IsAlgClosed (HahnSeries ℝ κ)] (hD : KuhlmannBaseDefect k κ p) :
    Module.finrank (henselizationIn (kuhlmannBase k κ p))
      (IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p)) {kuhlmannS κ p}) = p :=
  finrank_adjoin_of_absVal_sub rfl kuhlmannS_pow (one_lt_absVal_kuhlmannS_sub hD)

/-- **Example 16.1.5, step 3, the defect.** For `Ω` algebraically closed and given fact 4 of Example 16.1.2, the extension `E_0^h(s)/E_0^h` has defect `p`: it is immediate of degree `p`, so `d = p/(e f) = p`. -/
theorem defect_adjoin_kuhlmannS [IsAlgClosed (HahnSeries ℝ κ)]
    (hD : KuhlmannBaseDefect k κ p) :
    defect (henselizationIn (kuhlmannBase k κ p)) (absVal.valuationSubring.comap
      (IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p))
        {kuhlmannS κ p}).val.toRingHom) = p := by
  have h := isImmediate_adjoin_kuhlmannS (k := k) (κ := κ) (p := p)
  rw [defect, h.1, h.2, finrank_adjoin_kuhlmannS hD]
  simp

end Singularity.Monomialization
