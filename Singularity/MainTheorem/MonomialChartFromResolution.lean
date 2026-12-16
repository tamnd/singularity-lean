/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.MonomialFromResolution
import Singularity.MainTheorem.SmallDimTwoOmega
import Singularity.Monomialization.Chart.FromRegular

/-!
# Monomial charts from resolution

Proposition 17.2.13 of Volume 10 of the handbook. Let `k` be perfect and let `K` be a function
field in `Ω` of transcendence degree `n`. Assume property (a) of Proposition 17.2.13 in dimension
`n` (`ResolvesIntegralAffine`), and property (b) in dimension `n` (`ResolvesDivisors`) or
`rr(K) = 1`. Then `K` has a monomial chart.

## Main results

* `Monomialization.order_eq_sum_of_eq_mul_prod`: the order of a unit times a Laurent monomial.
* `Monomialization.exists_isMonomialChart_of_resolves`: Proposition 17.2.13.

## The proof

Step 1: let `r = rr(K)` and `s = s(K)`. Choose `f_1, ..., f_r ∈ K` with `ℚ`-independent values,
and `g_1, ..., g_s ∈ K` with `|g_l| ≤ 1` and algebraically independent residues. Choose an affine
model `A ⊆ V` of `K`, where `V` is the valuation ring of `|·|` on `K`, containing the `g_l` and an
element `π` with `0 < |π| < 1`. Steps 2 and 3 (`exists_monomial_of_resolves`) give an affine model
`B ⊇ A` in `V` whose local ring `R` at the centre of `V` is regular, with a regular system of
parameters `u` in which each `f_j` is a unit times a Laurent monomial, if property (b) holds. The
ring `R` is the ring `R_B` of `Ω`. A unit of `R_B` has value `1`, so the value of `f_j` is an
integral combination of the values of `u`; these span a `ℚ`-space of dimension at least `r`. If
instead `r = 1`, the element `π` lies in the maximal ideal of `R`, so some member of `u` has a
non-zero value. Steps 4 and 5 (`exists_isMonomialChart_of_isRegularSystemOfParameters`) give the
monomial chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Cardinal IsLocalRing

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The order of a unit times a Laurent monomial: if `|w| = 1` and `w ∏ g_i ^ e_i ≠ 0`, then
its order is `∑ e_i ord(g_i)`. -/
theorem order_eq_sum_of_eq_mul_prod {ι : Type*} (t : Finset ι) (g : ι → HahnSeries ℝ κ)
    (e : ι → ℤ) {w f : HahnSeries ℝ κ} (hw : absVal w = 1) (hf : f = w * ∏ i ∈ t, g i ^ e i)
    (hf0 : f ≠ 0) : f.order = ∑ i ∈ t, (e i : ℝ) * (g i).order := by
  have hlog (x : HahnSeries ℝ κ) : Real.log (absVal x) = -x.order := by
    by_cases h0 : x = 0
    · simp [h0]
    rw [absVal_of_ne_zero h0, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp]
  subst hf
  have hne := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hf0)
  have h := hlog (w * ∏ i ∈ t, g i ^ e i)
  rw [map_mul, map_prod, hw, one_mul, NNReal.coe_prod,
    Real.log_prod fun i hi => NNReal.coe_ne_zero.2 ((map_ne_zero absVal).2 (hne i hi))] at h
  simp only [map_zpow₀, NNReal.coe_zpow, Real.log_zpow, hlog, mul_neg, Finset.sum_neg_distrib,
    neg_inj] at h
  exact h.symm

/-- **Proposition 17.2.13** (monomial charts from resolution). Let `k` be perfect and let `K` be
a function field in `Ω` of transcendence degree `n`. Assume property (a) of Proposition 17.2.13
in dimension `n`, and property (b) in dimension `n` or `rr(K) = 1`. Then `K` has a monomial
chart. -/
theorem exists_isMonomialChart_of_resolves [PerfectField k] {n : ℕ}
    (ha : ResolvesIntegralAffine k n) {K : IntermediateField k (HahnSeries ℝ κ)}
    (hK : IsFunctionFieldIn K) (hn : Algebra.trdeg k K = n)
    (hb : ResolvesDivisors k n ∨ ratRank K = 1) : ∃ C : Chart k κ, IsMonomialChart K C := by
  classical
  -- Step 1: values `f_j`, residues `g_l` and an element `π` with `0 < |π| < 1`.
  obtain ⟨hr, hs, -⟩ := ratRank_add_residueTrdeg_le hK.1
  obtain ⟨r, hr'⟩ := Cardinal.lt_aleph0.1 hr
  obtain ⟨s, hs'⟩ := Cardinal.lt_aleph0.1 hs
  obtain ⟨Γ, hΓ, hΓi, hΓr⟩ := exists_linearIndependent_ratRank K
  have : Finite Γ := Cardinal.lt_aleph0_iff_finite.1 (hΓr ▸ hr)
  let : Fintype Γ := Fintype.ofFinite Γ
  choose f hfK hf0 hfo using hΓ
  obtain ⟨T, w, hwK, hwi, hTs⟩ := exists_algebraicIndependent_residueTrdeg K
  obtain ⟨eT⟩ : Nonempty (T ≃ Fin s) := Cardinal.mk_eq_nat_iff.1 (hTs.symm.trans hs')
  choose g hg hgw using hwK
  obtain ⟨π, hπK, hπ0, hπ1⟩ := hK.exists_absVal_lt_one
  -- An affine model `A ⊆ V` containing `π` and the `g_l`.
  obtain ⟨AΩ, hAΩ⟩ := exists_isAffineModelIn hK.1
  obtain ⟨A', hA', hA'V⟩ := IsAffineModelIn.exists_comap hAΩ
  let S : Finset K := insert ⟨π, hπK⟩ (Finset.univ.image fun l : Fin s =>
    (⟨g (eT.symm l), (hg _).1⟩ : K))
  let A : Subalgebra k K := A' ⊔ Algebra.adjoin k (S : Set K)
  have hA : IsAffineModel A := by
    refine ⟨hA'.1.sup (Subalgebra.fg_adjoin_finset S), ?_⟩
    have : IsFractionRing A' K := hA'.2
    refine IsFractionRing.of_field A K fun z => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A') z
    exact ⟨⟨a, le_sup_left (a := A') a.2⟩, ⟨b, le_sup_left (a := A') b.2⟩, rfl⟩
  let W : Subalgebra k K :=
    { (valuationSubringIn K).toSubring with
      algebraMap_mem' := fun c => hA'V _ (A'.algebraMap_mem c) }
  have hAW : A ≤ W := sup_le (fun a ha => hA'V a ha) (Algebra.adjoin_le fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact mem_valuationSubringIn.2 hπ1.le
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact mem_valuationSubringIn.2 (hg _).2)
  have hSA {x : K} (hx : x ∈ S) : x ∈ A := le_sup_right (a := A') (Algebra.subset_adjoin hx)
  -- The finite set `Ψ` of the `f_j`, used if property (b) holds.
  let Ψ : Finset K := Finset.univ.image fun γ : Γ => (⟨f γ γ.2, hfK γ γ.2⟩ : K)
  obtain ⟨Ψ', hΨ', hb', hr1⟩ : ∃ Ψ' : Finset K, Ψ' ⊆ Ψ ∧ (ResolvesDivisors k n ∨ Ψ' = ∅) ∧
      (ratRank K = 1 ∨ Ψ' = Ψ) := by
    rcases hb with hb | hb
    · exact ⟨Ψ, subset_rfl, Or.inl hb, Or.inr rfl⟩
    · exact ⟨∅, Finset.empty_subset _, Or.inr rfl, Or.inl hb⟩
  have hΨ0 : ∀ ψ ∈ Ψ', ψ ≠ 0 := fun ψ hψ h0 => by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 (hΨ' hψ)
    exact hf0 γ γ.2 (congrArg Subtype.val h0)
  -- Steps 2 and 3.
  obtain ⟨B, R, hAB, hB, hBV, hR, hreg, u, hu, hmon⟩ := exists_monomial_of_resolves ha hn
    (valuationSubringIn K) A hA (fun a ha => hAW ha) Ψ' hΨ0 hb'
  have : IsFractionRing B K := hB.2
  have hBV' : ∀ b : B, (b : K) ∈ valuationSubringIn K := fun b => hBV b b.2
  -- The ring `R` is the ring `R_B` of `Ω`.
  have hBm := isAffineModelIn_map hB hBV
  have hBmA := hBm.2.2.2
  have : IsLocalRing (localRing (B.map K.val)) := isLocalRing_localRing hBmA
  have hmemR (x : K) : x ∈ R ↔ (x : HahnSeries ℝ κ) ∈ localRing (B.map K.val) := by
    rw [← SetLike.mem_coe, hR, ← coe_centerRing (valuationSubringIn K) hBV']
    exact mem_centerRing_iff hBV'
  let φ : R →+* localRing (B.map K.val) :=
    { toFun := fun x => ⟨((x : K) : HahnSeries ℝ κ), (hmemR x).1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b h => Subtype.ext (Subtype.ext
      (by have h' := congrArg Subtype.val h; exact h')),
      fun y => ?_⟩
    let x : K := ⟨y, hBm.localRing_subset y.2⟩
    exact ⟨⟨x, (hmemR x).2 y.2⟩, rfl⟩
  let e := RingEquiv.ofBijective φ hφ
  have hu' := hu.map_ringEquiv e
  set u' := u.map e.toEquiv.toEmbedding
  set M := Submodule.span ℚ (Set.range fun x : u' =>
    ((x : localRing (B.map K.val)) : HahnSeries ℝ κ).order)
  have : FiniteDimensional ℚ M := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  -- Steps 4 and 5.
  have hS : r ≤ Module.finrank ℚ M := by
    rcases hr1 with hr1 | rfl
    · -- If `rr(K) = 1`, some member of `u` has a non-zero value.
      have hr1' : r = 1 := by exact_mod_cast hr'.symm.trans hr1
      subst hr1'
      refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
      have hM : M = ⊥ := Submodule.finrank_eq_zero.1 h0
      have hy0 : ∀ y ∈ (u' : Set (localRing (B.map K.val))), y = 0 := fun y hy => by
        have hyo : ((y : localRing (B.map K.val)) : HahnSeries ℝ κ).order = 0 := by
          have hyM : _ ∈ M := Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
          rw [hM] at hyM
          exact (Submodule.mem_bot ℚ).1 hyM
        have hym : y ∈ maximalIdeal (localRing (B.map K.val)) := hu'.1 ▸ Ideal.subset_span hy
        by_contra hy0
        have hy0' : ((y : localRing (B.map K.val)) : HahnSeries ℝ κ) ≠ 0 :=
          fun h => hy0 (Subtype.ext h)
        exact ((mem_maximalIdeal _).1 hym) ((isUnit_localRing_iff hBmA).2
          (by rw [absVal_of_ne_zero hy0', hyo]; simp))
      have hπR : π ∈ localRing (B.map K.val) :=
        mem_localRing_of_mem (A := B.map K.val)
          ⟨⟨π, hπK⟩, hAB (hSA (Finset.mem_insert_self _ _)), rfl⟩
      have hπm : (⟨π, hπR⟩ : localRing (B.map K.val)) ∈ maximalIdeal (localRing (B.map K.val)) :=
        (mem_maximalIdeal _).2 fun h => hπ1.ne ((isUnit_localRing_iff hBmA).1 h)
      rw [← hu'.1, Ideal.span_eq_bot.2 hy0] at hπm
      exact hπ0 (congrArg Subtype.val ((Submodule.mem_bot _).1 hπm))
    · -- Otherwise the values of the `f_j` lie in the span of the values of `u`.
      have hxM (x : R) (hx : x ∈ u) : ((x : K) : HahnSeries ℝ κ).order ∈ M :=
        Submodule.subset_span ⟨⟨e x, Finset.mem_map_of_mem _ hx⟩, rfl⟩
      have hΓM : Γ ⊆ M := fun γ hγ => by
        obtain ⟨w, c, hψ⟩ := hmon ⟨f γ hγ, hfK γ hγ⟩
          (Finset.mem_image.2 ⟨⟨γ, hγ⟩, Finset.mem_univ _, rfl⟩)
        have hψ' := congrArg K.val hψ
        change f γ hγ = _ at hψ'
        rw [map_mul, map_prod] at hψ'
        simp only [map_zpow₀] at hψ'
        have hw1 : absVal (((w : R) : K) : HahnSeries ℝ κ) = 1 :=
          (isUnit_localRing_iff hBmA).1 (w.isUnit.map e)
        rw [← hfo γ hγ, order_eq_sum_of_eq_mul_prod u (fun x : R => ((x : K) : HahnSeries ℝ κ))
          c hw1 hψ' (hf0 γ hγ)]
        refine Submodule.sum_mem M fun x hx => ?_
        rw [show (c x : ℝ) * ((x : K) : HahnSeries ℝ κ).order =
          (c x : ℚ) • ((x : K) : HahnSeries ℝ κ).order by rw [Rat.smul_def]; push_cast; rfl]
        exact M.smul_mem _ (hxM x hx)
      have h := (rank_span_set hΓi).symm.trans_le (Submodule.rank_mono (Submodule.span_le.2 hΓM))
      rw [← hΓr, hr', ← Module.finrank_eq_rank] at h
      exact_mod_cast h
  obtain ⟨C, -, hC⟩ := exists_isMonomialChart_of_isRegularSystemOfParameters hBm hu' hr' hs' hS
    (fun l => g (eT.symm l))
    (fun l => mem_localRing_of_mem (A := B.map K.val) ⟨⟨g (eT.symm l), (hg _).1⟩,
      hAB (hSA (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l)))), rfl⟩)
    (by
      rw [show (fun l => residue (g (eT.symm l))) = w ∘ eT.symm from funext fun l => hgw _]
      exact hwi.comp _ eT.symm.injective)
  exact ⟨C, hC⟩

end Singularity.Monomialization
