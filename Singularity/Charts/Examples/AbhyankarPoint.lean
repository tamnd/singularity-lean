/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Real.Irrational
import Singularity.Charts.GaussFlow
import Singularity.Charts.RadiusPos
import Singularity.Charts.Rescaled
import Singularity.Charts.ToricRefinement
import Singularity.Monomialization.Abhyankar.Gauss
import Singularity.Monomialization.Abhyankar.Inequality
import Singularity.Monomialization.Chart.EtaleDescent
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# A datum and a solution at an Abhyankar point

Steps 1 to 7 of Example 21.1.9 of Volume 10 of the handbook. Let `x = t` and `y = t^{√2}` in `Ω = κ((t^ℝ))`, so `K = k(x, y)` is the Abhyankar point E4, and let `u ∈ Ω` have order `√3`, as a Gauss element of radius `e^{-√3}` has.

* Step 1: `(x, y)` is a Gauss tuple over `k` (`isGaussTuple_xy`), and the chart `σ = (k[x, y]_{(x, y)}; x, y; ;)` is a monomial chart, so a regular local chart, of `K` (`isMonomialChart_sigma`).
* Step 2: every translation `α₁` along the monomial coordinate `x` of `σ` is tight at `1` and has radius `r(α₁) = 1` (`isTightAt_translation`, `radius_translation`).
* Step 3: `(x, y, u)` is a Gauss tuple over `k` (`isGaussTuple_xyu`), the chart `C₀ = (k[x, y, u]_{(x, y, u)}; x, y, u; ;)` is a monomial chart of `K(u) = k(x, y, u)` (`isMonomialChart_chart₀`), and `u` is not an adapted monomial of `C₀` (`not_isAdapted_u`).
* Step 4: `z = (y / x, y u / x³, x⁵ / (y² u))` gives a toric refinement `C` of `C₀` with exponent matrix `M = (1 1 1; 2 1 1; 1 3 2)` (`isToricRefinement_chart`), so `C` is a monomial chart of `K(u)` (`isMonomialChart_chart`).
* Step 5: `C` has monomial denominators over `k[x, y, u]` (`hasMonomialDenominators_chart`), and `x + y` and `u` are adapted monomials of `C` (`isAdapted_x_add_y`, `isAdapted_u`).
* Step 6: an isometric automorphism that fixes `k` and `a` and multiplies each of `x`, `y`, `u` by `1` or by some `1 + a_l` is stable at `C` (`isStableAt_chart`). This covers the flows `g'₁`, `g'₂` and `θ₁` of the book.
* Step 7: a translation `α'` of `K(u)` along `x` that fixes `y` and `u`, rescaled by `v = u`, maps `R` into `R[[X]]`, and `α'_u(z_j) / z_j ∈ R[[X]]` (`rescaled_mem_ring_chart`). This is clause (3b) of Statement C.

Step 8 is `Charts.Datum.Solution.IsSolution.c_eq_cap`.

## The general results

For a tuple `z` of nonzero elements of `Ω` with `|z_i| < 1` and `ℤ`-linearly independent orders, `monomialChart k z` is the chart `(k[z]_{(z)}; z; ;)`. It is a monomial chart of `k(z)` (`isMonomialChart_monomialChart`): every element of `k[z]` is `c + g` with `c ∈ k` and `|g| < 1`, which gives (C1) and (C3), and Abhyankar's inequality with `rr(k(z)) ≥ r` gives the rest. A translation along a monomial coordinate of it is norm-nonincreasing at `1` (`isNormNonincreasingAt_one`): the elements `g` with `|θ_m g| ≤ |g|` for all `m` are closed under products, and `|P(z)|` is the largest absolute value of a monomial of `P` (`Monomialization.absVal_aeval_eq_sup`), so the bound holds on `k[z]`, and then on `k(z)` by `HasseSchmidtMap.coeff_mul_pow_le_of_mul_eq`. An automorphism that multiplies each `z_i` by an element of `H(C, a)` of absolute value `1` that it fixes is stable at it (`isStableAt_monomialChart`), by Lemma 21.1.7(d) in the form `Charts.isStableAt_of_model_eq_adjoin`.

The parts of the example that construct the datum, namely the group laws, fullness, local monomialization at all embeddings and the existence of the torus flows, are not formalized here.
-/

open HahnSeries

universe u

namespace Singularity.Charts.AbhyankarPoint

open Monomialization Cardinal NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/- The `k`-algebra structure on `Ω` coming from `k → κ`, the one of `Chart`, rather than the one through power series. -/
attribute [local instance 2000] HahnSeries.instAlgebra

/-- A nonzero element of `k` has absolute value `1` in `Ω`. -/
theorem absVal_algebraMap {c : k} (hc : c ≠ 0) : absVal (algebraMap k (HahnSeries ℝ κ) c) = 1 := by
  rw [HahnSeries.algebraMap_apply]
  exact absVal_C ((map_ne_zero _).2 hc)

/-- A nonzero element of the subfield `k` of `Ω` has absolute value `1`. -/
theorem absVal_of_mem_bot {c : HahnSeries ℝ κ} (hc : c ∈ (⊥ : IntermediateField k (HahnSeries ℝ κ)))
    (hc0 : c ≠ 0) : absVal c = 1 := by
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hc
  exact absVal_algebraMap fun h => hc0 (by rw [h, map_zero])

section MonomialChart

variable {r : ℕ} {z : Fin r → HahnSeries ℝ κ}

variable (k) in
/-- The chart `(k[z]_{(z)}; z; ;)` with monomial coordinates `z`, built as the refinement of the chart `(k; z; ;)`. -/
noncomputable def monomialChart (z : Fin r → HahnSeries ℝ κ) : Chart k κ :=
  (⟨⊥, r, 0, 0, z, Fin.elim0, Fin.elim0⟩ : Chart k κ).refine z Fin.elim0

/-- The affine model of `monomialChart k z` is `k[z]`. -/
theorem model_monomialChart : (monomialChart k z).model = Algebra.adjoin k (Set.range z) := by
  change Algebra.adjoin k (((⊥ : Subalgebra k (HahnSeries ℝ κ)) : Set (HahnSeries ℝ κ)) ∪
    Set.range z) = _
  rw [Algebra.adjoin_union, Algebra.adjoin_eq, bot_sup_eq]

/-- The monomial coordinates `z_i` lie in the affine model of `monomialChart k z`. -/
theorem z_mem_model_monomialChart (i : Fin r) : z i ∈ (monomialChart k z).model :=
  z_mem_refine_model (C := ⟨⊥, r, 0, 0, z, Fin.elim0, Fin.elim0⟩) (w' := Fin.elim0) i

/-- If `|z_i| ≤ 1` for all `i`, then `|a| ≤ 1` on `k[z]`. -/
theorem absVal_le_one_of_mem_adjoin (hz : ∀ i, absVal (z i) ≤ 1) {a : HahnSeries ℝ κ}
    (ha : a ∈ Algebra.adjoin k (Set.range z)) : absVal a ≤ 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact hz i
  | algebraMap c =>
    rw [HahnSeries.algebraMap_apply]
    exact absVal_C_le_one _
  | add a b _ _ ha hb => exact absVal.map_add_le ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_le_one' ha hb

/-- If `|z_i| ≤ 1` for all `i`, then `|f| ≤ 1` on the ring of `monomialChart k z`. -/
theorem absVal_le_one_of_mem_ring (hz : ∀ i, absVal (z i) ≤ 1) {f : HahnSeries ℝ κ}
    (hf : f ∈ (monomialChart k z).ring) : absVal f ≤ 1 :=
  absVal_le_one_of_mem_localRing (A := (monomialChart k z).model)
    (fun a ha => absVal_le_one_of_mem_adjoin (k := k) (z := z) hz
    (by rw [← model_monomialChart]; exact ha)) hf

/-- If `|z_i| < 1` for all `i`, every element of `k[z]` is `c + g` with `c ∈ k` and `|g| < 1`. -/
theorem exists_eq_algebraMap_add (hz : ∀ i, absVal (z i) < 1) {a : HahnSeries ℝ κ}
    (ha : a ∈ Algebra.adjoin k (Set.range z)) :
    ∃ c : k, ∃ g, absVal g < 1 ∧ a = algebraMap k (HahnSeries ℝ κ) c + g := by
  have hc1 : ∀ c : k, absVal (algebraMap k (HahnSeries ℝ κ) c) ≤ 1 := fun c => by
    rw [HahnSeries.algebraMap_apply]
    exact absVal_C_le_one _
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact ⟨0, z i, hz i, by rw [map_zero, zero_add]⟩
  | algebraMap c => exact ⟨c, 0, by rw [map_zero]; exact zero_lt_one, (add_zero _).symm⟩
  | add a b _ _ iha ihb =>
    obtain ⟨c, g, hg, rfl⟩ := iha
    obtain ⟨c', g', hg', rfl⟩ := ihb
    exact ⟨c + c', g + g', absVal.map_add_lt hg hg', by rw [map_add]; ring⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨c, g, hg, rfl⟩ := iha
    obtain ⟨c', g', hg', rfl⟩ := ihb
    refine ⟨c * c', algebraMap k _ c * g' + g * algebraMap k _ c' + g * g',
      absVal.map_add_lt (absVal.map_add_lt ?_ ?_) ?_, by rw [map_mul]; ring⟩
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hc1 c)).trans_lt hg'
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hc1 c')).trans_lt hg
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hg'.le).trans_lt hg

/-- If `|z_i| < 1` for all `i`, the residue of an element of `k[z]` lies in `k`. -/
theorem residue_mem_range (hz : ∀ i, absVal (z i) < 1) {a : HahnSeries ℝ κ}
    (ha : a ∈ Algebra.adjoin k (Set.range z)) : residue a ∈ (algebraMap k κ).range := by
  obtain ⟨c, g, hg, rfl⟩ := exists_eq_algebraMap_add hz ha
  rw [residue_add, HahnSeries.algebraMap_apply, residue_C, residue_eq_zero_of_absVal_lt_one hg,
    add_zero]
  exact ⟨c, rfl⟩

/-- `ℤ`-linearly independent orders of the elements of `L` give `rr(L) ≥ r`. -/
theorem le_ratRank {L : IntermediateField k (HahnSeries ℝ κ)} (hzL : ∀ i, z i ∈ L)
    (hz0 : ∀ i, z i ≠ 0) (hord : LinearIndependent ℤ fun i => (z i).order) :
    (r : Cardinal) ≤ ratRank L := by
  set V := Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x}
  have hli : LinearIndependent ℚ fun i => (z i).order :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 hord
  have hli' : LinearIndependent ℚ fun i =>
      (⟨(z i).order, Submodule.subset_span ⟨z i, hzL i, hz0 i, rfl⟩⟩ : V) :=
    LinearIndependent.of_comp V.subtype hli
  have h := hli'.cardinal_le_rank
  rwa [mk_fin] at h

/-- **Example 21.1.9, Steps 1 and 3**, the chart. For nonzero `z_1, …, z_r ∈ Ω` with `|z_i| < 1` and `ℤ`-linearly independent orders, the chart `(k[z]_{(z)}; z; ;)` is a monomial chart of `k(z)`, with `r = rr(k(z)) = trdeg_k k(z)` and `s = 0`. -/
theorem isMonomialChart_monomialChart (hz0 : ∀ i, z i ≠ 0) (hz1 : ∀ i, absVal (z i) < 1)
    (hord : LinearIndependent ℤ fun i => (z i).order) :
    IsMonomialChart (IntermediateField.adjoin k (Set.range z)) (monomialChart k z) := by
  classical
  set L := IntermediateField.adjoin k (Set.range z)
  have hzL : ∀ i, z i ∈ L := fun i => IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  have hA1 : ∀ a ∈ Algebra.adjoin k (Set.range z), absVal a ≤ 1 := fun a ha =>
    absVal_le_one_of_mem_adjoin (fun i => (hz1 i).le) ha
  have hmodel : IsAffineModelIn L (monomialChart k z).model := by
    rw [model_monomialChart]
    refine ⟨⟨Finset.univ.image z, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fun a ha => IntermediateField.algebra_adjoin_le_adjoin k _ ha,
      fun f hf => exists_div_of_mem_adjoin hf, hA1⟩
  have hLfg : L.FG :=
    ⟨Finset.univ.image z, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  obtain ⟨hr, hs, hle⟩ := ratRank_add_residueTrdeg_le hLfg
  have htr : Algebra.trdeg k L ≤ (r : Cardinal) := by
    set s : Set L := (↑) ⁻¹' Set.range z
    have hs (f : L) : f ∈ IntermediateField.adjoin k s := by
      have h : (f : HahnSeries ℝ κ) ∈ (IntermediateField.adjoin k s).map L.val := by
        rw [IntermediateField.adjoin_map, IntermediateField.coe_val,
          Set.image_preimage_eq_of_subset fun w hw =>
            ⟨⟨w, IntermediateField.subset_adjoin k _ hw⟩, rfl⟩]
        exact f.2
      obtain ⟨b, hb, hbf⟩ := h
      rwa [← Subtype.ext hbf]
    have : Algebra.IsAlgebraic (Algebra.adjoin k s) L :=
      IntermediateField.isAlgebraic_adjoin_iff_top.1
        ⟨fun f => isAlgebraic_algebraMap (⟨f, hs f⟩ : IntermediateField.adjoin k s)⟩
    have hrange : Set.range z = ↑(Finset.univ.image z) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k s).trans
      ((mk_preimage_of_injective _ _ Subtype.val_injective).trans ?_)
    rw [hrange, Finset.coe_sort_coe, mk_coe_finset]
    exact_mod_cast Finset.card_image_le.trans (Finset.card_univ.trans (Fintype.card_fin r)).le
  have h1 := toNat_le_toNat (le_ratRank hzL hz0 hord) hr
  have h3 := toNat_le_toNat htr natCast_lt_aleph0
  rw [toNat_natCast] at h1 h3
  have hr' : (ratRank L).toNat = r := by omega
  have hs' : (residueTrdeg L).toNat = 0 := by omega
  have ht' : (Algebra.trdeg k L).toNat = r := by omega
  refine isMonomialChart_refine_of hmodel (fun j => j.elim0) (fun j => j.elim0)
    (fun a ha ha1 => ?_) ?_ ?_ ?_ hz1 hz0
    (fun i => isInCoordIdeal_z (C := monomialChart k z) i) hord (fun l => l.elim0)
    algebraicIndependent_empty_type (fun f hf => ?_)
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 ha
    have hc : c = 0 := by
      by_contra hc
      rw [absVal_algebraMap hc] at ha1
      exact lt_irrefl _ ha1
    rw [hc, map_zero]
    exact isInCoordIdeal_zero
  · change ((r + 0 + 0 : ℕ) : Cardinal) = _
    rw [add_zero, add_zero, ← cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0_of_fg hLfg), ht']
  · rw [← cast_toNat_of_lt_aleph0 hr, hr']
  · change ((0 : ℕ) : Cardinal) = _
    rw [← cast_toNat_of_lt_aleph0 hs, hs']
  · obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
    have ha' : a ∈ Algebra.adjoin k (Set.range z) := by rw [← model_monomialChart]; exact ha
    have hs' : s ∈ Algebra.adjoin k (Set.range z) := by rw [← model_monomialChart]; exact hs
    set F := IntermediateField.adjoin k
      (Set.range fun l : Fin 0 => residue (Fin.elim0 l : HahnSeries ℝ κ))
    have hF : ∀ b ∈ Algebra.adjoin k (Set.range z), residue b ∈ F := fun b hb => by
      obtain ⟨c, hc⟩ := residue_mem_range hz1 hb
      rw [← hc]
      exact F.algebraMap_mem c
    have hmem : residue (a / s) ∈ F := by
      rw [residue_div (hA1 a ha') hs1]
      exact F.div_mem (hF a ha') (hF s hs')
    exact isSeparable_algebraMap (⟨residue (a / s), hmem⟩ : F)

/-- A coordinate translation along a monomial coordinate `z_i` maps each coordinate `ξ` to `ξ + ξ X` or to `ξ`, so each coefficient of `α(ξ)` is `0` or `ξ`. -/
theorem seriesCoeff_coord_eq_zero_or {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    {i : Fin C.r} {α : L →ₐ[k] PowerSeries L} (hσ : IsRegularLocalChart L C)
    (h : IsCoordinateTranslation L C (Sum.inl i) α) (m : C.Idx) (e : ℕ) :
    seriesCoeff L α e (C.coord m) = 0 ∨ seriesCoeff L α e (C.coord m) = C.coord m := by
  by_cases hm : m = Sum.inl i
  · subst hm
    have hn : C.normalizer (Sum.inl i) = C.coord (Sum.inl i) := rfl
    rw [seriesCoeff, h.map_self, hn, ofAmbient_of_mem (hσ.coord_mem _), map_add,
      PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases e with _ | _ | e <;> simp
  · rw [seriesCoeff, h.map_other m hm, ofAmbient_of_mem (hσ.coord_mem _), PowerSeries.coeff_C]
    split_ifs <;> simp

/-- A coordinate translation along a monomial coordinate does not increase the absolute values of the coefficients of the coordinates. -/
theorem absVal_seriesCoeff_coord_le {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    {i : Fin C.r} {α : L →ₐ[k] PowerSeries L} (hσ : IsRegularLocalChart L C)
    (h : IsCoordinateTranslation L C (Sum.inl i) α) (m : C.Idx) (e : ℕ) :
    absVal (seriesCoeff L α e (C.coord m)) ≤ absVal (C.coord m) := by
  rcases seriesCoeff_coord_eq_zero_or hσ h m e with h0 | h0 <;> rw [h0]
  rw [map_zero]
  exact zero_le

/-- **Example 21.1.9, Step 2**, the lower bound, in general. Let `z` be nonzero with `ℤ`-linearly independent orders, and let `α` be a coordinate translation of `L = k(z)` with `|coeff_e α(z_i)| ≤ |z_i|` for all `i` and `e`. Then `α` is norm-nonincreasing at `1`. -/
theorem isNormNonincreasingAt_one (hz0 : ∀ i, z i ≠ 0)
    (hord : LinearIndependent ℤ fun i => (z i).order) {C : Chart k κ} {l : C.Idx}
    {α : IntermediateField.adjoin k (Set.range z) →ₐ[k]
      PowerSeries (IntermediateField.adjoin k (Set.range z))}
    (h : IsCoordinateTranslation (IntermediateField.adjoin k (Set.range z)) C l α)
    (hαz : ∀ i e, absVal (seriesCoeff _ α e (z i)) ≤ absVal (z i)) :
    IsNormNonincreasingAt (IntermediateField.adjoin k (Set.range z)) α 1 := by
  have hα : ∀ (c : k) m, h.toHasseSchmidtMap.coeff m (algebraMap k _ c) =
      if m = 0 then algebraMap k _ c else 0 := fun c m => by
    rw [HasseSchmidtMap.coeff_apply]
    change PowerSeries.coeff m (α (algebraMap k _ c)) = _
    rw [α.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  set L := IntermediateField.adjoin k (Set.range z)
  set θ := h.toHasseSchmidtMap
  set v := absVal.comap (algebraMap L (HahnSeries ℝ κ))
  have hzL : ∀ i, z i ∈ L := fun i => IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
  set z' : Fin r → L := fun i => ⟨z i, hzL i⟩
  have hv : ∀ g : L, v g = absVal (g : HahnSeries ℝ κ) := fun _ => rfl
  have hmul : ∀ a b : L, (∀ m, v (θ.coeff m a) ≤ v a) → (∀ m, v (θ.coeff m b) ≤ v b) →
      ∀ m, v (θ.coeff m (a * b)) ≤ v (a * b) := by
    intro a b ha hb m
    rw [θ.coeff_mul, map_mul]
    exact Valuation.map_sum_le v fun p _ => by rw [map_mul]; exact mul_le_mul' (ha _) (hb _)
  have hone : ∀ m, v (θ.coeff m 1) ≤ v 1 := fun m => by
    rw [θ.coeff_one]
    split_ifs <;> simp
  have hpow : ∀ a : L, (∀ m, v (θ.coeff m a) ≤ v a) → ∀ n : ℕ, ∀ m,
      v (θ.coeff m (a ^ n)) ≤ v (a ^ n) := by
    intro a ha n
    induction n with
    | zero => simpa using hone
    | succ n ih =>
      rw [pow_succ]
      exact hmul _ _ ih ha
  have hc : ∀ (c : k) m, v (θ.coeff m (algebraMap k L c)) ≤ v (algebraMap k L c) := by
    intro c m
    rw [hα]
    split_ifs <;> first | exact le_rfl | (rw [map_zero]; exact zero_le)
  have hz : ∀ i m, v (θ.coeff m (z' i)) ≤ v (z' i) := by
    intro i m
    have := hαz i m
    rw [seriesCoeff, ofAmbient_of_mem (hzL i)] at this
    exact this
  have hterm : ∀ (d : Fin r →₀ ℕ) (c : k) m,
      v (θ.coeff m (MvPolynomial.aeval z' (MvPolynomial.monomial d c))) ≤
        v (MvPolynomial.aeval z' (MvPolynomial.monomial d c)) := by
    intro d c
    rw [MvPolynomial.aeval_monomial]
    refine hmul _ _ (hc c) ?_
    rw [Finsupp.prod]
    exact Finset.prod_induction _ (fun g => ∀ m, v (θ.coeff m g) ≤ v g)
      (fun a b ha hb => hmul a b ha hb) hone fun i _ => hpow _ (hz i) _
  have hcoe : ∀ Q : MvPolynomial (Fin r) k,
      ((MvPolynomial.aeval z' Q : L) : HahnSeries ℝ κ) = MvPolynomial.aeval z Q := fun Q =>
    MvPolynomial.comp_aeval_apply z' L.val Q
  have hgauss := absVal_aeval_eq_sup (R := k) (fun c hc => absVal_algebraMap hc) hz0 hord
  have hpoly : ∀ (Q : MvPolynomial (Fin r) k) m,
      v (θ.coeff m (MvPolynomial.aeval z' Q)) ≤ v (MvPolynomial.aeval z' Q) := by
    intro Q m
    have hsum : MvPolynomial.aeval z' Q = ∑ d ∈ Q.support,
        MvPolynomial.aeval z' (MvPolynomial.monomial d (Q.coeff d)) := by
      conv_lhs => rw [Q.as_sum]
      exact map_sum _ _ _
    have key : ∀ d ∈ Q.support, v (θ.coeff m (MvPolynomial.aeval z'
        (MvPolynomial.monomial d (Q.coeff d)))) ≤ v (MvPolynomial.aeval z' Q) := fun d hd => by
      refine (hterm d _ m).trans ?_
      rw [hv, hv, hcoe, hcoe, MvPolynomial.aeval_monomial, map_mul, hgauss Q]
      simp only [Finsupp.prod, map_prod, map_pow]
      exact Finset.le_sup (f := fun d => absVal (algebraMap k (HahnSeries ℝ κ) (Q.coeff d)) *
        ∏ i ∈ d.support, absVal (z i) ^ d i) hd
    calc v (θ.coeff m (MvPolynomial.aeval z' Q))
        = v (∑ d ∈ Q.support, θ.coeff m (MvPolynomial.aeval z'
            (MvPolynomial.monomial d (Q.coeff d)))) := by rw [← map_sum, ← hsum]
      _ ≤ v (MvPolynomial.aeval z' Q) := Valuation.map_sum_le v key
  refine (h.isIsometricAt_iff 1).1 fun f m => ?_
  obtain ⟨a, ha, b, hb, hb0, hf⟩ := exists_div_of_mem_adjoin f.2
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ha
  obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).1 hb
  have hQ0 : MvPolynomial.aeval z' Q ≠ 0 := by
    intro h0
    apply hb0
    rw [← hcoe, h0]
    rfl
  refine θ.coeff_mul_pow_le_of_mul_eq hQ0 (Subtype.ext ?_)
    (fun m => by rw [one_pow, mul_one]; exact hpoly P m)
    (fun m => by rw [one_pow, mul_one]; exact hpoly Q m) m
  change (MvPolynomial.aeval z' Q : HahnSeries ℝ κ) * f = MvPolynomial.aeval z' P
  rw [hcoe, hcoe, hf]
  field_simp

/-- **Example 21.1.9, Step 2**, in general. A translation `α` along a monomial coordinate `z_i` of the chart `(k[z]_{(z)}; z; ;)` of `k(z)` is tight at `1`: it is norm-nonincreasing at `1`, and `|coeff_1 α(z_i)| = |z_i|`. -/
theorem isTightAt_one (hz0 : ∀ i, z i ≠ 0) (hz1 : ∀ i, absVal (z i) < 1)
    (hord : LinearIndependent ℤ fun i => (z i).order) {i : Fin r}
    {α : IntermediateField.adjoin k (Set.range z) →ₐ[k]
      PowerSeries (IntermediateField.adjoin k (Set.range z))}
    (h : IsCoordinateTranslation (IntermediateField.adjoin k (Set.range z)) (monomialChart k z)
      (Sum.inl i) α) :
    IsTightAt (IntermediateField.adjoin k (Set.range z)) α 1 := by
  have hσ := (isMonomialChart_monomialChart (k := k) hz0 hz1 hord).toIsRegularLocalChart
  refine ⟨isNormNonincreasingAt_one hz0 hord h fun j e =>
    absVal_seriesCoeff_coord_le hσ h (Sum.inl j) e,
    ⟨z i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩,
    fun h0 => hz0 i (congrArg Subtype.val h0), 1, le_rfl, ?_⟩
  change absVal (seriesCoeff _ α 1 ((monomialChart k z).coord (Sum.inl i))) * 1 ^ 1 =
    absVal ((monomialChart k z).coord (Sum.inl i))
  rw [h.seriesCoeff_one_coord hσ, one_pow, mul_one]
  rfl

/-- **Example 21.1.9, Step 6**, in general. Let `g` be an isometric automorphism of `Ω` that fixes `k` and every `a_l`, and let `g(z_i) = z_i ε_i` with `ε_i ∈ H(C, a)`, `|ε_i| = 1` and `g(ε_i) = ε_i`. Then `g` is stable at the chart `C = (k[z]_{(z)}; z; ;)` (`Charts.isStableAt_of_model_eq_adjoin` with `S = {z_i}`). -/
theorem isStableAt_monomialChart (hz0 : ∀ i, z i ≠ 0) {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g) (hk : FixesGround k g)
    (ha : ∀ l, g (a l) = a l) {ε : Fin r → HahnSeries ℝ κ}
    (hε : ∀ i, ε i ∈ chartHensel (monomialChart k z) a) (hε1 : ∀ i, absVal (ε i) = 1)
    (hgε : ∀ i, g (ε i) = ε i) (hgz : ∀ i, g (z i) = z i * ε i) :
    IsStableAt (monomialChart k z) a g :=
  isStableAt_of_model_eq_adjoin model_monomialChart hg hk ha
    (by rintro _ ⟨i, rfl⟩; exact ⟨ε i, hε i, hε1 i, hgε i, hgz i⟩) (by
      change ∀ i : Fin r, g (z i) / z i ∈ chartHensel (monomialChart k z) a
      intro i
      rw [hgz, mul_div_cancel_left₀ _ (hz0 i)]
      exact hε i)

end MonomialChart

section Coordinates

/-- `1`, `√2` and `√3` are linearly independent over `ℤ`. -/
theorem eq_zero_of_add_mul_sqrt {a b c : ℤ} (h : (a : ℝ) + b * √2 + c * √3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hirr3 : Irrational √3 := by simpa using Nat.prime_three.irrational_sqrt
  have hirr6 : Irrational (√2 * √3) := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 3 = ((6 : ℕ) : ℝ) by norm_num]
    refine irrational_sqrt_natCast_iff.2 ?_
    rintro ⟨n, hn⟩
    have : n ≤ 3 := by nlinarith
    interval_cases n <;> omega
  have hab : a * b = 0 := by
    by_contra hab
    have h' : ((2 * a * b : ℤ) : ℝ) * √2 = ((3 * c ^ 2 - a ^ 2 - 2 * b ^ 2 : ℤ) : ℝ) := by
      push_cast
      linear_combination ((a : ℝ) + b * √2 - c * √3) * h - (b : ℝ) ^ 2 * h2 + (c : ℝ) ^ 2 * h3
    exact (irrational_sqrt_two.intCast_mul (mul_ne_zero (mul_ne_zero two_ne_zero
      (left_ne_zero_of_mul hab)) (right_ne_zero_of_mul hab))).ne_int _ h'
  rcases mul_eq_zero.1 hab with rfl | rfl
  · rw [Int.cast_zero, zero_add] at h
    have hc : c = 0 := by
      by_contra hc
      refine (hirr6.intCast_mul hc).ne_int (-2 * b) ?_
      push_cast
      linear_combination √2 * h - (b : ℝ) * h2
    subst hc
    rw [Int.cast_zero, zero_mul, add_zero, mul_eq_zero] at h
    refine ⟨rfl, ?_, rfl⟩
    rcases h with h | h
    · exact_mod_cast h
    · exact absurd h irrational_sqrt_two.ne_zero
  · rw [Int.cast_zero, zero_mul, add_zero] at h
    have hc : c = 0 := by
      by_contra hc
      refine (hirr3.intCast_mul hc).ne_int (-a) ?_
      push_cast
      linear_combination h
    subst hc
    rw [Int.cast_zero, zero_mul, add_zero] at h
    exact ⟨by exact_mod_cast h, rfl, rfl⟩

/-- Bounds on `√2` and `√3`, enough to see the signs of the orders in Step 4. -/
theorem sqrt_bounds : 1.41 < √2 ∧ √2 < 1.42 ∧ 1.73 < √3 ∧ √3 < 1.74 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num),
    (Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- The order of a quotient is the difference of the orders. -/
theorem order_div {f g : HahnSeries ℝ κ} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f / g).order = f.order - g.order := by
  rw [div_eq_mul_inv, HahnSeries.order_mul hf (inv_ne_zero hg), order_inv hg, sub_eq_add_neg]

variable (κ) in
/-- The point `x = t` of Example 21.1.9. -/
noncomputable def x : HahnSeries ℝ κ :=
  single (1 : ℝ) (1 : κ)

variable (κ) in
/-- The point `y = t^{√2}` of Example 21.1.9. -/
noncomputable def y : HahnSeries ℝ κ :=
  single √2 (1 : κ)

variable (κ) in
/-- The tuple `(x, y)`, the monomial coordinates of the chart `σ`. -/
noncomputable def xy : Fin 2 → HahnSeries ℝ κ :=
  ![x κ, y κ]

/-- The tuple `(x, y, u)`, the monomial coordinates of the chart `C₀`. -/
noncomputable def xyu (u : HahnSeries ℝ κ) : Fin 3 → HahnSeries ℝ κ :=
  ![x κ, y κ, u]

/-- The coordinates `z = (y / x, y u / x³, x⁵ / (y² u))` of the toric refinement `C` of Step 4. -/
noncomputable def z (u : HahnSeries ℝ κ) : Fin 3 → HahnSeries ℝ κ :=
  ![y κ / x κ, y κ * u / x κ ^ 3, x κ ^ 5 / (y κ ^ 2 * u)]

/-- The exponent matrix `M` of Step 4: `x = z₁ z₂ z₃`, `y = z₁² z₂ z₃` and `u = z₁ z₂³ z₃²`. -/
def expMatrix : Matrix (Fin 3) (Fin 3) ℕ :=
  !![1, 1, 1; 2, 1, 1; 1, 3, 2]

variable {u : HahnSeries ℝ κ}

theorem order_x : (x κ).order = 1 :=
  order_single one_ne_zero

theorem order_y : (y κ).order = √2 :=
  order_single one_ne_zero

theorem x_ne_zero : x κ ≠ 0 :=
  single_ne_zero one_ne_zero

theorem y_ne_zero : y κ ≠ 0 :=
  single_ne_zero one_ne_zero

/-- An element of order `√3` is nonzero. -/
theorem ne_zero_of_order (hu : u.order = √3) : u ≠ 0 := by
  rintro rfl
  rw [HahnSeries.order_zero] at hu
  exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne hu

theorem xy_ne_zero : ∀ i, xy κ i ≠ 0 := by
  intro i
  fin_cases i
  exacts [x_ne_zero, y_ne_zero]

theorem absVal_xy_lt_one : ∀ i, absVal (xy κ i) < 1 := by
  intro i
  fin_cases i
  · change absVal (x κ) < 1
    exact absVal_lt_one_of_order_pos (by rw [order_x]; norm_num)
  · change absVal (y κ) < 1
    exact absVal_lt_one_of_order_pos (by rw [order_y]; exact Real.sqrt_pos.2 (by norm_num))

/-- The orders `1, √2` of `x, y` are `ℤ`-linearly independent. -/
theorem linearIndependent_order_xy : LinearIndependent ℤ fun i => (xy κ i).order := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, zsmul_eq_mul] at hg
  rw [show (xy κ 0).order = 1 from order_x, show (xy κ 1).order = √2 from order_y,
    mul_one] at hg
  obtain ⟨h0, h1, -⟩ := eq_zero_of_add_mul_sqrt (a := g 0) (b := g 1) (c := 0)
    (by rw [Int.cast_zero, zero_mul, add_zero]; exact hg)
  intro i
  fin_cases i
  exacts [h0, h1]

theorem xyu_ne_zero (hu : u.order = √3) : ∀ i, xyu u i ≠ 0 := by
  intro i
  fin_cases i
  exacts [x_ne_zero, y_ne_zero, ne_zero_of_order hu]

theorem absVal_xyu_lt_one (hu : u.order = √3) : ∀ i, absVal (xyu u i) < 1 := by
  intro i
  fin_cases i
  · change absVal (x κ) < 1
    exact absVal_lt_one_of_order_pos (by rw [order_x]; norm_num)
  · change absVal (y κ) < 1
    exact absVal_lt_one_of_order_pos (by rw [order_y]; exact Real.sqrt_pos.2 (by norm_num))
  · change absVal u < 1
    exact absVal_lt_one_of_order_pos (by rw [hu]; exact Real.sqrt_pos.2 (by norm_num))

/-- The orders `1, √2, √3` of `x, y, u` are `ℤ`-linearly independent. -/
theorem linearIndependent_order_xyu (hu : u.order = √3) :
    LinearIndependent ℤ fun i => (xyu u i).order := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, zsmul_eq_mul] at hg
  rw [show (xyu u 0).order = 1 from order_x, show (xyu u 1).order = √2 from order_y,
    show (xyu u 2).order = √3 from hu, mul_one] at hg
  obtain ⟨h0, h1, h2⟩ := eq_zero_of_add_mul_sqrt hg
  intro i
  fin_cases i
  exacts [h0, h1, h2]

theorem z_zero : z u 0 = y κ / x κ :=
  rfl

theorem z_one : z u 1 = y κ * u / x κ ^ 3 :=
  rfl

theorem z_two : z u 2 = x κ ^ 5 / (y κ ^ 2 * u) :=
  rfl

theorem z_ne_zero (hu : u.order = √3) : ∀ j, z u j ≠ 0 := by
  have hu0 := ne_zero_of_order hu
  have hx0 : x κ ≠ 0 := x_ne_zero
  have hy0 : y κ ≠ 0 := y_ne_zero
  intro j
  fin_cases j
  · exact div_ne_zero hy0 hx0
  · exact div_ne_zero (mul_ne_zero hy0 hu0) (pow_ne_zero 3 hx0)
  · exact div_ne_zero (pow_ne_zero 5 hx0) (mul_ne_zero (pow_ne_zero 2 hy0) hu0)

/-- `|z_j| < 1`: the orders of `z` are `√2 - 1`, `√2 + √3 - 3` and `5 - 2√2 - √3`, all positive. -/
theorem absVal_z_lt_one (hu : u.order = √3) : ∀ j, absVal (z u j) < 1 := by
  have hu0 := ne_zero_of_order hu
  have hx0 : x κ ≠ 0 := x_ne_zero
  have hy0 : y κ ≠ 0 := y_ne_zero
  obtain ⟨h1, h2, h3, h4⟩ := sqrt_bounds
  intro j
  fin_cases j <;> refine absVal_lt_one_of_order_pos ?_
  · change 0 < (y κ / x κ).order
    rw [order_div hy0 hx0, order_x, order_y]
    linarith
  · change 0 < (y κ * u / x κ ^ 3).order
    rw [order_div (mul_ne_zero hy0 hu0) (pow_ne_zero 3 hx0), HahnSeries.order_mul hy0 hu0,
      HahnSeries.order_pow, order_x, order_y, hu]
    norm_num
    linarith
  · change 0 < (x κ ^ 5 / (y κ ^ 2 * u)).order
    rw [order_div (pow_ne_zero 5 hx0) (mul_ne_zero (pow_ne_zero 2 hy0) hu0),
      HahnSeries.order_mul (pow_ne_zero 2 hy0) hu0, HahnSeries.order_pow, HahnSeries.order_pow,
      order_x, order_y, hu]
    norm_num
    linarith

/-- `x = z₁ z₂ z₃`. -/
theorem x_eq (hu : u.order = √3) : x κ = z u 0 * z u 1 * z u 2 := by
  have hu0 := ne_zero_of_order hu
  have hx0 : x κ ≠ 0 := x_ne_zero
  have hy0 : y κ ≠ 0 := y_ne_zero
  rw [z_zero, z_one, z_two]
  field_simp

/-- `y = z₁² z₂ z₃`. -/
theorem y_eq (hu : u.order = √3) : y κ = z u 0 ^ 2 * z u 1 * z u 2 := by
  have hu0 := ne_zero_of_order hu
  have hx0 : x κ ≠ 0 := x_ne_zero
  have hy0 : y κ ≠ 0 := y_ne_zero
  rw [z_zero, z_one, z_two]
  field_simp

/-- `u = z₁ z₂³ z₃²`. -/
theorem u_eq (hu : u.order = √3) : u = z u 0 * z u 1 ^ 3 * z u 2 ^ 2 := by
  have hu0 := ne_zero_of_order hu
  have hx0 : x κ ≠ 0 := x_ne_zero
  have hy0 : y κ ≠ 0 := y_ne_zero
  rw [z_zero, z_one, z_two]
  field_simp

/-- `det M = 1`. -/
theorem det_expMatrix : (expMatrix.map (Nat.cast : ℕ → ℤ)).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [expMatrix]

end Coordinates

section Steps

variable {u : HahnSeries ℝ κ}

/-- **Example 21.1.9, Step 1**, the Gauss tuple: `(x, y)` is a Gauss tuple over `k` of radii `(e^{-1}, e^{-√2})`, since `1` and `√2` are linearly independent over `ℤ`. -/
theorem isGaussTuple_xy :
    IsGaussTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) (xy κ) fun i => absVal (xy κ i) :=
  isGaussTuple_of_linearIndependent (fun _ hc hc0 => absVal_of_mem_bot hc hc0) xy_ne_zero
    linearIndependent_order_xy

/-- **Example 21.1.9, Step 1**, the chart: `σ = (k[x, y]_{(x, y)}; x, y; ;)` is a monomial chart, so a regular local chart, of `K = k(x, y)`. -/
theorem isMonomialChart_sigma :
    IsMonomialChart (IntermediateField.adjoin k (Set.range (xy κ))) (monomialChart k (xy κ)) :=
  isMonomialChart_monomialChart xy_ne_zero absVal_xy_lt_one linearIndependent_order_xy

/-- **Example 21.1.9, Step 2**, tightness: a translation `α₁` along a monomial coordinate of `σ`, such as `x`, is tight at `1`. -/
theorem isTightAt_translation {i : Fin 2}
    {α : IntermediateField.adjoin k (Set.range (xy κ)) →ₐ[k]
      PowerSeries (IntermediateField.adjoin k (Set.range (xy κ)))}
    (h : IsCoordinateTranslation _ (monomialChart k (xy κ)) (Sum.inl i) α) :
    IsTightAt (IntermediateField.adjoin k (Set.range (xy κ))) α 1 :=
  isTightAt_one xy_ne_zero absVal_xy_lt_one linearIndependent_order_xy h

/-- **Example 21.1.9, Step 2**, the radius: a translation `α₁` along a monomial coordinate of `σ` has radius `r(α₁) = 1`. -/
theorem radius_translation {i : Fin 2}
    {α : IntermediateField.adjoin k (Set.range (xy κ)) →ₐ[k]
      PowerSeries (IntermediateField.adjoin k (Set.range (xy κ)))}
    (h : IsCoordinateTranslation _ (monomialChart k (xy κ)) (Sum.inl i) α) : h.radius = 1 := by
  rw [h.radius_eq_of_isTightAt (isTightAt_translation h), ENNReal.coe_one]

/-- **Example 21.1.9, Step 3**, the Gauss tuple: for `u` of order `√3`, `(x, y, u)` is a Gauss tuple over `k` of radii `(e^{-1}, e^{-√2}, e^{-√3})`. -/
theorem isGaussTuple_xyu (hu : u.order = √3) :
    IsGaussTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) (xyu u) fun i => absVal (xyu u i) :=
  isGaussTuple_of_linearIndependent (fun _ hc hc0 => absVal_of_mem_bot hc hc0) (xyu_ne_zero hu)
    (linearIndependent_order_xyu hu)

/-- **Example 21.1.9, Step 3**, the chart: `C₀ = (k[x, y, u]_{(x, y, u)}; x, y, u; ;)` is a monomial chart of `K(u) = k(x, y, u)`. -/
theorem isMonomialChart_chart₀ (hu : u.order = √3) :
    IsMonomialChart (IntermediateField.adjoin k (Set.range (xyu u))) (monomialChart k (xyu u)) :=
  isMonomialChart_monomialChart (xyu_ne_zero hu) (absVal_xyu_lt_one hu)
    (linearIndependent_order_xyu hu)

/-- **Example 21.1.9, Step 3**, the failure of clause (1): `u` is not an adapted monomial of `C₀`, since `u / (x y u) = (x y)⁻¹` has absolute value `e^{1 + √2} > 1`. -/
theorem not_isAdapted_u (hu : u.order = √3) : ¬IsAdapted (monomialChart k (xyu u)) u := by
  rintro ⟨-, -, h⟩
  have hu0 := ne_zero_of_order hu
  have hx0 : x κ ≠ 0 := x_ne_zero
  have hy0 : y κ ≠ 0 := y_ne_zero
  have hmem := h (absVal_xyu_lt_one hu 2)
  have heq : u / ∏ i, (monomialChart k (xyu u)).z i = (x κ * y κ)⁻¹ := by
    change u / ∏ i : Fin 3, xyu u i = _
    rw [Fin.prod_univ_three]
    change u / (x κ * y κ * u) = _
    field_simp
  rw [heq] at hmem
  have hord := Charts.order_nonneg_of_absVal_le_one (inv_ne_zero (mul_ne_zero hx0 hy0))
    (absVal_le_one_of_mem_ring (fun i => (absVal_xyu_lt_one hu i).le) hmem)
  rw [order_inv (mul_ne_zero hx0 hy0), HahnSeries.order_mul hx0 hy0, order_x, order_y] at hord
  linarith [Real.sqrt_nonneg 2]

variable (k) in
/-- The chart `C = (k[z]_{(z)}; z; ;)` of Step 4, the refinement of `C₀` by `z`. -/
noncomputable def chart (u : HahnSeries ℝ κ) : Chart k κ :=
  (monomialChart k (xyu u)).refine (z u) Fin.elim0

/-- **Example 21.1.9, Step 4.** For `u` of order `√3`, `z = (y / x, y u / x³, x⁵ / (y² u))` gives a toric refinement of `C₀` with exponent matrix `M = (1 1 1; 2 1 1; 1 3 2)`: `|z_j| < 1`, `det M = 1`, and `x = z₁ z₂ z₃`, `y = z₁² z₂ z₃`, `u = z₁ z₂³ z₃²`. -/
theorem isToricRefinement_chart (hu : u.order = √3) :
    IsToricRefinement (IntermediateField.adjoin k (Set.range (xyu u))) (monomialChart k (xyu u))
      (z u) Fin.elim0 expMatrix := by
  set L := IntermediateField.adjoin k (Set.range (xyu u))
  have hxL : x κ ∈ L := IntermediateField.subset_adjoin k _ ⟨0, rfl⟩
  have hyL : y κ ∈ L := IntermediateField.subset_adjoin k _ ⟨1, rfl⟩
  have huL : u ∈ L := IntermediateField.subset_adjoin k _ ⟨2, rfl⟩
  have hC₀ := isMonomialChart_chart₀ (k := k) hu
  refine
    { mem := fun j => ?_
      absVal_lt_one := absVal_z_lt_one hu
      isUnit_det := (show IsUnit (expMatrix.map (Nat.cast : ℕ → ℤ)).det by
        rw [det_expMatrix]; exact isUnit_one)
      z_eq := fun i => ?_
      w_mem := fun l => l.elim0
      residue_algebraicIndependent := algebraicIndependent_empty_type (ι := Fin 0)
      residue_isSeparable := fun f hf => ?_ }
  · fin_cases j
    · exact L.div_mem hyL hxL
    · exact L.div_mem (L.mul_mem hyL huL) (L.pow_mem hxL 3)
    · exact L.div_mem (L.pow_mem hxL 5) (L.mul_mem (L.pow_mem hyL 2) huL)
  · have h0 : xyu u 0 = ∏ j : Fin 3, z u j ^ expMatrix 0 j := by
      rw [Fin.prod_univ_three]
      simpa [expMatrix, xyu] using x_eq hu
    have h1 : xyu u 1 = ∏ j : Fin 3, z u j ^ expMatrix 1 j := by
      rw [Fin.prod_univ_three]
      simpa [expMatrix, xyu] using y_eq hu
    have h2 : xyu u 2 = ∏ j : Fin 3, z u j ^ expMatrix 2 j := by
      rw [Fin.prod_univ_three]
      simpa [expMatrix, xyu] using u_eq hu
    revert i
    change ∀ i : Fin 3, xyu u i = ∏ j : Fin 3, z u j ^ expMatrix i j
    intro i
    fin_cases i
    exacts [h0, h1, h2]
  · obtain ⟨f₀, hf₀, hres⟩ := exists_residue_eq_refine hC₀.model.2.2.2 (absVal_z_lt_one hu)
      hC₀.absVal_y_lt_one hf
    rw [hres]
    exact hC₀.residue_isSeparable f₀ hf₀

/-- **Example 21.1.9, Step 4**, the chart: `C = (k[z]_{(z)}; z; ;)` is a monomial chart of `K(u)`. -/
theorem isMonomialChart_chart (hu : u.order = √3) :
    IsMonomialChart (IntermediateField.adjoin k (Set.range (xyu u))) (chart k u) :=
  (isToricRefinement_chart hu).isMonomialChart (isMonomialChart_chart₀ hu)

/-- **Example 21.1.9, Step 5**, monomial denominators: `C` has monomial denominators over `A[u] = k[x, y, u]`, by Lemma 20.3.3(a), since `C₀` has them over its own model. -/
theorem hasMonomialDenominators_chart (hu : u.order = √3) :
    HasMonomialDenominators (chart k u) (Algebra.adjoin k (Set.range (xyu u))) := by
  rw [← model_monomialChart]
  exact (isToricRefinement_chart hu).hasMonomialDenominators_of (isMonomialChart_chart₀ hu)
    (A := (monomialChart k (xyu u)).model.toSubring)
    (hasMonomialDenominators_model (C := monomialChart k (xyu u)) fun a ha =>
      absVal_le_one_of_mem_adjoin (k := k) (z := xyu u) (fun i => (absVal_xyu_lt_one hu i).le)
        (by rwa [← model_monomialChart]))

/-- **Example 21.1.9, Step 5**, the element of `Ψ`: `x + y = z₁ z₂ z₃ (1 + z₁)` is an adapted monomial of `C`. -/
theorem isAdapted_x_add_y (hu : u.order = √3) : IsAdapted (chart k u) (x κ + y κ) := by
  have hz0 := z_ne_zero hu
  have hzR : ∀ j, z u j ∈ (chart k u).ring := fun j =>
    mem_localRing_of_mem (z_mem_refine_model (C := monomialChart k (xyu u)) (w' := Fin.elim0) j)
  have he1 : absVal (1 + z u 0) = 1 := by
    rw [absVal.map_add_eq_of_lt_left (by rw [map_one]; exact absVal_z_lt_one hu 0), map_one]
  have heR : 1 + z u 0 ∈ (chart k u).ring := add_mem (one_mem _) (hzR 0)
  have hxy : x κ + y κ = (1 + z u 0) * (z u 0 * z u 1 * z u 2) := by
    rw [x_eq hu, y_eq hu]
    ring
  refine ⟨⟨1 + z u 0, ⟨heR, fun h => by simp [h] at he1, inv_mem_localRing heR he1⟩,
    fun _ => 1, ?_⟩, fun _ => ?_, fun _ => ?_⟩
  · change x κ + y κ = (1 + z u 0) * ∏ j : Fin 3, z u j ^ (1 : ℤ)
    rw [Fin.prod_univ_three, zpow_one, zpow_one, zpow_one, hxy]
  · rw [hxy]
    exact mul_mem heR (mul_mem (mul_mem (hzR 0) (hzR 1)) (hzR 2))
  · change (x κ + y κ) / ∏ j : Fin 3, z u j ∈ (chart k u).ring
    rw [Fin.prod_univ_three, hxy,
      mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero (hz0 0) (hz0 1)) (hz0 2))]
    exact heR

/-- **Example 21.1.9, Step 5**, the new variable: `u = z₁ z₂³ z₃²` is an adapted monomial of `C`, with `u / (z₁ z₂ z₃) = z₂² z₃`. -/
theorem isAdapted_u (hu : u.order = √3) : IsAdapted (chart k u) u := by
  have hz0 := z_ne_zero hu
  have hzR : ∀ j, z u j ∈ (chart k u).ring := fun j =>
    mem_localRing_of_mem (z_mem_refine_model (C := monomialChart k (xyu u)) (w' := Fin.elim0) j)
  refine ⟨(isToricRefinement_chart hu).isMonomial_z (2 : Fin 3), fun _ => ?_, fun _ => ?_⟩
  · have h := mul_mem (mul_mem (hzR 0) (pow_mem (hzR 1) 3)) (pow_mem (hzR 2) 2)
    rwa [← u_eq hu] at h
  · change u / ∏ j : Fin 3, z u j ∈ (chart k u).ring
    have h : u / ∏ j : Fin 3, z u j = z u 1 ^ 2 * z u 2 := by
      rw [Fin.prod_univ_three, div_eq_iff (mul_ne_zero (mul_ne_zero (hz0 0) (hz0 1)) (hz0 2))]
      conv_lhs => rw [u_eq hu]
      ring
    rw [h]
    exact mul_mem (pow_mem (hzR 1) 2) (hzR 2)

/-- **Example 21.1.9, Step 6.** Let `g` be an isometric automorphism of `Ω` that fixes `k` and the tuple `a`, with `|1 + a_l| = 1` for all `l`, and that multiplies each of `x`, `y`, `u` by `1` or by some `1 + a_l`. Then `g` is stable at `C`: it is stable at `C₀` by Lemma 21.1.7(d), and so at its toric refinement `C`. This covers the flows `g'₁`, `g'₂` and `θ₁` of the book. -/
theorem isStableAt_chart (hu : u.order = √3) {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g) (hk : FixesGround k g)
    (ha : ∀ l, g (a l) = a l) (ha1 : ∀ l, absVal (1 + a l) = 1) {ε : Fin 3 → HahnSeries ℝ κ}
    (hε : ∀ i, ε i = 1 ∨ ∃ l, ε i = 1 + a l) (hgz : ∀ i, g (xyu u i) = xyu u i * ε i) :
    IsStableAt (chart k u) a g := by
  have hεH : ∀ i, ε i ∈ chartHensel (monomialChart k (xyu u)) a := fun i => by
    rcases hε i with h | ⟨l, h⟩ <;> rw [h]
    · exact one_mem _
    · exact add_mem (one_mem _) (le_hensClosure _ (Subring.subset_closure (Or.inr ⟨l, rfl⟩)))
  have hε1 : ∀ i, absVal (ε i) = 1 := fun i => by
    rcases hε i with h | ⟨l, h⟩ <;> rw [h]
    · exact map_one _
    · exact ha1 l
  have hgε : ∀ i, g (ε i) = ε i := fun i => by
    rcases hε i with h | ⟨l, h⟩ <;> rw [h]
    · exact map_one _
    · rw [map_add, map_one, ha l]
  exact (isStableAt_monomialChart (xyu_ne_zero hu) hg hk ha hεH hε1 hgε hgz).toricRefinement
    (isToricRefinement_chart hu) (xyu_ne_zero hu) hg

/-- **Example 21.1.9, Step 7.** Let `α'` be the translation of `K(u)` along the monomial coordinate `x` of `C₀`, so `α'(x) = x (1 + X)`, `α'(y) = y` and `α'(u) = u`. Rescaled by `v = u`, it maps `R` into `R[[X]]`, and `α'_u(z_j) / z_j ∈ R[[X]]` for every `j`: clause (3b) of Statement C at `C`. -/
theorem rescaled_mem_ring_chart (hu : u.order = √3)
    {α : IntermediateField.adjoin k (Set.range (xyu u)) →ₐ[k]
      PowerSeries (IntermediateField.adjoin k (Set.range (xyu u)))}
    (h : IsCoordinateTranslation _ (monomialChart k (xyu u)) (Sum.inl (0 : Fin 3)) α) :
    (∀ f ∈ (chart k u).ring, ∀ e,
      u ^ e * seriesCoeff (IntermediateField.adjoin k (Set.range (xyu u))) α e f ∈
        (chart k u).ring) ∧
    ∀ j e, u ^ e * seriesCoeff (IntermediateField.adjoin k (Set.range (xyu u))) α e (z u j) /
      z u j ∈ (chart k u).ring := by
  let L := IntermediateField.adjoin k (Set.range (xyu u))
  set C₀ := monomialChart k (xyu u)
  have hσ := (isMonomialChart_chart₀ (k := k) hu).toIsRegularLocalChart
  have hz0 := xyu_ne_zero hu
  have huL : u ∈ L := IntermediateField.subset_adjoin k _ ⟨2, rfl⟩
  have hzR : ∀ i, xyu u i ∈ C₀.ring := fun i => mem_localRing_of_mem (z_mem_model_monomialChart i)
  have hα0 : ∀ f, PowerSeries.constantCoeff (α.toRingHom f) = f := h.constantCoeff_eq
  have hk : ∀ c : k, α.toRingHom (algebraMap k L c) = PowerSeries.C (algebraMap k L c) :=
    fun c => by
      change α (algebraMap k L c) = _
      rw [α.commutes, PowerSeries.algebraMap_apply]
  have hL : (C₀.model : Set (HahnSeries ℝ κ)) ⊆ L := fun a ha => by
    rw [model_monomialChart] at ha
    exact IntermediateField.algebra_adjoin_le_adjoin k _ ha
  have hcoord : ∀ (i : Fin 3) e,
      seriesCoeff L α e (xyu u i) = 0 ∨ seriesCoeff L α e (xyu u i) = xyu u i :=
    fun i e => seriesCoeff_coord_eq_zero_or hσ h (Sum.inl i) e
  have hgen : ∀ i e, u ^ e * seriesCoeff L α e (xyu u i) ∈ C₀.ring := fun i e => by
    rcases hcoord i e with h0 | h0 <;> rw [h0]
    · rw [mul_zero]
      exact zero_mem _
    · exact mul_mem (pow_mem (hzR 2) e) (hzR i)
  have hR : ∀ f ∈ C₀.ring, ∀ e, u ^ e * seriesCoeff L α e f ∈ C₀.ring := fun f hf e =>
    rescaled_mem_ring (α := α.toRingHom) (v := ⟨u, huL⟩) hα0 hk hL model_monomialChart.symm
      (by rintro _ ⟨i, rfl⟩ e; exact hgen i e) hf e
  have hRz : ∀ (i : Fin 3) e, u ^ e * seriesCoeff L α e (xyu u i) / xyu u i ∈ C₀.ring :=
    fun i e => by
      rcases hcoord i e with h0 | h0 <;> rw [h0]
      · rw [mul_zero, zero_div]
        exact zero_mem _
      · rw [mul_div_cancel_right₀ _ (hz0 i)]
        exact pow_mem (hzR 2) e
  exact (isToricRefinement_chart hu).rescaled_mem_ring (α := α.toRingHom) (v := ⟨u, huL⟩) hα0 hk
    hL hz0 hR hRz

end Steps

end Singularity.Charts.AbhyankarPoint
