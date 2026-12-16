/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BoundaryGauss
import Singularity.Charts.Proof.MvPush

/-!
# A Gauss tuple over the push along a Gauss tuple

The device A tuple of Statement P (item PC.9 of #1432; item T3 of the device A tuple) moves `L`
by the push `Q_X : L → Ω` along a Gauss tuple `X` (`Charts.mvPush`) and keeps a larger Gauss
tuple `w`, of which `X` is a part, Gauss over the image. Let `w` be a Gauss tuple of radii `s`
over `L` with `X_i = w_{j(i)}`, and let `ψ : L → L⟦X⟧` have constant coefficient the identity and
satisfy `|coeff_e ψ(f)| r^e ≤ |f|`. Then `|Σ_d Q_X(G_d) w^d| = ‖G‖_s` for every polynomial `G`
over `L` (`Charts.absVal_eval₂_mvPush`).

**The upper bound** holds since `Q_X` is isometric (`Charts.absVal_mvPush`).

**The lower bound.** First let the coefficients of `G` lie in `R`, so `Q_X(G_d)` is the sum of the
small family `coeff_e ψ(G_d) X^e`. Truncate each family to a finite set `I` of multi-indices,
with tails smaller than `‖G‖_s`. The head is the value at `w` of the polynomial
`H = Σ_d Σ_{e ∈ I} coeff_e ψ(G_d) Y^{d + j(e)}`. Take `d*` with `|G_{d*}| s^{d*} = ‖G‖_s` of least
total degree. The coefficient of `H` at `d*` is `G_{d*}` plus terms from `d + j(e) = d*` with
`e ≠ 0`; such a `d` has smaller total degree, so `|G_d| s^d < ‖G‖_s`, and each of those terms is
smaller than `|G_{d*}|`. So `‖H‖_s ≥ ‖G‖_s`. For general `G`, clear the denominators into `R`.

## Main results

* `Charts.absVal_eval₂_mvPush_le`: the value at `w` over the push is at most the Gauss norm.
* `Charts.gaussNorm_le_absVal_eval₂_mvPush_of_mem`: the lower bound for coefficients in `R`.
* `Charts.absVal_eval₂_mvPush`: `w` is a Gauss tuple of radii `s` over the image of the push.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {σ ι : Type*} [Finite σ]
  {ψ : L →ₐ[k] MvPowerSeries σ L} {X : σ → HahnSeries ℝ κ} {r : σ → ℝ≥0}
  {R : Subalgebra k L} {m : ℝ≥0} {w : ι → HahnSeries ℝ κ} {s : ι → ℝ≥0}

/-- The value of a polynomial over `L` at `w` under the push is at most its Gauss norm, since the
push is isometric. -/
theorem absVal_eval₂_mvPush_le
    (hR : ∀ f ∈ R, ∀ e, absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ≤ 1)
    [IsFractionRing R L] (hm : m < 1) (hX : IsGaussTuple L X r) (hr : ∀ i, r i ≤ m)
    (hconst : ∀ f, MvPowerSeries.constantCoeff (ψ f) = f)
    (hnni : ∀ (f : L) (e : σ →₀ ℕ), absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) *
      (e.prod fun i n => r i ^ n) ≤ absVal (f : HahnSeries ℝ κ))
    (hw : IsGaussTuple L w s) (G : MvPolynomial ι L) :
    absVal (MvPolynomial.eval₂ (mvPush ψ hR hm hX hr).toRingHom w G) ≤ gaussNorm G s := by
  rw [MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun d _ => ?_
  rw [map_mul, map_prod, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    absVal_mvPush hR hm hX hr hconst hnni]
  simp only [map_pow, hw.absVal_eq]
  exact coeff_mul_le_gaussNorm G s d

/-- **The leading term.** For a polynomial `G` with coefficients in `R`, with `X_i = w_{j(i)}` and
`s_{j(i)} = r_i`, `‖G‖_s ≤ |Σ_d Q_X(G_d) w^d|`. -/
theorem gaussNorm_le_absVal_eval₂_mvPush_of_mem
    (hR : ∀ f ∈ R, ∀ e, absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ≤ 1)
    [IsFractionRing R L] (hm : m < 1) (hX : IsGaussTuple L X r) (hr : ∀ i, r i ≤ m)
    (hconst : ∀ f, MvPowerSeries.constantCoeff (ψ f) = f)
    (hnni : ∀ (f : L) (e : σ →₀ ℕ), absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) *
      (e.prod fun i n => r i ^ n) ≤ absVal (f : HahnSeries ℝ κ))
    (hw : IsGaussTuple L w s) {j : σ → ι} (hwX : ∀ i, w (j i) = X i) (hsr : ∀ i, s (j i) = r i)
    {G : MvPolynomial ι L} (hG : ∀ d, G.coeff d ∈ R) :
    gaussNorm G s ≤ absVal (MvPolynomial.eval₂ (mvPush ψ hR hm hX hr).toRingHom w G) := by
  classical
  set N := gaussNorm G s with hN
  rcases eq_or_ne N 0 with hN0 | hN0
  · rw [hN0]
    exact zero_le
  set Q := mvPush ψ hR hm hX hr with hQ
  have hXm := hX.absVal_le_of_le hr
  -- `ρ d = s^d`, and `ρ (d + j(e)) = ρ d r^e`.
  set ρ : (ι →₀ ℕ) → ℝ≥0 := fun d => d.prod fun i n => s i ^ n with hρ
  have hwr : ∀ d, absVal (d.prod fun i n => w i ^ n) = ρ d := fun d => by
    simp only [hρ, Finsupp.prod, map_prod, map_pow, hw.absVal_eq]
  have hJw : ∀ (d : ι →₀ ℕ) (e : σ →₀ ℕ), (d + Finsupp.mapDomain j e).prod (fun i n => w i ^ n) =
      (d.prod fun i n => w i ^ n) * e.prod fun i n => X i ^ n := fun d e => by
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp only [hwX]
  have hρJ : ∀ (d : ι →₀ ℕ) (e : σ →₀ ℕ),
      ρ (d + Finsupp.mapDomain j e) = ρ d * e.prod fun i n => r i ^ n := fun d e => by
    simp only [hρ]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp only [hsr]
  have hdeg : ∀ (d : ι →₀ ℕ) (e : σ →₀ ℕ),
      (d + Finsupp.mapDomain j e).degree = d.degree + e.degree := fun d e => by
    rw [map_add, Finsupp.degree_mapDomain]
  -- A maximizer `d*` of least total degree.
  have hGne : G.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hN0 (by rw [hN, gaussNorm, h, Finset.sup_empty]; rfl)
  obtain ⟨d₀, hd₀, hd₀N⟩ := Finset.exists_mem_eq_sup G.support hGne
    fun d => absVal (G.coeff d : HahnSeries ℝ κ) * ρ d
  set S := G.support.filter fun d => absVal (G.coeff d : HahnSeries ℝ κ) * ρ d = N
  obtain ⟨ds, hdsS, hmin⟩ := Finset.exists_min_image S (fun d => d.degree)
    ⟨d₀, Finset.mem_filter.2 ⟨hd₀, hd₀N.symm⟩⟩
  obtain ⟨hds, hdsN⟩ := Finset.mem_filter.1 hdsS
  have hlt : ∀ d, d ∈ G.support → d.degree < ds.degree →
      absVal (G.coeff d : HahnSeries ℝ κ) * ρ d < N :=
    fun d hd hdd => lt_of_le_of_ne (coeff_mul_le_gaussNorm G s d) fun h =>
      (not_le.2 hdd) (hmin d (Finset.mem_filter.2 ⟨hd, h⟩))
  -- The truncation to a finite set `I` of multi-indices, with tails below `ε`.
  set B := G.support.sup ρ
  have hB1 : (0 : ℝ≥0) < B + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
  set ε := N / (B + 1)
  have hεpos : 0 < ε := div_pos (pos_iff_ne_zero.2 hN0) hB1
  have hs : ∀ d, IsSmall (mvRealizeTerm ψ X (G.coeff d)) := fun d =>
    isSmall_mvRealizeTerm hm hXm (hR _ (hG d))
  set I : Finset (σ →₀ ℕ) := insert 0 (G.support.biUnion fun d => (hs d ε hεpos).toFinset)
  have hI : ∀ d ∈ G.support, ∀ e ∉ I, absVal (mvRealizeTerm ψ X (G.coeff d) e) < ε :=
    fun d hd e he => not_le.1 fun h => he (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨d, hd, (Set.Finite.mem_toFinset _).2 h⟩))
  set T : (ι →₀ ℕ) → HahnSeries ℝ κ :=
    fun d => Q (G.coeff d) - ∑ e ∈ I, mvRealizeTerm ψ X (G.coeff d) e with hTdef
  have hT : ∀ d ∈ G.support, absVal (T d) < ε := fun d hd => by
    show absVal (Q (G.coeff d) - ∑ e ∈ I, mvRealizeTerm ψ X (G.coeff d) e) < ε
    rw [hQ, mvPush_eq_realize hR hm hX hr (hG d), mvRealize_eq (hs d)]
    exact (hs d).absVal_hsum_sub_sum_lt hεpos (hI d hd)
  -- The polynomial `H`.
  set a : (ι →₀ ℕ) → (σ →₀ ℕ) → L := fun d e => MvPowerSeries.coeff e (ψ (G.coeff d))
  set H : MvPolynomial ι L := ∑ d ∈ G.support, ∑ e ∈ I,
    MvPolynomial.monomial (d + Finsupp.mapDomain j e) (a d e)
  have heval : MvPolynomial.eval₂ Q.toRingHom w G =
      MvPolynomial.aeval w H + ∑ d ∈ G.support, T d * d.prod fun i n => w i ^ n := by
    rw [MvPolynomial.eval₂_eq, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hQT : Q (G.coeff d) = ∑ e ∈ I, mvRealizeTerm ψ X (G.coeff d) e + T d := by
      show _ = _ + (Q (G.coeff d) - ∑ e ∈ I, mvRealizeTerm ψ X (G.coeff d) e)
      ring
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hQT, add_mul, map_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    show mvRealizeTerm ψ X (G.coeff d) e * (d.prod fun i n => w i ^ n) =
      MvPolynomial.aeval w (MvPolynomial.monomial (d + Finsupp.mapDomain j e)
        (MvPowerSeries.coeff e (ψ (G.coeff d))))
    rw [MvPolynomial.aeval_monomial, hJw, mvRealizeTerm, IntermediateField.algebraMap_apply]
    ring
  -- The tail is below `N`.
  have htail : absVal (∑ d ∈ G.support, T d * d.prod fun i n => w i ^ n) < N :=
    Valuation.map_sum_lt _ hN0 fun d hd => by
      rw [map_mul, hwr]
      calc absVal (T d) * ρ d ≤ absVal (T d) * (B + 1) :=
            mul_le_mul_of_nonneg_left ((Finset.le_sup (f := ρ) hd).trans le_self_add) zero_le
        _ < ε * (B + 1) := mul_lt_mul_of_pos_right (hT d hd) hB1
        _ = N := div_mul_cancel₀ N hB1.ne'
  -- The coefficient of `H` at `d*`.
  have hx : (ds, 0) ∈ G.support ×ˢ I :=
    Finset.mem_product.2 ⟨hds, Finset.mem_insert_self _ _⟩
  have hcoef : (H.coeff ds : HahnSeries ℝ κ) = (G.coeff ds : HahnSeries ℝ κ) +
      ∑ x ∈ (G.support ×ˢ I).erase (ds, 0),
        ((if x.1 + Finsupp.mapDomain j x.2 = ds then a x.1 x.2 else 0 : L) : HahnSeries ℝ κ) := by
    have ha0 : a ds 0 = G.coeff ds := by
      simp only [a, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hconst]
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [← Finset.sum_product', ← Finset.add_sum_erase _ _ hx, IntermediateField.coe_add,
      AddSubmonoidClass.coe_finsetSum]
    simp only [Finsupp.mapDomain_zero, add_zero, ↓reduceIte, ha0]
  have hρds : 0 < ρ ds := pos_of_ne_zero fun h => hN0 (by rw [← hdsN, h, mul_zero])
  have hGds : absVal (G.coeff ds : HahnSeries ℝ κ) * ρ ds = N := hdsN
  have hrest : absVal (∑ x ∈ (G.support ×ˢ I).erase (ds, 0),
      ((if x.1 + Finsupp.mapDomain j x.2 = ds then a x.1 x.2 else 0 : L) : HahnSeries ℝ κ)) <
      absVal (G.coeff ds : HahnSeries ℝ κ) := by
    have hpos : absVal (G.coeff ds : HahnSeries ℝ κ) ≠ 0 := fun h =>
      hN0 (by rw [← hGds, h, zero_mul])
    refine Valuation.map_sum_lt _ hpos fun x hx => ?_
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    obtain ⟨hx1, -⟩ := Finset.mem_product.1 hx
    split_ifs with hxe
    · have he0 : x.2 ≠ 0 := fun h =>
        hne (Prod.ext (by rw [← hxe, h, Finsupp.mapDomain_zero, add_zero]) h)
      have hxd : x.1.degree < ds.degree := by
        have h := hdeg x.1 x.2
        rw [hxe] at h
        have : x.2.degree ≠ 0 := fun h0 => he0 ((Finsupp.degree_eq_zero_iff x.2).1 h0)
        omega
      refine lt_of_mul_lt_mul_right (a := ρ ds) ?_ zero_le
      rw [hGds, ← hxe, hρJ, ← mul_assoc, mul_right_comm]
      exact (mul_le_mul_of_nonneg_right (hnni _ _) zero_le).trans_lt (hlt _ hx1 hxd)
    · rw [ZeroMemClass.coe_zero, map_zero]
      exact pos_iff_ne_zero.2 hpos
  have hH : N ≤ absVal (MvPolynomial.aeval w H) := by
    rw [hw.absVal_aeval_eq_gaussNorm, ← hGds]
    refine le_trans ?_ (coeff_mul_le_gaussNorm H s ds)
    rw [hcoef, Valuation.map_add_eq_of_lt_left _ hrest]
  rw [heval, Valuation.map_add_eq_of_lt_left _ (htail.trans_le hH)]
  exact hH

/-- **The Gauss tuple over the push.** Let `ψ : L → L⟦X⟧` have constant coefficient the identity
and satisfy `|coeff_e ψ(f)| r^e ≤ |f|`, `R` a subalgebra of `L` with fraction field `L` on which
the coefficients of `ψ` have size at most `1`, and `X` a Gauss tuple of radii `r_i ≤ m < 1` over
`L`. If `w` is a Gauss tuple of radii `s` over `L` with `X_i = w_{j(i)}` and `s_{j(i)} = r_i`, then
`w` is a Gauss tuple of radii `s` over the image of the push: `|Σ_d Q_X(G_d) w^d| = ‖G‖_s` for
every polynomial `G` over `L`. -/
theorem absVal_eval₂_mvPush
    (hR : ∀ f ∈ R, ∀ e, absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ≤ 1)
    [IsFractionRing R L] (hm : m < 1) (hX : IsGaussTuple L X r) (hr : ∀ i, r i ≤ m)
    (hconst : ∀ f, MvPowerSeries.constantCoeff (ψ f) = f)
    (hnni : ∀ (f : L) (e : σ →₀ ℕ), absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) *
      (e.prod fun i n => r i ^ n) ≤ absVal (f : HahnSeries ℝ κ))
    (hw : IsGaussTuple L w s) {j : σ → ι} (hwX : ∀ i, w (j i) = X i) (hsr : ∀ i, s (j i) = r i)
    (G : MvPolynomial ι L) :
    absVal (MvPolynomial.eval₂ (mvPush ψ hR hm hX hr).toRingHom w G) = gaussNorm G s := by
  classical
  refine le_antisymm (absVal_eval₂_mvPush_le hR hm hX hr hconst hnni hw G) ?_
  -- Clear the denominators of `G` into `R`.
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) G.support G.coeff
  set B : L := algebraMap R L b with hB
  have hB0 : B ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hBG : ∀ d, B * G.coeff d ∈ R := fun d => by
    by_cases hd : d ∈ G.support
    · obtain ⟨x, hx⟩ := hb d hd
      rw [hB, ← Algebra.smul_def, ← hx]
      exact x.2
    · rw [MvPolynomial.notMem_support_iff.1 hd, mul_zero]
      exact R.zero_mem
  have hle := gaussNorm_le_absVal_eval₂_mvPush_of_mem hR hm hX hr hconst hnni hw hwX hsr
    (G := MvPolynomial.C B * G) fun d => by
      rw [MvPolynomial.coeff_C_mul]
      exact hBG d
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, map_mul, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, absVal_mvPush hR hm hX hr hconst hnni] at hle
  have hBpos : 0 < absVal (B : HahnSeries ℝ κ) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (by simpa using hB0))
  refine gaussNorm_le fun d => le_of_mul_le_mul_left ?_ hBpos
  refine le_trans ?_ ((coeff_mul_le_gaussNorm _ s d).trans hle)
  rw [MvPolynomial.coeff_C_mul, MulMemClass.coe_mul, map_mul, mul_assoc]

end Singularity.Charts
