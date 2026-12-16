/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BoundaryPush

/-!
# A Gauss tuple stays Gauss over the push at the boundary

Item RT-2 of the proof of Statement C (Volume 10, Section 21.3, Part 7). Let `w` be a Gauss tuple of radii `r` over `L`, and `u = w^μ` a monomial in it with `μ ≠ 0`, of radius `c = r^μ < 1`. Then `u` is a Gauss element of radius `c` over `L` (`Charts.isGaussTuple_aeval_monomial`), and for `c` at most the radius of a formal flow `α` of `L` with a polynomial model, `w` is still a Gauss tuple of radii `r` over the image of the push at the boundary `Q_u` (`Charts.FormalFlow.IsPolynomialModel.boundaryPush`): `|Σ_m Q_u(P_m) w^m| = max_m |P_m| r^m` for every polynomial `P` over `L`.

**The proof.** The bound `≤` holds since `Q_u` is isometric. For `≥`, clear the denominators of `P` into the local ring `O` of the model. For `P` over `O`, `Q_u(P_m) = Σ_e coeff_e α(P_m) u^e`, so `Σ_m Q_u(P_m) w^m` is the value at `w` of the polynomial `H = Σ_{m, e < E} coeff_e α(P_m) Y^(m + eμ)` plus a tail of size below `max_m |P_m| r^m =: N` for `E` large. Among the `m` with `|P_m| r^m = N` take one, `m*`, with the least exponent at some `i₀` with `μ_{i₀} > 0`. The coefficient of `H` at `m*` is `P_{m*}` plus the terms `coeff_e α(P_m)` with `m + eμ = m*` and `e ≥ 1`; then `m_{i₀} < m*_{i₀}`, so `|P_m| r^m < N`, and norm-nonincreasing at `c` gives `|coeff_e α(P_m)| r^{m*} ≤ |P_m| r^m < N`. So `|H(w)| = ‖H‖_r ≥ N`.

## Main results

* `Charts.isGaussTuple_aeval_monomial`: a monomial `w^μ ≠ 1` in a Gauss tuple is a Gauss element of radius `r^μ`.
* `Charts.FormalFlow.IsPolynomialModel.absVal_eval₂_boundaryPush`: `w` stays a Gauss tuple of radii `r` over the push at the boundary.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

variable {ι : Type*} {w : ι → HahnSeries ℝ κ} {r : ι → ℝ≥0}

/-- The defining property of a Gauss tuple, with the Gauss norm. -/
theorem IsGaussTuple.absVal_aeval_eq_gaussNorm (hw : IsGaussTuple L w r) (G : MvPolynomial ι L) :
    absVal (MvPolynomial.aeval w G) = gaussNorm G r :=
  hw G

/-- In a Gauss tuple the monomial `w^d` has absolute value `r^d`. -/
theorem IsGaussTuple.absVal_aeval_monomial (hw : IsGaussTuple L w r) (d : ι →₀ ℕ) :
    absVal (MvPolynomial.aeval w (MvPolynomial.monomial d (1 : L))) =
      d.prod fun i e => r i ^ e := by
  rw [hw.absVal_aeval_eq_gaussNorm, gaussNorm_monomial, OneMemClass.coe_one, map_one, one_mul]

/-- The polynomial `p(Y^μ)` for a polynomial `p` in one variable. -/
theorem coeff_polynomialAeval_monomial {μ : ι →₀ ℕ} (hμ : μ ≠ 0) (p : Polynomial L) (i : ℕ) :
    (Polynomial.aeval (MvPolynomial.monomial μ (1 : L)) p).coeff (i • μ) = p.coeff i := by
  classical
  rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.monomial_pow, one_pow,
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  have hinj : ∀ j, j • μ = i • μ ↔ j = i := fun j =>
    ⟨fun h => by
      obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hμ
      have := congrArg (· a) h
      simp only [Finsupp.smul_apply, smul_eq_mul] at this
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ha) this, fun h => h ▸ rfl⟩
  simp only [hinj]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hi; omega)).symm

/-- **A monomial in a Gauss tuple is a Gauss element.** If `w` is a Gauss tuple of radii `r` over
`L` and `μ ≠ 0`, then `w^μ` is a Gauss element of radius `r^μ` over `L`. -/
theorem isGaussTuple_aeval_monomial (hw : IsGaussTuple L w r) {μ : ι →₀ ℕ} (hμ : μ ≠ 0) :
    IsGaussTuple L (fun _ : Fin 1 => MvPolynomial.aeval w (MvPolynomial.monomial μ (1 : L)))
      fun _ => μ.prod fun i e => r i ^ e := by
  classical
  set u := MvPolynomial.aeval w (MvPolynomial.monomial μ (1 : L)) with hu_def
  have hval : ∀ p : Polynomial L,
      MvPolynomial.aeval w (Polynomial.aeval (MvPolynomial.monomial μ (1 : L)) p) =
        Polynomial.aeval u p := fun p =>
    (Polynomial.aeval_algHom_apply (MvPolynomial.aeval w) _ p).symm
  have hpow : ∀ i, absVal u ^ i = (i • μ).prod fun i e => r i ^ e := fun i => by
    rw [← map_pow, hu_def, ← map_pow, MvPolynomial.monomial_pow, one_pow,
      hw.absVal_aeval_monomial]
  have h1 : ∀ (p : Polynomial L) (i : ℕ),
      absVal (p.coeff i : Ω) * absVal u ^ i ≤ absVal (Polynomial.aeval u p) := fun p i => by
    rw [hpow, ← hval, hw.absVal_aeval_eq_gaussNorm, ← coeff_polynomialAeval_monomial hμ p i]
    exact coeff_mul_le_gaussNorm _ r _
  have h2 : ∀ p : Polynomial L, p ≠ 0 →
      ∃ i, absVal (Polynomial.aeval u p) = absVal (p.coeff i : Ω) * absVal u ^ i := by
    intro p hp
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup p.support (Polynomial.support_nonempty.2 hp)
      fun i => absVal (p.coeff i : Ω) * absVal u ^ i
    refine ⟨i, le_antisymm (le_trans ?_ hi.le) (h1 p i)⟩
    rw [← hval, hw.absVal_aeval_eq_gaussNorm, Polynomial.aeval_eq_sum_range]
    refine gaussNorm_sum_le _ _ fun j _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.monomial_pow, one_pow,
      MvPolynomial.C_mul_monomial, mul_one, gaussNorm_monomial, ← hpow]
    by_cases hj : j ∈ p.support
    · exact Finset.le_sup (f := fun i => absVal (p.coeff i : Ω) * absVal u ^ i) hj
    · rw [Polynomial.notMem_support_iff.1 hj, ZeroMemClass.coe_zero, map_zero, zero_mul]
      exact zero_le
  have h := (isGaussTuple_of_forall h1 h2).comp (f := fun _ : Fin 1 => ())
    (Function.injective_of_subsingleton _)
  rw [show absVal u = μ.prod fun i e => r i ^ e from hw.absVal_aeval_monomial μ] at h
  exact h

namespace FormalFlow.IsPolynomialModel

variable {F : FormalFlow L} {D : ℕ} {t : Fin D → HahnSeries ℝ κ} {θ : HahnSeries ℝ κ}
  {P : Polynomial (MvPolynomial (Fin D) k)} {c : ℝ≥0} {u : HahnSeries ℝ κ}

/-- The value of a polynomial over `L` at `w` under the push is at most its Gauss norm, since the
push is isometric. -/
theorem absVal_eval₂_boundaryPush_le (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) (hcr : c ≤ F.radius)
    (hw : IsGaussTuple L w r) (G : MvPolynomial ι L) :
    absVal (MvPolynomial.eval₂ (hF.boundaryPush hc hu).toRingHom w G) ≤ gaussNorm G r := by
  rw [MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun d _ => ?_
  rw [map_mul, map_prod, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    hF.absVal_boundaryPush hc hu hcr]
  simp only [map_pow, hw.absVal_eq]
  exact coeff_mul_le_gaussNorm G r d

/-- **The leading term.** For a polynomial `G` over the local ring `O` of the model, at
`u = w^μ` with `μ ≠ 0` and `c` at most the radius, `‖G‖_r ≤ |Σ_m Q_u(G_m) w^m|`. -/
theorem gaussNorm_le_absVal_eval₂_of_mem (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) (hcr : c ≤ F.radius)
    (hw : IsGaussTuple L w r) {μ : ι →₀ ℕ} (hμ : μ ≠ 0)
    (huw : MvPolynomial.aeval w (MvPolynomial.monomial μ (1 : L)) = u) {G : MvPolynomial ι L}
    (hG : ∀ d, (G.coeff d : Ω) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t)))) :
    gaussNorm G r ≤ absVal (MvPolynomial.eval₂ (hF.boundaryPush hc hu).toRingHom w G) := by
  classical
  set N := gaussNorm G r with hN
  rcases eq_or_ne N 0 with hN0 | hN0
  · rw [hN0]
    exact zero_le
  set Q := hF.boundaryPush hc hu with hQ
  have huc : absVal u = c := hu.absVal_eq 0
  have hu1 : absVal u < 1 := huc.trans_lt hc
  have hnni : IsNormNonincreasingAt L F.toAlgHom c :=
    (F.isNormNonincreasingAt_iff (hcr.trans F.radius_le_cap)).2 hcr
  -- `ρ d = r^d`, and `ρ (m + e μ) = ρ m c^e`.
  set ρ : (ι →₀ ℕ) → ℝ≥0 := fun d => d.prod fun i e => r i ^ e with hρ
  have hwr : ∀ d, absVal (d.prod fun i e => w i ^ e) = ρ d := fun d => by
    simp only [hρ, Finsupp.prod, map_prod, map_pow, hw.absVal_eq]
  have hmon : ∀ (m : ι →₀ ℕ) (e : ℕ) (a : L), MvPolynomial.monomial (m + e • μ) a =
      MvPolynomial.monomial m a * MvPolynomial.monomial μ 1 ^ e := fun m e a => by
    rw [MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul_monomial, mul_one]
  have hρadd : ∀ m e, ρ (m + e • μ) = ρ m * c ^ e := fun m e => by
    simp only [hρ]
    rw [← hw.absVal_aeval_monomial, ← hw.absVal_aeval_monomial, hmon, map_mul, map_pow, map_mul,
      map_pow, huw, huc]
  -- A maximizer `m*` with the least exponent at `i₀`.
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.1 hμ
  have hi₀' : 0 < μ i₀ := Nat.pos_of_ne_zero (by simpa using hi₀)
  have hGne : G.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hN0 (by rw [hN, gaussNorm, h, Finset.sup_empty]; rfl)
  obtain ⟨m₀, hm₀, hm₀N⟩ := Finset.exists_mem_eq_sup G.support hGne
    fun d => absVal (G.coeff d : Ω) * ρ d
  set S := G.support.filter fun m => absVal (G.coeff m : Ω) * ρ m = N
  obtain ⟨ms, hmsS, hmin⟩ := Finset.exists_min_image S (fun m => m i₀)
    ⟨m₀, Finset.mem_filter.2 ⟨hm₀, hm₀N.symm⟩⟩
  obtain ⟨hms, hmsN⟩ := Finset.mem_filter.1 hmsS
  have hlt : ∀ m, m ∈ G.support → m i₀ < ms i₀ → absVal (G.coeff m : Ω) * ρ m < N :=
    fun m hm hmi => lt_of_le_of_ne (coeff_mul_le_gaussNorm G r m) fun h =>
      (not_le.2 hmi) (hmin m (Finset.mem_filter.2 ⟨hm, h⟩))
  -- The truncation.
  set R := G.support.sup ρ
  have hR1 : (0 : ℝ≥0) < R + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
  obtain ⟨E, hE⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos (pos_iff_ne_zero.2 hN0) hR1) hc
  have hEN : ∀ m ∈ G.support, c ^ E * ρ m < N := fun m hm =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((Finset.le_sup (f := ρ) hm).trans le_self_add)
      zero_le) ((lt_div_iff₀ hR1).1 hE)
  have hdec : ∀ m, ∃ T : Ω, absVal T ≤ c ^ E ∧
      Q (G.coeff m) = ∑ e ∈ Finset.range (E + 1), F.realizeTerm u (G.coeff m) e + T := by
    intro m
    have hconv := hF.absValTendsToZero_realizeTerm_of_mem hu1 (hG m)
    obtain ⟨ht, hsplit⟩ := hconv.hsum_eq_sum_add (E + 1)
    refine ⟨ht.family.hsum, absVal_hsum_le _ fun e => ?_, ?_⟩
    · rw [AbsValTendsToZero.family_apply]
      split_ifs with he
      · rw [map_zero]
        exact zero_le
      · rw [realizeTerm, map_mul, map_pow, huc]
        calc _ ≤ 1 * c ^ e := mul_le_mul_of_nonneg_right (hF.absVal_coeff_le_one (hG m) e) zero_le
          _ ≤ c ^ E := by
            rw [one_mul]
            exact pow_le_pow_of_le_one zero_le hc.le (by omega)
    · rw [hQ, hF.boundaryPush_eq_realize hc hu (hG m), realize_eq hconv, hsplit]
  choose T hT hQT using hdec
  -- The polynomial `H`.
  set a : (ι →₀ ℕ) → ℕ → L := fun m e => PowerSeries.coeff e (F.toAlgHom (G.coeff m))
  set H : MvPolynomial ι L := ∑ m ∈ G.support, ∑ e ∈ Finset.range (E + 1),
    MvPolynomial.monomial (m + e • μ) (a m e)
  have heval : MvPolynomial.eval₂ Q.toRingHom w G =
      MvPolynomial.aeval w H + ∑ m ∈ G.support, T m * m.prod fun i e => w i ^ e := by
    rw [MvPolynomial.eval₂_eq, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hQT m, add_mul, map_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hmon, map_mul, map_pow, huw, MvPolynomial.aeval_monomial, realizeTerm,
      IntermediateField.algebraMap_apply]
    exact mul_right_comm _ _ _
  -- The tail is below `N`.
  have htail : absVal (∑ m ∈ G.support, T m * m.prod fun i e => w i ^ e) < N :=
    Valuation.map_sum_lt _ hN0 fun m hm => by
      rw [map_mul, hwr]
      exact (mul_le_mul_of_nonneg_right (hT m) zero_le).trans_lt (hEN m hm)
  -- The coefficient of `H` at `m*`.
  have hcoef : (H.coeff ms : Ω) = (G.coeff ms : Ω) +
      ∑ x ∈ (G.support ×ˢ Finset.range (E + 1)).erase (ms, 0),
        ((if x.1 + x.2 • μ = ms then a x.1 x.2 else 0 : L) : Ω) := by
    have hx : (ms, 0) ∈ G.support ×ˢ Finset.range (E + 1) :=
      Finset.mem_product.2 ⟨hms, Finset.mem_range.2 (Nat.succ_pos _)⟩
    have ha0 : (a ms 0 : Ω) = G.coeff ms := by
      simpa only [realizeTerm, pow_zero, mul_one] using F.realizeTerm_zero u (G.coeff ms)
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [← Finset.sum_product', ← Finset.add_sum_erase _ _ hx, IntermediateField.coe_add,
      AddSubmonoidClass.coe_finsetSum]
    simp only [zero_smul, add_zero, ↓reduceIte, ha0]
  have hρms : 0 < ρ ms := pos_of_ne_zero fun h => hN0 (by rw [← hmsN, h, mul_zero])
  have hGms : absVal (G.coeff ms : Ω) * ρ ms = N := hmsN
  have hrest : absVal (∑ x ∈ (G.support ×ˢ Finset.range (E + 1)).erase (ms, 0),
      ((if x.1 + x.2 • μ = ms then a x.1 x.2 else 0 : L) : Ω)) < absVal (G.coeff ms : Ω) := by
    have hpos : absVal (G.coeff ms : Ω) ≠ 0 := fun h => hN0 (by rw [← hGms, h, zero_mul])
    refine Valuation.map_sum_lt _ hpos fun x hx => ?_
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    obtain ⟨hx1, -⟩ := Finset.mem_product.1 hx
    split_ifs with hxe
    · have he0 : x.2 ≠ 0 := fun h => hne (Prod.ext (by rw [← hxe, h, zero_smul, add_zero]) h)
      have hxi : x.1 i₀ < ms i₀ := by
        have := congrArg (· i₀) hxe
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
        have : 0 < x.2 * μ i₀ := Nat.mul_pos (Nat.pos_of_ne_zero he0) hi₀'
        omega
      refine lt_of_mul_lt_mul_right (a := ρ ms) ?_ zero_le
      rw [hGms, ← hxe, hρadd, ← mul_assoc, mul_right_comm]
      exact (mul_le_mul_of_nonneg_right (F.absVal_coeff_mul_le hnni _ _) zero_le).trans_lt
        (hlt _ hx1 hxi)
    · rw [ZeroMemClass.coe_zero, map_zero]
      exact pos_iff_ne_zero.2 hpos
  have hH : N ≤ absVal (MvPolynomial.aeval w H) := by
    rw [hw.absVal_aeval_eq_gaussNorm, ← hGms]
    refine le_trans ?_ (coeff_mul_le_gaussNorm H r ms)
    rw [hcoef, Valuation.map_add_eq_of_lt_left _ hrest]
  rw [heval, Valuation.map_add_eq_of_lt_left _ (htail.trans_le hH)]
  exact hH

/-- **The Gauss tuple over the push at the boundary.** Let `(t, θ, P)` be a polynomial model of
the formal flow `α` of `L`, `w` a Gauss tuple of radii `r` over `L`, and `u = w^μ` with `μ ≠ 0`, a
Gauss element of radius `c < 1` at most the radius of `α`. Then `w` is a Gauss tuple of radii `r`
over the image of the push at the boundary: `|Σ_m Q_u(G_m) w^m| = ‖G‖_r` for every polynomial `G`
over `L`. -/
theorem absVal_eval₂_boundaryPush (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) (hcr : c ≤ F.radius)
    (hw : IsGaussTuple L w r) {μ : ι →₀ ℕ} (hμ : μ ≠ 0)
    (huw : MvPolynomial.aeval w (MvPolynomial.monomial μ (1 : L)) = u) (G : MvPolynomial ι L) :
    absVal (MvPolynomial.eval₂ (hF.boundaryPush hc hu).toRingHom w G) = gaussNorm G r := by
  classical
  refine le_antisymm (hF.absVal_eval₂_boundaryPush_le hc hu hcr hw G) ?_
  set A := Algebra.adjoin k (insert θ (Set.range t))
  -- Clear the denominators of `G` into `k[t, θ]`.
  have hden : ∀ d, ∃ b : L, (b : Ω) ∈ A ∧ b ≠ 0 ∧ ((b * G.coeff d : L) : Ω) ∈ A := fun d => by
    obtain ⟨a, b, ha, hb, hb0, hab⟩ := hF.exists_div (G.coeff d)
    refine ⟨b, hb, hb0, ?_⟩
    rw [hab, mul_div_cancel₀ _ hb0]
    exact ha
  choose b hbA hb0 hbG using hden
  set B : L := ∏ d ∈ G.support, b d with hB
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.2 fun d _ => hb0 d
  have hBA : ∀ d, ((B * G.coeff d : L) : Ω) ∈ A := fun d => by
    by_cases hd : d ∈ G.support
    · rw [hB, ← Finset.mul_prod_erase _ _ hd, mul_comm (b d), mul_assoc, MulMemClass.coe_mul]
      refine Subalgebra.mul_mem _ ?_ (hbG d)
      rw [SubmonoidClass.coe_finsetProd]
      exact Subalgebra.prod_mem _ fun e _ => hbA e
    · rw [MvPolynomial.notMem_support_iff.1 hd, mul_zero, ZeroMemClass.coe_zero]
      exact Subalgebra.zero_mem _
  have hle := hF.gaussNorm_le_absVal_eval₂_of_mem hc hu hcr hw hμ huw
    (G := MvPolynomial.C B * G) fun d => by
      rw [MvPolynomial.coeff_C_mul]
      exact mem_localRing_of_mem (hBA d)
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, map_mul, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, hF.absVal_boundaryPush hc hu hcr] at hle
  have hBpos : 0 < absVal (B : Ω) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (by simpa using hB0))
  refine gaussNorm_le fun d => le_of_mul_le_mul_left ?_ hBpos
  refine le_trans ?_ ((coeff_mul_le_gaussNorm _ r d).trans hle)
  rw [MvPolynomial.coeff_C_mul, MulMemClass.coe_mul, map_mul, mul_assoc]

end FormalFlow.IsPolynomialModel

end

end Singularity.Charts
