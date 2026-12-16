/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallPoint
import Singularity.Charts.Proof.HenselExtend
import Singularity.Charts.Proof.LeadingForm
import Singularity.Charts.Proof.NearLiftPoint
import Singularity.Monomialization.OneVariable.Smallness
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Ball points with prescribed non-monomial coordinates

This file is item L5-3a-2 of the ball-map descent (Statement C, route Θ), the second of the three steps of the ball criterion (S8.2). Let `C` be a regular local chart with ring `R`. A ball point of `R` may fix the monomial and residue coordinates `z`, `w` and send the non-monomial coordinates `y` to any tuple `u` of the open unit ball. When `h ∈ R` is not in the ideal `(z)`, this gives ball points that fix `z` and give `|π h|` any value `|τ|^d` above `max_i |z_i|`, for a degree `d` that depends only on `h`.

## Main results

* `Charts.absVal_eval_lt_one_of_coeff`: a polynomial over `Ω` with coefficients in the open unit ball takes values in the open unit ball on the closed unit polydisc.
* `Charts.exists_absVal_eval_eq_one`: a polynomial over `Ω` with coefficients in `𝒪`, one of them of absolute value `1`, takes a value of absolute value `1` at some point of the closed unit polydisc, when `κ` is infinite.
* `Charts.IsRegularLocalChart.exists_ballPoint_map_y`: for `|u_j| < 1` there is a ball point `Q` of `R`, a `k`-algebra hom with bound `0` on `k`, with `Q z = z`, `Q y = u` and `Q w = w`.
* `Charts.IsRegularLocalChart.exists_ballPoint_absVal_eq_pow`: for `h ∈ R` outside `(z)` there is a degree `d` such that for every `τ` with `|τ| < 1` and `|z_i| < |τ|^d` some ball point `Q` of `R` fixes `z` and has `|Q h| = |τ|^d`.

## The proofs

By Lemma 13.3.3 (`Charts.IsRegularLocalChart.exists_presentation`), `R` is the local ring of `k[ξ, θ]`, where every polynomial over `k` that vanishes at `(ξ, θ)` is a multiple of one polynomial `G(ξ, Y)` with `|∂_Y G(ξ, θ)| = 1`. Put `ξ' = (z, u, w)`. Then `|ξ' - ξ| ≤ η = max_j |u_j - y_j| < 1`, and since polynomials over `k` are `1`-Lipschitz on `𝒪`, the polynomial `H(Y) = G(ξ', Y)` over `𝒪` has `|H(θ)| ≤ η` and `|H'(θ)| = 1`. The lemma of Hensel gives a root `θ'` with `|θ' - θ| ≤ η`, and the zero `(ξ', θ')` of `G` gives the point `Q` with `|Q f - f| ≤ η` (`Charts.exists_algHom_of_root`). It fixes `z`, so it is a ball point.

For the value of `h`, the leading form (`Charts.IsRegularLocalChart.exists_eq_add_eval_isHomogeneous`) writes `h = Σ g_i z_i + P(y)` with `P` homogeneous of degree `d` over `R` and a coefficient of absolute value `1`. The residue of `P` is a non-zero polynomial over the infinite field `κ`, so it has a non-zero value at some point `b`, and the constants `v = b` give `|P(v)| = 1`. Take `u = τ v` above. Then `Q(P(y)) = τ^d P^Q(v)`, where `P^Q` is `P` with `Q` applied to the coefficients; these move by less than `1`, so `|P^Q(v)| = 1`. The rest `Σ Q(g_i) z_i` has absolute value at most `max_i |z_i| < |τ|^d`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

section Residue

/-- A polynomial over `Ω` whose coefficients have absolute value less than `1` takes values of absolute value less than `1` on the closed unit polydisc. -/
theorem absVal_eval_lt_one_of_coeff {σ : Type*} {p : MvPolynomial σ (HahnSeries ℝ κ)}
    (hp : ∀ β, absVal (p.coeff β) < 1) {v : σ → HahnSeries ℝ κ} (hv : ∀ j, absVal (v j) ≤ 1) :
    absVal (eval v p) < 1 := by
  rw [eval_eq]
  refine absVal.map_sum_lt one_ne_zero fun β _ => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_right zero_le
    (Finset.prod_le_one fun j _ => ?_)).trans_lt (hp β)
  rw [map_pow]
  exact pow_le_one₀ zero_le (hv j)

/-- A polynomial over `Ω` with coefficients in `𝒪`, one of them of absolute value `1`, takes a value of absolute value `1` at some point of the closed unit polydisc, when the residue field `κ` is infinite. The point can be taken with constant coordinates. -/
theorem exists_absVal_eval_eq_one [Infinite κ] {σ : Type*} (p : MvPolynomial σ (HahnSeries ℝ κ))
    (hp : ∀ β, absVal (p.coeff β) ≤ 1) {β₀ : σ →₀ ℕ} (hβ₀ : absVal (p.coeff β₀) = 1) :
    ∃ v : σ → HahnSeries ℝ κ, (∀ j, absVal (v j) ≤ 1) ∧ absVal (eval v p) = 1 := by
  classical
  set O := (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).integer
  have key : ∀ {B : Type u} [CommRing B] (f : O →+* B) (x : σ → O) (q : MvPolynomial σ O),
      f (eval x q) = eval (f ∘ x) (q.map f) := by
    intro B _ f x q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp]
  obtain ⟨q, rfl⟩ : p ∈ Set.range (MvPolynomial.map O.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, hp β⟩, rfl⟩
  set ρ := integerResidueHom (κ := κ)
  have hq0 : q.map ρ ≠ 0 := by
    intro h0
    have h1 : (q.map ρ).coeff β₀ = 0 := by rw [h0]; rfl
    rw [coeff_map] at h1
    rw [coeff_map] at hβ₀
    exact residue_ne_zero_of_absVal_eq_one hβ₀ h1
  obtain ⟨b, hb⟩ : ∃ b : σ → κ, eval b (q.map ρ) ≠ 0 := by
    by_contra! h
    exact hq0 (MvPolynomial.funext fun b => by simp [h b])
  let a : σ → O := fun j => ⟨HahnSeries.C (b j), absVal_C_le_one _⟩
  have hρa : ρ ∘ a = b := funext fun j => residue_C (b j)
  have hres : residue ((eval a q : O) : HahnSeries ℝ κ) ≠ 0 := by
    change ρ (eval a q) ≠ 0
    rw [key ρ a q, hρa]
    exact hb
  refine ⟨fun j => (a j : HahnSeries ℝ κ), fun j => (a j).2, ?_⟩
  rw [show eval (fun j => (a j : HahnSeries ℝ κ)) (q.map O.subtype) =
    ((eval a q : O) : HahnSeries ℝ κ) from (key O.subtype a q).symm]
  exact le_antisymm (eval a q).2 (not_lt.1 fun h => hres (residue_eq_zero_of_absVal_lt_one h))

end Residue

variable {k : Type u} [Field k] [Algebra k κ]

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **Ball points with prescribed non-monomial coordinates.** Let `C` be a regular local chart with ring `R`. For every tuple `u` with `|u_j| < 1` there is a `k`-algebra hom `Q : R → Ω` that is a ball point with bound `0` on `k` and has `Q z = z`, `Q y = u` and `Q w = w`. -/
theorem exists_ballPoint_map_y (hC : IsRegularLocalChart L C) (u : Fin C.c → HahnSeries ℝ κ)
    (hu : ∀ j, absVal (u j) < 1) :
    ∃ Q : C.ring →ₐ[k] Ω, IsBallPoint k C.ring.toSubring C.z 0 (Q.toRingHom : C.ring →+* Ω) ∧
      (∀ i, Q ⟨C.z i, hC.z_mem i⟩ = C.z i) ∧ (∀ j, Q ⟨C.y j, hC.y_mem j⟩ = u j) ∧
      ∀ l, Q ⟨C.w l, hC.w_mem l⟩ = C.w l := by
  classical
  obtain ⟨θ, hθR, G, hReq, hG, hG', hker⟩ := hC.exists_presentation
  set O := (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).integer
  set ξ : C.Idx → Ω := Sum.elim C.z (Sum.elim u C.w) with hξ
  set η : ℝ≥0 := Finset.univ.sup fun j => absVal (u j - C.y j) with hη
  have hη1 : η < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun j _ =>
    (absVal.map_sub _ _).trans_lt (max_lt (hu j) (hC.absVal_y_lt_one j))
  have hR : ∀ f ∈ C.ring, absVal f ≤ 1 := fun f hf => hC.absVal_le_one_of_mem_ring hf
  have hξ1 : ∀ l, absVal (ξ l) ≤ 1 := fun l => by
    rcases l with i | j | l
    · exact hR _ (hC.z_mem i)
    · exact (hu j).le
    · exact hR _ (hC.w_mem l)
  have hξη : ∀ l, absVal (ξ l - C.coord l) ≤ η := fun l => by
    rcases l with i | j | l
    · simp [hξ, Chart.coord]
    · exact Finset.le_sup (f := fun j => absVal (u j - C.y j)) (Finset.mem_univ j)
    · simp [hξ, Chart.coord]
  have hpt : ∀ o, absVal (etalePoint C θ o) ≤ 1 := fun o => by
    rcases o with _ | i | j | l
    · exact hR _ hθR
    · exact hR _ (hC.z_mem i)
    · exact hR _ (hC.y_mem j)
    · exact hR _ (hC.w_mem l)
  -- the polynomial `H(Y) = G(ξ', Y)` in one variable
  set H : Polynomial Ω := (optionEquivLeft k C.Idx G).map (aeval ξ).toRingHom with hH
  have hHe : ∀ t, H.eval t = aeval (fun o : Option C.Idx => o.elim t ξ) G := fun t => by
    conv_rhs => rw [← polyOption_optionEquivLeft G]
    rw [aeval_polyOption]
    rfl
  have hHd : ∀ t, H.derivative.eval t =
      aeval (fun o : Option C.Idx => o.elim t ξ) (pderiv none G) := fun t => by
    conv_rhs => rw [← polyOption_optionEquivLeft G]
    rw [pderiv_none_polyOption, aeval_polyOption, hH, Polynomial.derivative_map]
    rfl
  have hHc : ∀ n, H.coeff n ∈ O := fun n => by
    rw [hH, Polynomial.coeff_map]
    exact absVal_aeval_le_one_of_le hξ1 _
  have hsub : (H.coeffs : Set Ω) ⊆ O := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact hHc n
  set P : Polynomial O := H.toSubring O hsub
  have hPH : P.map O.subtype = H := Polynomial.map_toSubring (p := H) (T := O) (hp := hsub)
  have hPe : ∀ t : O, ((P.eval t : O) : Ω) = H.eval (t : Ω) := fun t => by
    rw [← hPH, Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (p := P) O.subtype t).symm
  have hPd : ∀ t : O, ((P.derivative.eval t : O) : Ω) = H.derivative.eval (t : Ω) := fun t => by
    rw [← hPH, Polynomial.derivative_map, Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (p := P.derivative) O.subtype t).symm
  -- the base point `(ξ', θ)` is within `η` of `(ξ, θ)`
  set x₀ : Option C.Idx → Ω := fun o => o.elim θ ξ with hx₀def
  have hx₀ : ∀ o, absVal (x₀ o - etalePoint C θ o) ≤ η := by
    rintro (_ | l)
    · simp [hx₀def, etalePoint]
    · exact hξη l
  have hx₀1 : ∀ o, absVal (x₀ o) ≤ 1 := by
    rintro (_ | l)
    · exact hR _ hθR
    · exact hξ1 l
  set a₀ : O := ⟨θ, hR _ hθR⟩
  have hHθ : absVal (H.eval θ) ≤ η := by
    have h := absVal_aeval_sub_le_of_forall hx₀1 hpt hx₀ G
    rw [hG, sub_zero] at h
    rw [hHe]
    exact h
  have h1 : absVal ((P.eval a₀ : O) : Ω) < 1 := by
    rw [hPe]
    exact hHθ.trans_lt hη1
  have h2 : absVal ((P.derivative.eval a₀ : O) : Ω) = 1 := by
    rw [hPd, ← hG']
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [hG', show H.derivative.eval (a₀ : Ω) = aeval x₀ (pderiv none G) from hHd θ]
    exact (absVal_aeval_sub_le_of_forall hx₀1 hpt hx₀ _).trans_lt hη1
  obtain ⟨θ', hθ'0, hθ'θ⟩ := exists_root_of_absVal_lt P a₀ h1 h2
  rw [hPe] at hθ'θ
  -- the zero `(ξ', θ')` of `G` gives the point
  set x : Option C.Idx → Ω := fun o => o.elim (θ' : Ω) ξ with hxdef
  have hx1 : ∀ o, absVal (x o) ≤ 1 := by
    rintro (_ | l)
    · exact θ'.2
    · exact hξ1 l
  have hxη : ∀ o, absVal (x o - etalePoint C θ o) ≤ η := by
    rintro (_ | l)
    · exact hθ'θ.trans hHθ
    · exact hξη l
  have hxG : aeval x G = 0 := by
    rw [show aeval x G = H.eval (θ' : Ω) from (hHe _).symm, ← hPe, hθ'0, ZeroMemClass.coe_zero]
  obtain ⟨Q₀, hQ₀, hQ₀b⟩ := exists_algHom_of_root hpt hker hx1 hxG hη1 hxη
  set Q : C.ring →ₐ[k] Ω := Q₀.comp (Subalgebra.equivOfEq _ _ hReq).toAlgHom
  have hQc : ∀ l (hl : C.coord l ∈ C.ring), Q ⟨C.coord l, hl⟩ = ξ l := fun l hl => by
    have hm : aeval (etalePoint C θ) (X (some l) : MvPolynomial (Option C.Idx) k) ∈
        localRing (aeval (R := k) (etalePoint C θ)).range := by
      rw [aeval_X]
      exact hReq ▸ hl
    calc Q ⟨C.coord l, hl⟩
        = Q₀ ⟨aeval (etalePoint C θ) (X (some l) : MvPolynomial (Option C.Idx) k), hm⟩ :=
          congrArg Q₀ (Subtype.ext (aeval_X (R := k) (etalePoint C θ) (some l)).symm)
      _ = ξ l := by
          rw [hQ₀, aeval_X]
          exact rfl
  have hQz : ∀ i, Q ⟨C.z i, hC.z_mem i⟩ = C.z i := fun i => hQc (Sum.inl i) (hC.z_mem i)
  refine ⟨Q, ⟨fun f => ?_, fun i h => ?_, fun c _ => ?_⟩, hQz,
    fun j => hQc (Sum.inr (Sum.inl j)) (hC.y_mem j),
    fun l => hQc (Sum.inr (Sum.inr l)) (hC.w_mem l)⟩
  · exact (hQ₀b _).trans_lt hη1
  · change absVal (Q ⟨C.z i, h⟩ - C.z i) < absVal (C.z i)
    rw [hQz, sub_self, map_zero]
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hC.z_ne_zero i))
  · change absVal (Q (algebraMap k C.ring c) - algebraMap k Ω c) ≤ 0
    rw [AlgHom.commutes, sub_self, map_zero]

/-- **Ball points with a prescribed value.** Let `C` be a regular local chart with ring `R`, with `κ` infinite, and `h ∈ R` outside the ideal `(z)`. There is a degree `d` such that for every `τ` with `|τ| < 1` and `|z_i| < |τ|^d` for all `i`, some `k`-algebra hom `Q : R → Ω` is a ball point with bound `0` on `k`, fixes `z`, and has `|Q h| = |τ|^d`. -/
theorem exists_ballPoint_absVal_eq_pow [Infinite κ] (hC : IsRegularLocalChart L C) {h : Ω}
    (hh : h ∈ C.ring) (hz : ¬∃ g : Fin C.r → Ω, (∀ i, g i ∈ C.ring) ∧ h = ∑ i, g i * C.z i) :
    ∃ d : ℕ, ∀ τ : Ω, absVal τ < 1 → (∀ i, absVal (C.z i) < absVal τ ^ d) →
      ∃ Q : C.ring →ₐ[k] Ω, IsBallPoint k C.ring.toSubring C.z 0 (Q.toRingHom : C.ring →+* Ω) ∧
        (∀ i, Q ⟨C.z i, hC.z_mem i⟩ = C.z i) ∧ absVal (Q ⟨h, hh⟩) = absVal τ ^ d := by
  classical
  obtain ⟨d, g, P, hg, hP, hPd, ⟨β, hβ⟩, he⟩ := hC.exists_eq_add_eval_isHomogeneous hh hz
  have hR : ∀ f ∈ C.ring, absVal f ≤ 1 := fun f hf => hC.absVal_le_one_of_mem_ring hf
  have key : ∀ (f : C.ring →+* Ω) (x : Fin C.c → C.ring) (q : MvPolynomial (Fin C.c) C.ring),
      f (eval x q) = eval (f ∘ x) (q.map f) := by
    intro f x q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp]
  obtain ⟨v, hv1, hv⟩ := exists_absVal_eval_eq_one P (fun β => hR _ (hP β)) hβ
  refine ⟨d, fun τ hτ hzτ => ?_⟩
  have hu : ∀ j, absVal (τ * v j) < 1 := fun j => by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (hv1 j)).trans_lt hτ
  obtain ⟨Q, hQ, hQz, hQy, -⟩ := hC.exists_ballPoint_map_y (fun j => τ * v j) hu
  refine ⟨Q, hQ, hQz, ?_⟩
  -- `P` over `R`
  obtain ⟨PR, hPR⟩ : P ∈ Set.range (MvPolynomial.map (algebraMap C.ring Ω)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, hP β⟩, rfl⟩
  set PQ := PR.map (Q.toRingHom : C.ring →+* Ω)
  set yR : Fin C.c → C.ring := fun j => ⟨C.y j, hC.y_mem j⟩
  set gR : Fin C.r → C.ring := fun i => ⟨g i, hg i⟩
  set zR : Fin C.r → C.ring := fun i => ⟨C.z i, hC.z_mem i⟩
  have hhR : (⟨h, hh⟩ : C.ring) = ∑ i, gR i * zR i + eval yR PR := by
    refine Subtype.ext ?_
    show h = ((∑ i, gR i * zR i + eval yR PR : C.ring) : Ω)
    rw [he, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum]
    simp only [Subalgebra.coe_mul]
    congr 1
    rw [← hPR]
    exact (key (algebraMap C.ring Ω) yR PR).symm
  -- homogeneity of `P^Q`
  have hPQd : ∀ β, PQ.coeff β ≠ 0 → β.degree = d := fun β hβ0 => by
    by_contra hdeg
    refine hβ0 ?_
    have h0 : (PR.coeff β : Ω) = 0 := by
      have := hPd.coeff_eq_zero hdeg
      rwa [← hPR, coeff_map] at this
    rw [coeff_map, show PR.coeff β = 0 from Subtype.ext h0, map_zero]
  have hsc : eval (fun j => τ * v j) PQ = τ ^ d * eval v PQ := by
    rw [eval_eq', eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [← hPQd β (mem_support_iff.1 hβ), Finsupp.degree_eq_sum]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  have hPQ1 : absVal (eval v PQ) = 1 := by
    rw [← hv]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [hv, ← map_sub]
    refine absVal_eval_lt_one_of_coeff (fun β => ?_) hv1
    rw [coeff_sub, coeff_map, ← hPR, coeff_map]
    exact hQ.near (PR.coeff β)
  have hQP : Q (eval yR PR) = τ ^ d * eval v PQ := by
    rw [← hsc]
    have hQy' : (Q.toRingHom : C.ring →+* Ω) ∘ yR = fun j => τ * v j := funext fun j => hQy j
    have hk := key (Q.toRingHom : C.ring →+* Ω) yR PR
    rw [hQy'] at hk
    exact hk
  rw [hhR, map_add, hQP, map_sum]
  simp only [map_mul]
  rcases eq_or_ne (absVal τ ^ d) 0 with h0 | h0
  · have : IsEmpty (Fin C.r) := ⟨fun i => by
      have := hzτ i
      rw [h0] at this
      exact (not_lt.2 zero_le) this⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add, map_mul, map_pow, hPQ1, mul_one]
  · rw [absVal.map_add_eq_of_lt_right, map_mul, map_pow, hPQ1, mul_one]
    · rw [map_mul, map_pow, hPQ1, mul_one]
      refine absVal.map_sum_lt h0 fun i _ => ?_
      rw [map_mul, show Q (zR i) = C.z i from hQz i]
      exact (mul_le_of_le_one_left zero_le (hQ.absVal_map_le_one (f := gR i) (hR _ (hg i)))).trans_lt
        (hzτ i)

end IsRegularLocalChart

/-- `exists_ballPoint_map_y` with `u = 0`: a ball point of the ring of a regular local chart that fixes `z` and `w` and kills `y`. -/
example {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} (hC : IsRegularLocalChart L C) :
    ∃ Q : C.ring →ₐ[k] Ω, IsBallPoint k C.ring.toSubring C.z 0 (Q.toRingHom : C.ring →+* Ω) ∧
      ∀ j, Q ⟨C.y j, hC.y_mem j⟩ = 0 := by
  obtain ⟨Q, hQ, -, hy, -⟩ := hC.exists_ballPoint_map_y 0 fun _ => by simp
  exact ⟨Q, hQ, hy⟩

end Singularity.Charts
