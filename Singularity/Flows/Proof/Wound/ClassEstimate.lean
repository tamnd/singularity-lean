/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.AnnulusNewton
import Singularity.Flows.Proof.Wound.ClassFractions

/-!
# The principal part in a residue class

This file is PR 5 of row 3 of the plan for (O') in the proof of Statement F (issue #1434), used for the removal of the poles in the descent on levels (Handbook Section 19.3, subsection "The descent on levels"). Let `P` be an algebraically closed and spherically complete field with a surjective valuation `w`, written multiplicatively as an absolute value, and let `σ : P → Q` be an isometric embedding into a spherically complete valued field `Q`.

* `Singularity.Overconvergence.gaussNorm_taylor_principalPart_le`: let `T ∈ Q` be a unit Gauss point over `P` and `a` a solution of `β(a) = β(0) + λ T^q e_i` approximated within `ε` by `G(T) / H(T)`, where `β` has a line flow `φ` and is injective on the open unit polydisc of `P`. If `H = Qc H₂` with `Qc` monic with its roots in the residue class `D(c, 1⁻)` and `H₂` without roots there, and `G_m = A_m H₂ + E_m Qc` with `deg A_m < deg Qc`, then the principal part `A_m` has Gauss norm at most `2 L B ε` around `c`.

For `ε' > ε` the solutions on an annulus around `c` give, at a radius `r < 1` above the roots of `Qc`, a point `t'` with a solution `z'`, and the flow `Z(t) = φ((t - t')^q, z')` solves the equation at every `t` of the circle through `t'`, since `t'^q + (t - t')^q = t^q`. At a second point `t` of that circle, generic for `H` and the polynomials `G_m - H Zₙ_m`, where `Zₙ` truncates `Z`, the solution from the annulus equals `Z(t)` by injectivity, so `|G_m - H Zₙ_m|_r ≤ L (2 B ε') |H|_r` around `c`. The orthogonality of the principal part then bounds `|A_m|_r` by `L (2 B ε') r^(deg Qc)`, hence `|A_m|_1` by `L (2 B ε')`, and `ε'` tends to `ε`.
-/

open Polynomial MvPowerSeries NNReal Filter Topology
open Singularity.Polydisc
open Singularity.Monomialization (gaussNorm gaussNorm_pos gaussNorm_mul gaussNorm_C_mul_prod)

namespace Singularity.Overconvergence

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {v : Valuation Q ℝ≥0}

/-- A bound at radius `r ≤ 1` on `A H₂ + E Qc` relative to `Qc H₂`, with the roots of `Qc` in the
open disc `D(0, r⁻)` and those of `H₂` outside the closed disc `D(0, r)`, bounds `A` at radius
`1`. -/
private theorem gaussNorm_one_le_of_class [IsAlgClosed P] {r δ : ℝ≥0} (hr0 : 0 < r) (hr : r ≤ 1)
    {A E Qc H₂ : P[X]} (hQc : Qc.Monic) (hQr : ∀ z ∈ Qc.roots, w z < r) (hH₂ : H₂ ≠ 0)
    (hH₂r : ∀ z ∈ H₂.roots, r < w z) (hA : A.degree < Qc.degree)
    (h : gaussNorm w r (A * H₂ + E * Qc) ≤ δ * gaussNorm w r (Qc * H₂)) :
    gaussNorm w 1 A ≤ δ := by
  rcases eq_or_ne A 0 with rfl | hA0
  · simp [Singularity.Monomialization.gaussNorm]
  have hQ : gaussNorm w r Qc ≤ r ^ Qc.natDegree := by
    have e := gaussNorm_C_mul_prod (v := w) hr0 (one_ne_zero (α := P)) Qc.roots
    rw [C_1, one_mul, prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQc
      IsAlgClosed.card_roots_eq_natDegree, map_one, one_mul] at e
    rw [e, ← IsAlgClosed.card_roots_eq_natDegree (p := Qc), ← Multiset.card_map
      (fun τ => max r (w τ))]
    refine Multiset.prod_le_pow_card _ r fun x hx => ?_
    obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.1 hx
    exact max_le le_rfl (hQr τ hτ).le
  have h1 := (gaussNorm_mul_le_add_mul (E := E) hr0 hQc hQr hH₂r hA).trans h
  rw [gaussNorm_mul hr0 hQc.ne_zero hH₂, ← mul_assoc] at h1
  have h2 : gaussNorm w r A ≤ δ * r ^ Qc.natDegree :=
    (le_of_mul_le_mul_right h1 (gaussNorm_pos hr0 hH₂)).trans (mul_le_mul_of_nonneg_left hQ zero_le)
  exact gaussNorm_one_le_of_degree_lt (natDegree_lt_natDegree hA0 hA) hr0 hr h2

private theorem add_mem_roots_of_mem_roots_taylor {F : P[X]} (hF : F ≠ 0) {c z : P}
    (hz : z ∈ (taylor c F).roots) : z + c ∈ F.roots := by
  rw [mem_roots hF]
  show F.eval (z + c) = 0
  rw [← taylor_eval]
  exact (mem_roots (mt (taylor_eq_zero c F).1 hF)).1 hz

/-- **The principal part in a residue class.** Let `T` be a unit Gauss point over `P` and `a` a
solution of `β(a) = β(0) + λ T^q e_i` with `|a_m| < ρ < 1`, approximated within `ε < ρ` by
`G(T) / H(T)`, where `β` has a line flow `φ` in the direction `i` with speed `λ` and is injective on
the open unit polydisc of `P`. If `H = Qc H₂` with `Qc` monic with all its roots in `D(c, 1⁻)`, the
roots of `H₂` outside `D(c, 1⁻)`, and `G_m = A_m H₂ + E_m Qc` with `deg A_m < deg Qc`, then
`|A_m(X + c)|_1 ≤ 2 L B ε`. -/
theorem gaussNorm_taylor_principalPart_le [IsAlgClosed P] (hsc : IsSphericallyComplete w)
    (hw : Function.Surjective w) {p e : ℕ} [ExpChar P p] {n : ℕ}
    {β : Fin n → MvPowerSeries (Fin n) P} {B : ℝ≥0} (hB1 : 1 ≤ B)
    (hB : ∀ m u, w (coeff u (β m)) ≤ B) (hJ : HasConstantNorm w (jacobian β)) {L : ℝ≥0}
    (hL : B ^ n ≤ L * w (constantCoeff (jacobian β))) {i : Fin n} {lam : P}
    (hvsc : IsSphericallyComplete v) {σ : P →+* Q} (hσ : ∀ x, v (σ x) = w x) {T : Q}
    (hT : IsUnitGaussPoint w v σ T) {a : Fin n → Q}
    (hsol : ∀ m, valueAt v a (map σ (β m)) =
      σ (constantCoeff (β m)) + if m = i then σ lam * T ^ p ^ e else 0)
    {G : Fin n → P[X]} {H : P[X]} (hH : H ≠ 0) {ε ρ : ℝ≥0} (hρ : ρ < 1)
    (haρ : ∀ m, v (a m) < ρ) (hερ : ε < ρ)
    (happ : ∀ m, v (a m - (G m).eval₂ σ T / H.eval₂ σ T) ≤ ε)
    {φ : Fin n → MvPowerSeries (Option (Fin n)) P} (hφ : LineFlows.IsLineFlow w β i lam φ)
    (hinj : ∀ b b' : Fin n → P, InOpenUnitPolydisc w b → InOpenUnitPolydisc w b' →
      (∀ m, valueAt w b (β m) = valueAt w b' (β m)) → b = b')
    (hLε : L * (2 * B * ε) < ρ) (hε : 2 * B * L ^ 2 * (2 * B * ε) < 1)
    {c : P} (hc : w c ≤ 1) {Qc H₂ : P[X]} (hHQ : H = Qc * H₂) (hQc : Qc.Monic)
    (hQr : ∀ z ∈ Qc.roots, w (z - c) < 1) (hH₂r : ∀ z ∈ H₂.roots, 1 ≤ w (z - c))
    {A Ec : Fin n → P[X]} (hGA : ∀ m, G m = A m * H₂ + Ec m * Qc)
    (hA : ∀ m, (A m).degree < Qc.degree) (m : Fin n) :
    gaussNorm w 1 (taylor c (A m)) ≤ 2 * L * B * ε := by
  classical
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hL0 : 0 < L := pos_iff_ne_zero.2 fun h0 => by
    have := (pow_pos hB0 n).trans_le hL
    rw [h0, zero_mul] at this
    exact this.false
  have hH₂ : H₂ ≠ 0 := right_ne_zero_of_mul (hHQ ▸ hH)
  have hq : p ^ e ≠ 0 := pow_ne_zero e (expChar_pos P p).ne'
  have key : ∀ ε' : ℝ≥0, ε < ε' → L * (2 * B * ε') ≤ ρ → 2 * B * L ^ 2 * (2 * B * ε') ≤ 1 →
      gaussNorm w 1 (taylor c (A m)) ≤ L * (2 * B * ε') := by
    intro ε' hεε' hLε' hε'
    have hδ : 0 < L * (2 * B * ε') :=
      mul_pos hL0 (mul_pos (mul_pos two_pos hB0) (lt_of_le_of_lt zero_le hεε'))
    obtain ⟨r₁, hr₁, hann⟩ := exists_solution_on_annulus hsc hB1 hB hJ hL hvsc hσ hT hsol hH hρ
      haρ hερ happ hεε' hLε' hε' hc
    -- a radius above `r₁` and above the roots of `Qc`
    have hs₀ : max r₁ (Qc.roots.toFinset.sup fun z => w (z - c)) < 1 :=
      max_lt hr₁ ((Finset.sup_lt_iff (by simp)).2 fun z hz => hQr z (Multiset.mem_toFinset.1 hz))
    obtain ⟨r, hsr, hr1⟩ := exists_between hs₀
    obtain ⟨π, rfl⟩ := hw r
    have hπ1 : r₁ < w π := (le_max_left _ _).trans_lt hsr
    have hπ0 : 0 < w π := lt_of_le_of_lt zero_le hπ1
    have hroot : ∀ z ∈ Qc.roots, w (z - c) < w π := fun z hz =>
      (Finset.le_sup (f := fun z => w (z - c)) (Multiset.mem_toFinset.2 hz)).trans_lt
        ((le_max_right _ _).trans_lt hsr)
    -- a first point and the flow through it
    obtain ⟨t', z', ht', -, -, -, hz'ρ, hz'β, -⟩ := hann π hπ1 hr1 0 Fin.elim0
    have hz'o : InOpenUnitPolydisc w z' := fun l => (hz'ρ l).trans_lt hρ
    set ρ' : ℝ≥0 := max (w π) ρ
    have hρ' : ρ' < 1 := max_lt hr1 hρ
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ρ' ^ (N + 1) < L * (2 * B * ε') := by
      obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hδ hρ'
      exact ⟨N, (pow_le_pow_of_le_one zero_le hρ'.le N.le_succ).trans_lt hN⟩
    set g : Option (Fin n) → P[X] := fun o => o.elim ((Polynomial.X - Polynomial.C t') ^ p ^ e)
      fun l => Polynomial.C (z' l)
    set Z : Fin n → P[X] := fun l => clearedTrunc (φ l) N g 1
    -- a second point, generic for `H` and the `G_m - H Z_m`
    obtain ⟨t, z, ht, hHt0, hHt, hDt, hzρ, hzβ, hzx⟩ :=
      hann π hπ1 hr1 n fun l => G l - H * Z l
    have htt' : w (t - t') ≤ w π := by
      have e : t - t' = (t - c) - (t' - c) := by ring
      rw [e]
      exact (w.map_sub _ _).trans (max_le ht.le ht'.le)
    have hs : w ((t - t') ^ p ^ e) ≤ w π := by
      rw [map_pow]
      exact (pow_le_of_le_one zero_le ((htt'.trans hr1.le)) hq).trans htt'
    obtain ⟨hZo, hZβ⟩ := hφ.valueAt_point hsc hB hz'o (hs.trans_lt hr1)
    have hzZ := hinj z _ (fun l => (hzρ l).trans_lt hρ) hZo fun m => by
      rw [hzβ m, hZβ m, hz'β m]
      split_ifs
      · rw [sub_pow_expChar_pow]
        ring
      · ring
    have hZt : ∀ l, (Z l).eval t = ∑ u ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N),
        coeff u (φ l) * pointMonomial (fun o : Option (Fin n) => o.elim ((t - t') ^ p ^ e) z') u := by
      intro l
      have h : (Z l).eval t = (1 : P[X]).eval t ^ (Fintype.card (Option (Fin n)) * N) *
          ∑ u ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N),
            coeff u (φ l) * pointMonomial (fun o => (g o).eval t / (1 : P[X]).eval t) u :=
        eval₂_clearedTrunc (φ l) N g 1 (RingHom.id P) t (by simp)
      have hg : ∀ o, (g o).eval t = o.elim ((t - t') ^ p ^ e) z' := by
        intro o
        cases o <;> simp [g]
      simpa only [Polynomial.eval_one, one_pow, one_mul, div_one, hg] using h
    have hD : ∀ m, gaussNorm w (w π) (taylor c (G m - H * Z m)) ≤
        L * (2 * B * ε') * gaussNorm w (w π) (taylor c H) := fun m => by
      rw [← hDt m, ← hHt]
      have e : (G m - H * Z m).eval t =
          H.eval t * ((z m - (Z m).eval t) - (z m - (G m).eval t / H.eval t)) := by
        rw [Polynomial.eval_sub, Polynomial.eval_mul]
        field_simp
        ring
      rw [e, map_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ((w.map_sub _ _).trans (max_le ?_ (hzx m))) zero_le
      rw [hzZ, hZt m]
      refine (valuation_valueAt_sub_sum_Iic_le hsc (hφ.coeff_le m) hρ' (fun o => ?_) N).trans
        ((one_mul _).trans_le hN.le)
      cases o with
      | none => exact hs.trans (le_max_left _ _)
      | some l => exact (hz'ρ l).trans (le_max_right _ _)
    -- the orthogonality of the principal part around `c`
    refine gaussNorm_one_le_of_class hπ0 hr1.le (E := taylor c (Ec m - H₂ * Z m))
      (hQc := show (taylor c Qc).leadingCoeff = 1 by rw [leadingCoeff_taylor]; exact hQc)
      (fun z hz => ?_) ((taylor_injective c).ne_iff' (map_zero _) |>.2 hH₂) (fun z hz => ?_)
      (by rw [degree_taylor, degree_taylor]; exact hA m) ?_
    · simpa using hroot _ (add_mem_roots_of_mem_roots_taylor hQc.ne_zero hz)
    · simpa using hr1.trans_le (hH₂r _ (add_mem_roots_of_mem_roots_taylor hH₂ hz))
    · rw [← taylor_mul, ← taylor_mul, ← taylor_mul, ← map_add, ← hHQ]
      convert hD m using 3
      rw [hGA m, hHQ]
      ring
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
  have hev : ∀ᶠ ε' in 𝓝 ε, L * (2 * B * ε') < ρ ∧ 2 * B * L ^ 2 * (2 * B * ε') < 1 ∧
      2 * L * B * ε' < y :=
    ((by fun_prop : Continuous fun ε' : ℝ≥0 => L * (2 * B * ε')).continuousAt.eventually_lt
      continuousAt_const hLε).and
    (((by fun_prop : Continuous fun ε' : ℝ≥0 => 2 * B * L ^ 2 * (2 * B * ε')).continuousAt.eventually_lt
      continuousAt_const hε).and
    ((by fun_prop : Continuous fun ε' : ℝ≥0 => 2 * L * B * ε').continuousAt.eventually_lt
      continuousAt_const hy))
  obtain ⟨ε', ⟨h1, h2, h3⟩, h4⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi ε))).exists
  calc gaussNorm w 1 (taylor c (A m)) ≤ L * (2 * B * ε') := key ε' h4 h1.le h2.le
    _ = 2 * L * B * ε' := by ring
    _ ≤ y := h3.le

end Singularity.Overconvergence
