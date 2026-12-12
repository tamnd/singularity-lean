/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChartFlat
import Singularity.Charts.ToricRefinement

/-!
# The toric exchange of a monomial chart (Lemma V, toric part)

Item SC15 of the plan of Statement C (issue #1435), the value case of the descent step. Let `C′ = (R′; z′; y′; w′)` be a monomial chart of a subfield `F` with lattice `Λ′ = ⊕ ℤ ord z′_i`, and let `u` with `|u| < 1` have `N ord u = Σ ν_i ord z′_i` with `N ≥ 1` and `gcd(N, ν) = 1`, so that `N` is the least such multiple. Put `ϖ = u^N / z′^ν`, a series with `|ϖ| = 1`. The toric exchange replaces the monomial coordinates `z′` by a positive basis `ζ` of `Λ̃ = Λ′ + ℤ ord u`, lifted to Laurent monomials in `z′` and `u`. Then every `z′_i` and `u` is a power of `ϖ` times a monomial in `ζ` with exponents in `ℕ`, the exponents of `u` are all at least `1`, and every `ζ_j` occurs in the product `z′_1 ⋯ z′_r`. No root is taken: `ζ_j` and `ϖ` are Laurent monomials in `z′` and `u`.

The lattice algebra: the kernel of `(a, b) ↦ Σ a_i ord z′_i + b ord u` on `ℤ^r × ℤ` is `ℤ (-ν, N)`, because the orders of `z′` are independent and `gcd(N, ν) = 1`. So a Laurent monomial `z′^a u^b` of order `0` is a power of `ϖ`. The basis of `Λ̃` comes from Proposition 13.2.2(a) (`Monomialization.exists_basis_one_le_repr`), and `Λ̃` has rank `r` because `Λ′ ⊆ Λ̃ ⊆ N⁻¹ Λ′`.

The file also fixes the vocabulary of the exchanged chart, which the chart part of Lemma V uses: the chart `exchangeChart` with model `A′[ζ, ϖ]`, monomial coordinates `ζ`, non-monomial coordinates `(y′, h̃(ϖ))` and residue coordinates `w♮`, the minimality of the residue polynomial `IsResidueMinpoly`, and the data `IsExchangeData`.

## Main results

* `exists_exchangeBasis`: the lattice part of Lemma V. Its inputs are the independence and positivity of the orders of `z′`, `|u| < 1`, `N ≥ 1`, `gcd(N, ν) = 1` and `|ϖ| = 1`.
* `IsMonomialChart.exists_isExchangeData`: the exchange data with `w♮ = w′`, when the residue of `ϖ` is separable over `k(res w′)`. The general case over a perfect field, with `w♮` taken from `w′` and `ϖ`, is `IsMonomialChart.exists_isExchangeData_of_perfectRing` in `Singularity.Charts.Proof.ChartExchangeResidue`.

## Choices

The positivity of `ζ` is the weak form used by step 9 of the proof of Lemma V: the exponents of every `z′_i` lie in `ℕ`, those of `u` are at least `1`, and every `ζ_j` occurs in `z′_1 ⋯ z′_r`. The stronger form of the setting of Lemma V, with every `ord z′_i` of coordinates at least `1`, holds for the basis built here, but it is not part of `IsExchangeData`, so that other bases (such as the basis `(s, v)` of the mirror example) qualify. The lattice part does not use that `u` is transcendental over `F`. The case of an inseparable residue of `ϖ`, where `w♮` must contain `ϖ`, is treated in `Singularity.Charts.Proof.ChartExchangeResidue`.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The exchanged chart of `C` (Lemma V): model `A′[ζ, ϖ]`, monomial coordinates `ζ`, non-monomial coordinates `(y′, Y)` and residue coordinates `w′`. -/
noncomputable def Chart.exchange (C : Chart k κ) (ζ : Fin C.r → HahnSeries ℝ κ)
    (ϖ Y : HahnSeries ℝ κ) (w' : Fin C.s → HahnSeries ℝ κ) : Chart k κ where
  model := Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range ζ ∪ {ϖ})
  r := C.r
  c := C.c + 1
  s := C.s
  z := ζ
  y := Fin.snoc (α := fun _ => HahnSeries ℝ κ) C.y Y
  w := w'

/-- The unit `ϖ = u^N / z′^ν` of the toric exchange. -/
noncomputable def exchangeUnit (C : Chart k κ) (u : HahnSeries ℝ κ) (N : ℕ)
    (ν : Fin C.r → ℤ) : HahnSeries ℝ κ :=
  u ^ N / zMonomial C ν

/-- The chart of Lemma V: `C.exchange ζ ϖ (h̃(ϖ)) w′` for `ϖ = u^N / z′^ν`. -/
noncomputable def exchangeChart (C : Chart k κ) (u : HahnSeries ℝ κ) (N : ℕ)
    (ν : Fin C.r → ℤ) (h : Polynomial (HahnSeries ℝ κ)) (ζ : Fin C.r → HahnSeries ℝ κ)
    (w' : Fin C.s → HahnSeries ℝ κ) : Chart k κ :=
  C.exchange ζ (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν)) w'

/-- `h` is a monic lift to `R′[T]` of the minimal polynomial of the residue of `ϖ` over the residue field of `R′`, stated without residue fields: `|h(ϖ)| < 1`, and every `f ∈ R′[T]` with `|f(ϖ)| < 1` is `h g + q` with `g ∈ R′[T]` and the coefficients of `q` in the maximal ideal of `R′`. -/
structure IsResidueMinpoly (C : Chart k κ) (ϖ : HahnSeries ℝ κ)
    (h : Polynomial (HahnSeries ℝ κ)) : Prop where
  monic : h.Monic
  coeff_mem : ∀ i, h.coeff i ∈ C.ring
  absVal_eval_lt_one : absVal (h.eval ϖ) < 1
  dvd_of_absVal_lt_one : ∀ f : Polynomial (HahnSeries ℝ κ), (∀ i, f.coeff i ∈ C.ring) →
    absVal (f.eval ϖ) < 1 → ∃ g q : Polynomial (HahnSeries ℝ κ), (∀ i, g.coeff i ∈ C.ring) ∧
      (∀ i, q.coeff i ∈ C.ring ∧ absVal (q.coeff i) < 1) ∧ f = h * g + q

/-- The data of Lemma V for the chart `C` of `L`, the element `u`, the relation `N ord u = Σ ν_i ord z_i`, the polynomial `h`, the new monomial coordinates `ζ` and the residue coordinates `w′`. The positivity is the weak form of step 9: the exponents of each `z_i` lie in `ℕ`, and every `ζ_j` occurs in `z_1 ⋯ z_r`. -/
structure IsExchangeData (L : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ)
    (u : HahnSeries ℝ κ) (N : ℕ) (ν : Fin C.r → ℤ) (h : Polynomial (HahnSeries ℝ κ))
    (ζ : Fin C.r → HahnSeries ℝ κ) (w' : Fin C.s → HahnSeries ℝ κ) : Prop where
  transcendental : Transcendental L u
  ratRank_eq : ratRank (adjoinTuple L ![u]) = ratRank L
  residueTrdeg_eq : residueTrdeg (adjoinTuple L ![u]) = residueTrdeg L
  absVal_exchangeUnit : absVal (exchangeUnit C u N ν) = 1
  minpoly : IsResidueMinpoly C (exchangeUnit C u N ν) h
  ζ_ne_zero : ∀ j, ζ j ≠ 0
  absVal_ζ_lt_one : ∀ j, absVal (ζ j) < 1
  order_linearIndependent : LinearIndependent ℤ fun j => (ζ j).order
  ζ_eq : ∀ j, ∃ (p : Fin C.r → ℤ) (q : ℤ), ζ j = zMonomial C p * u ^ q
  z_eq : ∀ i, ∃ (β : Fin C.r → ℕ) (n : ℤ),
    C.z i = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ β j
  prod_z_eq : ∃ (δ : Fin C.r → ℕ) (n : ℤ), (∀ j, 1 ≤ δ j) ∧
    ∏ i, C.z i = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ δ j
  u_eq : ∃ (γ : Fin C.r → ℕ) (n : ℤ), u = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ γ j
  w'_mem : ∀ l, w' l ∈ Set.range C.w ∨ w' l = exchangeUnit C u N ν
  residue_algebraicIndependent : AlgebraicIndependent k fun l => residue (w' l)
  residue_isSeparable : ∀ f ∈ C.ring,
    IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (w' l))) (residue f)
  residue_isSeparable_unit :
    IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (w' l)))
      (residue (exchangeUnit C u N ν))

section Lattice

variable {C : Chart k κ} {u : HahnSeries ℝ κ}

/-- A non-zero series of absolute value less than `1` has positive order. -/
private theorem order_pos_of_absVal_lt_one' {f : HahnSeries ℝ κ} (hf0 : f ≠ 0)
    (hf : absVal f < 1) : 0 < f.order := by
  rw [absVal_of_ne_zero hf0, Real.toNNReal_lt_one, Real.exp_lt_one_iff] at hf
  linarith

/-- The Laurent monomial `z^a u^b` in the monomial coordinates of `C` and `u`. -/
private noncomputable def lmono (C : Chart k κ) (u : HahnSeries ℝ κ)
    (x : (Fin C.r → ℤ) × ℤ) : HahnSeries ℝ κ :=
  zMonomial C x.1 * u ^ x.2

private theorem lmono_ne_zero (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0) (x : (Fin C.r → ℤ) × ℤ) :
    lmono C u x ≠ 0 :=
  mul_ne_zero (zMonomial_ne_zero hz _) (zpow_ne_zero _ hu)

private theorem lmono_add (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0) (x y : (Fin C.r → ℤ) × ℤ) :
    lmono C u (x + y) = lmono C u x * lmono C u y := by
  simp only [lmono, Prod.fst_add, Prod.snd_add, zMonomial_add hz, zpow_add₀ hu]
  ring

private theorem lmono_zsmul (n : ℤ) (x : (Fin C.r → ℤ) × ℤ) :
    lmono C u (n • x) = lmono C u x ^ n := by
  simp only [lmono, Prod.smul_fst, Prod.smul_snd, zMonomial_zsmul, smul_eq_mul, mul_zpow,
    zpow_mul']

private theorem lmono_sum (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0) {ι : Type*} (s : Finset ι)
    (x : ι → (Fin C.r → ℤ) × ℤ) : lmono C u (∑ j ∈ s, x j) = ∏ j ∈ s, lmono C u (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lmono, zMonomial_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, lmono_add hz hu, ih]

/-- The orders of the Laurent monomials: `(a, b) ↦ Σ a_i ord z_i + b ord u`. -/
private noncomputable def lord (C : Chart k κ) (u : HahnSeries ℝ κ) :
    (Fin C.r → ℤ) × ℤ →ₗ[ℤ] ℝ :=
  (zOrder C).toIntLinearMap.coprod (LinearMap.toSpanSingleton ℤ ℝ u.order)

private theorem lord_apply (x : (Fin C.r → ℤ) × ℤ) :
    lord C u x = zOrder C x.1 + x.2 * u.order := by
  simp [lord, zsmul_eq_mul]

private theorem order_lmono (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0) (x : (Fin C.r → ℤ) × ℤ) :
    (lmono C u x).order = lord C u x := by
  let ψ : (Fin C.r → ℤ) × ℤ →+ ℝ := AddMonoidHom.mk' (fun x => (lmono C u x).order) fun x y => by
    rw [lmono_add hz hu, HahnSeries.order_mul (lmono_ne_zero hz hu x) (lmono_ne_zero hz hu y)]
  have h1 : ψ (0, 1) = u.order := by simp [ψ, lmono, zMonomial_zero]
  have h2 : ∀ a, ψ (a, 0) = zOrder C a := fun a => by
    simp [ψ, lmono, order_zMonomial hz]
  have hx : x = (x.1, 0) + x.2 • ((0 : Fin C.r → ℤ), (1 : ℤ)) := by ext <;> simp
  show ψ x = _
  rw [hx, map_add, map_zsmul, h1, h2, lord_apply]
  simp [zsmul_eq_mul]

/-- The kernel of the lattice map: if `N ord u = Σ ν_i ord z_i` with `gcd(N, ν) = 1` and the orders of `z` are independent, then `Σ a_i ord z_i + b ord u = 0` forces `(a, b) = m (-ν, N)`. -/
private theorem eq_of_lord_eq_zero (hord : LinearIndependent ℤ fun i => (C.z i).order)
    {N : ℕ} (hN : 0 < N) {ν : Fin C.r → ℤ}
    (hgcd : ∀ d : ℤ, d ∣ (N : ℤ) → (∀ i, d ∣ ν i) → IsUnit d)
    (hrel : (N : ℝ) * u.order = zOrder C ν) {x : (Fin C.r → ℤ) × ℤ} (hx : lord C u x = 0) :
    ∃ m : ℤ, x = m • (-ν, (N : ℤ)) := by
  obtain ⟨a, b⟩ := x
  rw [lord_apply] at hx
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  -- `N a + b ν = 0`
  have hlin : (N : ℤ) • a + b • ν = 0 := by
    refine zOrder_injective hord ?_
    rw [map_add, map_zsmul, map_zsmul, map_zero, ← hrel]
    have : (N : ℝ) * (zOrder C a + b * u.order) = 0 := by rw [hx, mul_zero]
    simp only [zsmul_eq_mul, Int.cast_natCast]
    linarith
  have hcoord : ∀ i, (N : ℤ) * a i = -(b * ν i) := fun i => by
    have := congrFun hlin i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith
  -- `N` divides `b`, through the ideal generated by `N` and `ν`
  have hb : (N : ℤ) ∣ b := by
    let I : Ideal ℤ := Ideal.span (insert (N : ℤ) (Set.range ν))
    obtain ⟨g, hg⟩ := (inferInstance : I.IsPrincipal)
    have hgen : ∀ x ∈ insert (N : ℤ) (Set.range ν), g ∣ x := fun x hx => by
      have : x ∈ I := Ideal.subset_span hx
      rw [hg] at this
      exact Ideal.mem_span_singleton.1 (by simpa using this)
    have hg1 : IsUnit g := hgcd g (hgen _ (Set.mem_insert _ _))
      fun i => hgen _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have hI : (1 : ℤ) ∈ I := by
      rw [hg]
      exact Ideal.mem_span_singleton.2 hg1.dvd
    have key : ∀ y ∈ I, (N : ℤ) ∣ b * y := fun y hy => by
      refine Submodule.span_induction (p := fun y _ => (N : ℤ) ∣ b * y) ?_ ?_ ?_ ?_ hy
      · rintro y (rfl | ⟨i, rfl⟩)
        · exact Dvd.intro_left _ rfl
        · exact ⟨-a i, by rw [mul_neg, hcoord i, neg_neg]⟩
      · simp
      · intro y z _ _ hy hz
        rw [mul_add]
        exact dvd_add hy hz
      · intro c y _ hy
        rw [smul_eq_mul, mul_left_comm]
        exact dvd_mul_of_dvd_right hy c
    simpa using key 1 hI
  obtain ⟨m, rfl⟩ := hb
  refine ⟨m, Prod.ext (funext fun i => ?_) ?_⟩
  · have := hcoord i
    simp only [Prod.smul_fst, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    refine mul_left_cancel₀ hN0 ?_
    linarith
  · simp [mul_comm]

private theorem lmono_neg_nu {N : ℕ} {ν : Fin C.r → ℤ} (m : ℤ) :
    lmono C u (m • (-ν, (N : ℤ))) = exchangeUnit C u N ν ^ m := by
  rw [lmono_zsmul, lmono, exchangeUnit, div_eq_mul_inv, mul_comm]
  congr 1
  rw [zpow_natCast, ← zpow_neg_one, ← zMonomial_zsmul, neg_one_zsmul]

end Lattice

/-- The lattice part of Lemma V (step 1 of its proof). Let the orders of the monomial coordinates of `C` be independent and positive, `|u| < 1`, `N ≥ 1`, `gcd(N, ν) = 1`, and `|ϖ| = 1` for `ϖ = u^N / z^ν`. Then there are Laurent monomials `ζ_j = z^{p_j} u^{q_j}` with independent positive orders such that every `z_i` and `u` is a power of `ϖ` times a monomial in `ζ` with exponents in `ℕ`, the exponents of `u` are at least `1`, and so are those of `z_1 ⋯ z_r`. -/
theorem exists_exchangeBasis {C : Chart k κ} (hz : ∀ i, C.z i ≠ 0)
    (hz1 : ∀ i, absVal (C.z i) < 1) (hord : LinearIndependent ℤ fun i => (C.z i).order)
    {u : HahnSeries ℝ κ} (hu1 : absVal u < 1) {N : ℕ} (hN : 0 < N) {ν : Fin C.r → ℤ}
    (hgcd : ∀ d : ℤ, d ∣ (N : ℤ) → (∀ i, d ∣ ν i) → IsUnit d)
    (h1 : absVal (exchangeUnit C u N ν) = 1) :
    ∃ ζ : Fin C.r → HahnSeries ℝ κ, (∀ j, ζ j ≠ 0) ∧ (∀ j, absVal (ζ j) < 1) ∧
      (LinearIndependent ℤ fun j => (ζ j).order) ∧
      (∀ j, ∃ (p : Fin C.r → ℤ) (q : ℤ), ζ j = zMonomial C p * u ^ q) ∧
      (∀ i, ∃ (β : Fin C.r → ℕ) (n : ℤ), C.z i = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ β j) ∧
      (∃ (δ : Fin C.r → ℕ) (n : ℤ), (∀ j, 1 ≤ δ j) ∧
        ∏ i, C.z i = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ δ j) ∧
      ∃ (γ : Fin C.r → ℕ) (n : ℤ), (∀ j, 1 ≤ γ j) ∧
        u = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ γ j := by
  classical
  set ϖ := exchangeUnit C u N ν with hϖ
  have hϖ0 : ϖ ≠ 0 := fun h => by simp [h] at h1
  have hu : u ≠ 0 := by
    rintro rfl
    exact hϖ0 (by rw [hϖ, exchangeUnit, zero_pow hN.ne', zero_div])
  -- `N ord u = Σ ν_i ord z_i`
  have hrel : (N : ℝ) * u.order = zOrder C ν := by
    have h0 := order_eq_zero_of_absVal_eq_one h1
    have hmul : u ^ N = ϖ * zMonomial C ν := by
      rw [hϖ, exchangeUnit, div_mul_cancel₀ _ (zMonomial_ne_zero hz ν)]
    have := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul hϖ0 (zMonomial_ne_zero hz ν), h0, zero_add, order_zMonomial hz,
      ← zpow_natCast] at this
    have h' := order_lmono (C := C) hz hu (0, (N : ℤ))
    simp only [lmono, zMonomial_zero, one_mul, lord_apply, map_zero, zero_add,
      Int.cast_natCast] at h'
    rw [← h', this]
  -- the lattice `Λ̃ = Λ + ℤ ord u` and its rank
  set Λt := LinearMap.range (lord C u) with hΛt
  have hmem : ∀ x, lord C u x ∈ Λt := fun x => LinearMap.mem_range_self _ x
  have hrank : Module.finrank ℤ Λt = C.r := by
    apply le_antisymm
    · -- `x ↦ N x` maps `Λ̃` injectively into `Λ ≅ ℤ^r`
      let zL := (zOrder C).toIntLinearMap
      have hzL : Function.Injective zL := zOrder_injective hord
      let f : Λt →ₗ[ℤ] LinearMap.range zL :=
        LinearMap.codRestrict _ ((N : ℤ) • Λt.subtype) fun x => by
          obtain ⟨y, hy⟩ := LinearMap.mem_range.1 x.2
          refine ⟨(N : ℤ) • y.1 + y.2 • ν, ?_⟩
          have e1 : zL ((N : ℤ) • y.1 + y.2 • ν) = (N : ℤ) • zOrder C y.1 + y.2 • zOrder C ν := by
            simp only [zL, AddMonoidHom.coe_toIntLinearMap, map_add, map_zsmul]
          rw [e1]
          simp only [LinearMap.smul_apply, Submodule.coe_subtype, ← hy, lord_apply, ← hrel,
            zsmul_eq_mul, Int.cast_natCast]
          ring
      have hf : Function.Injective f := by
        intro x y hxy
        have := congrArg Subtype.val hxy
        simp only [f, LinearMap.codRestrict_apply, LinearMap.smul_apply, Submodule.coe_subtype,
          zsmul_eq_mul, Int.cast_natCast] at this
        exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hN.ne') this)
      have := LinearMap.finrank_le_finrank_of_injective
        (f := (LinearEquiv.ofInjective zL hzL).symm.toLinearMap.comp f)
        fun a a' h => hf ((LinearEquiv.ofInjective zL hzL).symm.injective h)
      simpa using this
    · let g : (Fin C.r → ℤ) →ₗ[ℤ] Λt :=
        LinearMap.codRestrict _ ((lord C u).comp (LinearMap.inl ℤ _ ℤ)) fun a => hmem _
      have hg : Function.Injective g := by
        intro a a' h
        have := congrArg Subtype.val h
        simp only [g, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.inl_apply,
          lord_apply, Int.cast_zero, zero_mul, add_zero] at this
        exact zOrder_injective hord this
      simpa using LinearMap.finrank_le_finrank_of_injective hg
  -- a positive basis of `Λ̃` in which `ord z_i` and `ord u` have coordinates at least `1`
  let zi : Fin C.r → Λt := fun i => ⟨lord C u (Pi.single i 1, 0), hmem _⟩
  let ue : Λt := ⟨lord C u (0, 1), hmem _⟩
  have hzi : ∀ i, (zi i : ℝ) = (C.z i).order := fun i => by
    have := order_lmono (C := C) hz hu (Pi.single i 1, 0)
    simp only [lmono, zMonomial_single, zpow_zero, mul_one] at this
    exact this.symm
  have hue : (ue : ℝ) = u.order := by simp [ue, lord_apply]
  obtain ⟨b, hbpos, hbS⟩ := exists_basis_one_le_repr Λt.subtype.toAddMonoidHom
    Subtype.val_injective (insert ue (Finset.univ.image zi)) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simpa [hue] using order_pos_of_absVal_lt_one' hu hu1
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        simpa [hzi] using order_pos_of_absVal_lt_one' (hz i) (hz1 i))
  set b' := b.reindex (finCongr hrank) with hb'
  have hb'pos : ∀ j, 0 < (b' j : ℝ) := fun j => by simpa [hb'] using hbpos _
  have hb'S : ∀ x ∈ insert ue (Finset.univ.image zi), ∀ j, 1 ≤ b'.repr x j := fun x hx j => by
    simpa [hb'] using hbS x hx _
  -- lift the basis to Laurent monomials
  have hlift : ∀ j, ∃ x, lord C u x = b' j := fun j => LinearMap.mem_range.1 (b' j).2
  choose xs hxs using hlift
  let ζ : Fin C.r → HahnSeries ℝ κ := fun j => lmono C u (xs j)
  have hζord : ∀ j, (ζ j).order = b' j := fun j => by rw [order_lmono hz hu, hxs]
  -- every Laurent monomial is a power of `ϖ` times a monomial in `ζ`
  have hexp : ∀ x, ∃ m : ℤ, lmono C u x = ϖ ^ m * ∏ j, ζ j ^ b'.repr ⟨lord C u x, hmem x⟩ j := by
    intro x
    set c := b'.repr ⟨lord C u x, hmem x⟩
    have hker : lord C u (x - ∑ j, c j • xs j) = 0 := by
      rw [map_sub, map_sum, sub_eq_zero]
      have hsum : ∑ j, c j • (b' j : ℝ) = lord C u x := by
        have := congrArg Subtype.val (b'.sum_repr ⟨lord C u x, hmem x⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at this
        exact this
      rw [← hsum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, hxs]
    obtain ⟨m, hm⟩ := eq_of_lord_eq_zero hord hN hgcd hrel hker
    refine ⟨m, ?_⟩
    have hx : x = m • (-ν, (N : ℤ)) + ∑ j, c j • xs j := by rw [← hm, sub_add_cancel]
    conv_lhs => rw [hx]
    rw [lmono_add hz hu, lmono_neg_nu, lmono_sum hz hu]
    simp only [lmono_zsmul, ζ, hϖ]
  have hnat : ∀ (x : (Fin C.r → ℤ) × ℤ), (∀ j, 0 ≤ b'.repr ⟨lord C u x, hmem x⟩ j) →
      ∃ (β : Fin C.r → ℕ) (n : ℤ), (∀ j, (β j : ℤ) = b'.repr ⟨lord C u x, hmem x⟩ j) ∧
        lmono C u x = ϖ ^ n * ∏ j, ζ j ^ β j := by
    intro x hx
    obtain ⟨m, hm⟩ := hexp x
    refine ⟨fun j => (b'.repr ⟨lord C u x, hmem x⟩ j).toNat, m,
      fun j => Int.toNat_of_nonneg (hx j), ?_⟩
    rw [hm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (hx j)]
  have hzrepr : ∀ i j, 1 ≤ b'.repr ⟨lord C u (Pi.single i 1, 0), hmem _⟩ j := fun i j =>
    hb'S (zi i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))) j
  refine ⟨ζ, fun j => lmono_ne_zero hz hu _, fun j => ?_, ?_, fun j => ⟨(xs j).1, (xs j).2, rfl⟩,
    fun i => ?_, ?_, ?_⟩
  · exact absVal_lt_one_of_order_pos (by rw [hζord]; exact hb'pos j)
  · have : (fun j => (ζ j).order) = Λt.subtype ∘ b' := funext fun j => hζord j
    rw [this]
    exact b'.linearIndependent.map' _ (Submodule.ker_subtype _)
  · obtain ⟨β, n, -, h⟩ := hnat (Pi.single i 1, 0) fun j => le_trans zero_le_one (hzrepr i j)
    refine ⟨β, n, ?_⟩
    rw [← h]
    simp [lmono, zMonomial_single]
  · have hsum : (⟨lord C u (fun _ => 1, 0), hmem _⟩ : Λt) =
        ∑ i, ⟨lord C u (Pi.single i 1, 0), hmem _⟩ := by
      have hx : ((fun _ => (1 : ℤ)), (0 : ℤ)) =
          ∑ i : Fin C.r, ((Pi.single i (1 : ℤ) : Fin C.r → ℤ), (0 : ℤ)) := by
        refine Prod.ext (funext fun j => ?_) ?_
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      apply Subtype.ext
      simp only [Submodule.coe_sum]
      rw [hx, map_sum]
    have hrep : ∀ j, b'.repr ⟨lord C u (fun _ => 1, 0), hmem _⟩ j =
        ∑ i, b'.repr ⟨lord C u (Pi.single i 1, 0), hmem _⟩ j := fun j => by
      rw [hsum, map_sum, Finsupp.finsetSum_apply]
    have hge : ∀ j, 1 ≤ b'.repr ⟨lord C u (fun _ => 1, 0), hmem _⟩ j := fun j => by
      rw [hrep]
      exact le_trans (hzrepr j j) (Finset.single_le_sum (fun i _ => le_trans zero_le_one
        (hzrepr i j)) (Finset.mem_univ j))
    obtain ⟨δ, n, hδ, h⟩ := hnat (fun _ => 1, 0) fun j => le_trans zero_le_one (hge j)
    refine ⟨δ, n, fun j => ?_, ?_⟩
    · have := hge j
      rw [← hδ j] at this
      exact_mod_cast this
    · rw [← h]
      simp [lmono, zMonomial]
  · have hge : ∀ j, 1 ≤ b'.repr ⟨lord C u (0, 1), hmem _⟩ j :=
      hb'S ue (Finset.mem_insert_self _ _)
    obtain ⟨γ, n, hγ, h⟩ := hnat (0, 1) fun j => le_trans zero_le_one (hge j)
    refine ⟨γ, n, fun j => ?_, ?_⟩
    · have := hge j
      rw [← hγ j] at this
      exact_mod_cast this
    · rw [← h]
      simp [lmono, zMonomial_zero]

/-- Lemma V, the exchange data in the separable case: for a monomial chart `C` of `L` and `u` with `|u| < 1`, transcendental and valuation-algebraic over `L`, with `N ord u = Σ ν_i ord z_i`, `gcd(N, ν) = 1` and `|ϖ| = 1`, a residue polynomial `h` of `ϖ`, and the residue of `ϖ` separable over `k(res w)`, the exchange data hold with residue coordinates `w♮ = w`, and the exponents of `u` in `ζ` are at least `1`. -/
theorem IsMonomialChart.exists_isExchangeData {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} {u : HahnSeries ℝ κ} (hC : IsMonomialChart L C)
    (hu : Transcendental L u) (hrr : ratRank (adjoinTuple L ![u]) = ratRank L)
    (hs : residueTrdeg (adjoinTuple L ![u]) = residueTrdeg L) (hu1 : absVal u < 1)
    {N : ℕ} (hN : 0 < N) {ν : Fin C.r → ℤ}
    (hgcd : ∀ d : ℤ, d ∣ (N : ℤ) → (∀ i, d ∣ ν i) → IsUnit d)
    (h1 : absVal (exchangeUnit C u N ν) = 1) {h : Polynomial (HahnSeries ℝ κ)}
    (hh : IsResidueMinpoly C (exchangeUnit C u N ν) h)
    (hsep : IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (C.w l)))
      (residue (exchangeUnit C u N ν))) :
    ∃ ζ : Fin C.r → HahnSeries ℝ κ, IsExchangeData L C u N ν h ζ C.w ∧
      ∃ (γ : Fin C.r → ℕ) (n : ℤ), (∀ j, 1 ≤ γ j) ∧
        u = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ γ j := by
  obtain ⟨ζ, hζ0, hζ1, hζind, hζeq, hzeq, hprod, γ, n, hγ, hueq⟩ :=
    exists_exchangeBasis hC.z_ne_zero hC.absVal_z_lt_one hC.order_linearIndependent hu1 hN hgcd h1
  exact ⟨ζ, ⟨hu, hrr, hs, h1, hh, hζ0, hζ1, hζind, hζeq, hzeq, hprod, ⟨γ, n, hueq⟩,
    fun l => Or.inl ⟨l, rfl⟩, hC.residue_algebraicIndependent, hC.residue_isSeparable, hsep⟩,
    γ, n, hγ, hueq⟩

end Singularity.Charts
