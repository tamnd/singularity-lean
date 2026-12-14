/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.SolutionRefine
import Singularity.Charts.Proof.StableTorus
import Singularity.Charts.Proof.ChartExchangeChart

/-!
# The torus flow `θ_u` after the descent step, conditional form

This file is item SC15 of the proof of Statement C (Chapter 21 of Volume 10), in the form of comment 7649155236 §1 and §3 of issue #1435. The flow `θ_u` fixes a `k`-subalgebra `M` and acts on the push variable by `θ_u(u) = u (1 + a)`. For a polynomial `c` over `M`, write `D_n(c)` for the coefficient of `Y^n` in `c(u (1 + Y))` (`Charts.expandAt`), so that `θ_u(c(u)) = Σ_n a^n D_n(c)`.

* (i) The generator step. For a finite family of polynomials `c` over `Ω` such that every nonzero `D_n(c) / c(u)` is a monomial of the chart `C` of a solution `S` of value at most `1`, one toric refinement `C_1` of `C` keeps `S` a solution and puts every `D_n(c) / c(u)` in the ring `R_1` of `C_1` (`Charts.Datum.Solution.IsSolution.exists_toricRefine_expandAt`, and the flat form).
* (BL) The condition `Charts.HasTwistBL C A M u T`: for every polynomial `c` over `M` with `c(u) ∈ A` a monomial of `C`, every `D_n(c) / c(u)` lies in `T`.
* (ii-a) Under (BL), with `C` having monomial denominators over `A` and every element of `A` of the form `c(u)`, every element of the ring `R` of `C` is adapted relative to `T ⊇ R` (`Charts.isTwistAdapted_of_mem_ring`).
* (ii-b) Under the same hypotheses every monomial of `C` is log adapted (`Charts.isTwistLogAdapted_of_isMonomial`).
* (ii-c₀) Let `C₁` be a chart with `R ⊆ R₁` whose model is `A_C[E]`, where `E ⊆ R₁` and every element of `E` and every monomial coordinate of `C₁` is `m u_{i₀}^q` with `m` a monomial of `C` and `q ∈ ℤ`. Under (BL) relative to `H(C₁, a)`, the torus twist `θ` with `θ(u_{i₀}) = u_{i₀} (1 + a_l)` is stable at `C₁` (`Charts.isStableAt_of_torus_of_laurent`).
* (ii-c′) and (ii-d′) The cases of the exchanged chart `C♭` of Lemma V with `u = u_{i₀}` (`Charts.isStableAt_exchangeChart_of_torus`) and of a toric refinement of `C♭` (`Charts.isStableAt_toricChart_exchangeChart_of_torus`). They use only `ζ_j = z^{p_j} u_{i₀}^{q_j}` from the exchange data.

## The proofs

For (ii-a) let `f ∈ R` and `b ∈ A` a monomial with `P = f b ∈ A`, and write `b = c_b(u)`, `P = c_P(u)`. Then `D_n(c_b) / b ∈ T` by (BL). For the numerator, `R` is local:

* if `f` is a unit of `R`, then `P = f b` is a monomial (`Monomialization.isMonomial_mul`, `Monomialization.isMonomial_of_isUnitIn`), and `D_n(c_P) / b = f · D_n(c_P) / P`;
* otherwise `|f| < 1` (`Monomialization.not_isUnitIn_localRing_iff`), so `1 + f` is a unit of `R` (`Monomialization.isUnitIn_localRing_iff`, `Valuation.map_one_add_of_lt`), `b + P = b (1 + f)` is a monomial in `A` with representation `c_b + c_P`, and `D_n(c_P) / b = (1 + f) · D_n(c_b + c_P) / (b + P) - D_n(c_b) / b`.

For (ii-b) a monomial `f` of `R` has `f b ∈ A` a monomial, and (BL) for `f b` and `b` is the log adapted condition. A general monomial `e z^m` is a product of the unit `e`, the `z_i` and their inverses, and log adapted elements are closed under products and inverses (F1).

For (ii-c₀) apply `Charts.isStableAt_of_torus` with `S = A_C ∪ E`. Elements of `A_C` lie in `R`, so (ii-a) applies with `T = H(C₁, a) ⊇ R₁ ⊇ R`. An element `m u_{i₀}^q` is log adapted by (ii-b), `Charts.isTwistLogAdapted_X` and (F1), and the elements of `E` lie in `R₁ ⊆ H(C₁, a)`, so they are adapted by (F2). For (ii-c′) take `E = {ζ_j} ∪ {ϖ}` with `ϖ = (z^ν)⁻¹ u_{i₀}^N`, and for (ii-d′) add the new monomial coordinates `∏_i ζ_i^{b_{ji}}`.

For (i) the toric refinement is `Charts.Datum.Solution.IsSolution.exists_toricRefine` for `Φ` together with the nonzero ratios `D_n(c) / c(u)`: an adapted monomial of value at most `1` lies in `R_1`.

## The choices

* `D_n` of an element of `Ω` depends on the polynomial that represents it, so the hypotheses are stated for polynomials. When `u` is algebraically independent over `M` the representation is unique.
* (BL) asks for `D_n(c) / c(u)` in a subring `T`. The stability results take `T = H(C_1, a)`, which is weaker than the condition `D_n(b) ∈ b R_1` of the comment.
-/

universe u

namespace Singularity.Charts

open scoped Classical

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Twist

variable {ι : Type*} {M : Subalgebra k (HahnSeries ℝ κ)} {u : ι → HahnSeries ℝ κ}
  {T A : Subring (HahnSeries ℝ κ)} {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
  {f : HahnSeries ℝ κ}

/-- Condition (BL) of comment 7649155236 §3: for every polynomial `c` over `M` such that `c(u)` lies in `A` and is a monomial of `C`, every coefficient of `c(u (1 + Y))`, divided by `c(u)`, lies in `T`. -/
def HasTwistBL (C : Chart k κ) (A : Subring (HahnSeries ℝ κ)) (M : Subalgebra k (HahnSeries ℝ κ))
    (u : ι → HahnSeries ℝ κ) (T : Subring (HahnSeries ℝ κ)) : Prop :=
  ∀ c : MvPolynomial ι (HahnSeries ℝ κ), (∀ n, c.coeff n ∈ M) →
    MvPolynomial.eval u c ∈ A → IsMonomial C (MvPolynomial.eval u c) →
      ∀ n, (expandAt u c).coeff n / MvPolynomial.eval u c ∈ T

/-- A monomial of a chart whose monomial coordinates are nonzero is nonzero. -/
theorem IsMonomial.ne_zero (hz : ∀ i, C.z i ≠ 0) (hf : IsMonomial C f) : f ≠ 0 := by
  obtain ⟨e, he, m, rfl⟩ := hf
  exact mul_ne_zero he.2.1 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hz i))

/-- (F1) Log adapted elements are closed under integer powers. -/
theorem IsTwistLogAdapted.zpow (hf : IsTwistLogAdapted k M T u f) (n : ℤ) :
    IsTwistLogAdapted k M T u (f ^ n) := by
  have hpow : ∀ m : ℕ, IsTwistLogAdapted k M T u (f ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      exact isTwistLogAdapted_of_mem M.one_mem one_ne_zero
    | succ m ih =>
      rw [pow_succ]
      exact ih.mul hf
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hpow m
  | negSucc m =>
    rw [zpow_negSucc]
    exact (hpow _).inv

/-- (F1) Log adapted elements are closed under finite products. -/
theorem isTwistLogAdapted_prod {ι' : Type*} (s : Finset ι') {g : ι' → HahnSeries ℝ κ}
    (hg : ∀ i ∈ s, IsTwistLogAdapted k M T u (g i)) :
    IsTwistLogAdapted k M T u (∏ i ∈ s, g i) :=
  Finset.prod_induction _ _ (fun _ _ hx hy => hx.mul hy)
    (isTwistLogAdapted_of_mem M.one_mem one_ne_zero) hg

/-- **(ii-a)** Let `C` be a regular local chart with monomial denominators over the subring `A`, let every element of `A` be `c(u)` for a polynomial `c` over `M`, and assume (BL) relative to a subring `T` that contains the ring `R` of `C`. Then every `f ∈ R` is adapted relative to `T`. -/
theorem isTwistAdapted_of_mem_ring (hC : IsRegularLocalChart L C)
    (hden : HasMonomialDenominators C (A : Set (HahnSeries ℝ κ)))
    (hrep : ∀ x ∈ A, ∃ c : MvPolynomial ι (HahnSeries ℝ κ), (∀ n, c.coeff n ∈ M) ∧
      MvPolynomial.eval u c = x)
    (hBL : HasTwistBL C A M u T) (hT : ∀ x ∈ C.ring, x ∈ T) (hf : f ∈ C.ring) :
    IsTwistAdapted k M T u f := by
  obtain ⟨b, hbA, hbm, hfbA⟩ := hden.2 f hf
  obtain ⟨cb, hcbM, rfl⟩ := hrep _ hbA
  obtain ⟨cP, hcPM, hcP⟩ := hrep _ hfbA
  have hb0 : MvPolynomial.eval u cb ≠ 0 := hbm.ne_zero hC.z_ne_zero
  have hPA : MvPolynomial.eval u cP ∈ A := hcP ▸ hfbA
  refine ⟨cP, cb, hcPM, hcbM, hb0, by rw [hcP, mul_div_cancel_right₀ _ hb0],
    fun n => ⟨?_, hBL cb hcbM hbA hbm n⟩⟩
  have hA1 : ∀ x ∈ C.model, absVal x ≤ 1 := hC.model.2.2.2
  by_cases hfu : IsUnitIn C.ring f
  · have hPm : IsMonomial C (MvPolynomial.eval u cP) := by
      rw [hcP]
      exact isMonomial_mul hC.z_ne_zero (isMonomial_of_isUnitIn hfu) hbm
    have key : (expandAt u cP).coeff n / MvPolynomial.eval u cb =
        f * ((expandAt u cP).coeff n / MvPolynomial.eval u cP) := by
      rw [hcP]
      field_simp [hfu.2.1, hb0]
    rw [key]
    exact T.mul_mem (hT f hf) (hBL cP hcPM hPA hPm n)
  · have hlt : absVal f < 1 := (not_isUnitIn_localRing_iff hA1 hf).1 hfu
    have h1f : IsUnitIn C.ring (1 + f) :=
      (isUnitIn_localRing_iff hA1).2 ⟨add_mem (one_mem _) hf, Valuation.map_one_add_of_lt _ hlt⟩
    have hsum : MvPolynomial.eval u (cb + cP) = MvPolynomial.eval u cb * (1 + f) := by
      rw [map_add, hcP]
      ring
    have hsA : MvPolynomial.eval u (cb + cP) ∈ A := by
      rw [map_add]
      exact A.add_mem hbA hPA
    have hsm : IsMonomial C (MvPolynomial.eval u (cb + cP)) := by
      rw [hsum]
      exact isMonomial_mul hC.z_ne_zero hbm (isMonomial_of_isUnitIn h1f)
    have hcoef : ∀ n, (cb + cP).coeff n ∈ M := fun n => by
      have hc : (cb + cP).coeff n = cb.coeff n + cP.coeff n := by simp
      rw [hc]
      exact M.add_mem (hcbM n) (hcPM n)
    have key : (expandAt u cP).coeff n / MvPolynomial.eval u cb =
        (1 + f) * ((expandAt u (cb + cP)).coeff n / MvPolynomial.eval u (cb + cP)) -
          (expandAt u cb).coeff n / MvPolynomial.eval u cb := by
      have hc : (expandAt u cb + expandAt u cP).coeff n =
          (expandAt u cb).coeff n + (expandAt u cP).coeff n := by simp
      rw [hsum, expandAt_add, hc]
      field_simp [h1f.2.1, hb0]
      ring
    rw [key]
    exact T.sub_mem (T.mul_mem (T.add_mem T.one_mem (hT f hf)) (hBL _ hcoef hsA hsm n))
      (hBL cb hcbM hbA hbm n)

/-- A monomial of `C` that lies in the ring of `C` is log adapted, under (BL). -/
theorem isTwistLogAdapted_of_isMonomial_of_mem (hC : IsRegularLocalChart L C)
    (hden : HasMonomialDenominators C (A : Set (HahnSeries ℝ κ)))
    (hrep : ∀ x ∈ A, ∃ c : MvPolynomial ι (HahnSeries ℝ κ), (∀ n, c.coeff n ∈ M) ∧
      MvPolynomial.eval u c = x)
    (hBL : HasTwistBL C A M u T) (hfm : IsMonomial C f) (hf : f ∈ C.ring) :
    IsTwistLogAdapted k M T u f := by
  obtain ⟨b, hbA, hbm, hfbA⟩ := hden.2 f hf
  obtain ⟨cb, hcbM, rfl⟩ := hrep _ hbA
  obtain ⟨cP, hcPM, hcP⟩ := hrep _ hfbA
  have hb0 : MvPolynomial.eval u cb ≠ 0 := hbm.ne_zero hC.z_ne_zero
  have hPm : IsMonomial C (MvPolynomial.eval u cP) := by
    rw [hcP]
    exact isMonomial_mul hC.z_ne_zero hfm hbm
  exact ⟨cP, cb, hcPM, hcbM, hPm.ne_zero hC.z_ne_zero, hb0,
    by rw [hcP, mul_div_cancel_right₀ _ hb0],
    fun n => ⟨hBL cP hcPM (hcP ▸ hfbA) hPm n, hBL cb hcbM hbA hbm n⟩⟩

/-- **(ii-b)** Let `C` be a regular local chart with monomial denominators over the subring `A`, let every element of `A` be `c(u)` for a polynomial `c` over `M`, and assume (BL) relative to a subring `T`. Then every monomial of `C` is log adapted relative to `T`. -/
theorem isTwistLogAdapted_of_isMonomial (hC : IsRegularLocalChart L C)
    (hden : HasMonomialDenominators C (A : Set (HahnSeries ℝ κ)))
    (hrep : ∀ x ∈ A, ∃ c : MvPolynomial ι (HahnSeries ℝ κ), (∀ n, c.coeff n ∈ M) ∧
      MvPolynomial.eval u c = x)
    (hBL : HasTwistBL C A M u T) (hf : IsMonomial C f) : IsTwistLogAdapted k M T u f := by
  obtain ⟨e, he, m, rfl⟩ := hf
  refine IsTwistLogAdapted.mul
    (isTwistLogAdapted_of_isMonomial_of_mem hC hden hrep hBL (isMonomial_of_isUnitIn he) he.1)
    (isTwistLogAdapted_prod _ fun i _ => IsTwistLogAdapted.zpow ?_ _)
  exact isTwistLogAdapted_of_isMonomial_of_mem hC hden hrep hBL (isMonomial_z i) (hC.z_mem i)

/-- The monomial `z^p` of `C` is a monomial. -/
theorem isMonomial_zMonomial (p : Fin C.r → ℤ) : IsMonomial C (zMonomial C p) :=
  ⟨1, isUnitIn_one, p, by rw [one_mul, zMonomial]⟩

/-- Products of elements `m v^q`, with `m` a monomial of `C` and `q ∈ ℤ`, have the same form. -/
private theorem laurent_mul (hz : ∀ i, C.z i ≠ 0) {v x y : HahnSeries ℝ κ} (hv : v ≠ 0)
    (hx : ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ x = m * v ^ q)
    (hy : ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ y = m * v ^ q) :
    ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ x * y = m * v ^ q := by
  obtain ⟨m, q, hm, rfl⟩ := hx
  obtain ⟨m', q', hm', rfl⟩ := hy
  exact ⟨m * m', q + q', isMonomial_mul hz hm hm', by rw [zpow_add₀ hv]; ring⟩

/-- Integral powers of an element `m v^q`, with `m` a monomial of `C`, have the same form. -/
private theorem laurent_zpow (hz : ∀ i, C.z i ≠ 0) {v x : HahnSeries ℝ κ}
    (hx : ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ x = m * v ^ q) (n : ℤ) :
    ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ x ^ n = m * v ^ q := by
  obtain ⟨m, q, hm, rfl⟩ := hx
  exact ⟨m ^ n, q * n, isMonomial_zpow hz hm n, by rw [mul_zpow, zpow_mul]⟩

/-- Finite products of elements `m v^q`, with `m` a monomial of `C`, have the same form. -/
private theorem laurent_prod (hz : ∀ i, C.z i ≠ 0) {v : HahnSeries ℝ κ} (hv : v ≠ 0)
    {ι' : Type*} (s : Finset ι') {x : ι' → HahnSeries ℝ κ}
    (hx : ∀ i ∈ s, ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ x i = m * v ^ q) :
    ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ ∏ i ∈ s, x i = m * v ^ q :=
  Finset.prod_induction _ (fun y => ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ y = m * v ^ q)
    (fun _ _ => laurent_mul hz hv) ⟨1, 0, isMonomial_one, by rw [zpow_zero, mul_one]⟩ hx

variable {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {N₀ : ℕ} {a : Fin N₀ → HahnSeries ℝ κ}

/-- **(ii-c₀)** Let `C` be a regular local chart with monomial denominators over `A`, every element of `A` of the form `c(u)` with `c` over `M`, and `u_{i₀} ≠ 0`. Let `C₁` be a chart with `R ⊆ R₁`, whose model is `A_C[E]` for a set `E ⊆ R₁` of elements `m u_{i₀}^q` with `m` a monomial of `C`, and whose monomial coordinates have the same form. Assume (BL) relative to `H(C₁, a)`. Then every torus twist `g` of `u_{i₀}` as in `isStableAt_of_torus` is stable at `C₁`. -/
theorem isStableAt_of_torus_of_laurent [DecidableEq ι] (hC : IsRegularLocalChart L C)
    (hden : HasMonomialDenominators C (A : Set (HahnSeries ℝ κ)))
    (hrep : ∀ x ∈ A, ∃ c : MvPolynomial ι (HahnSeries ℝ κ), (∀ n, c.coeff n ∈ M) ∧
      MvPolynomial.eval u c = x)
    {i₀ : ι} (hu0 : u i₀ ≠ 0) {C₁ : Chart k κ} (hR : C.ring ≤ C₁.ring) {E : Set (HahnSeries ℝ κ)}
    (hmodel : C₁.model = Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ E))
    (hE : ∀ e ∈ E, e ∈ C₁.ring ∧
      ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ e = m * u i₀ ^ q)
    (hz : ∀ j, ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ C₁.z j = m * u i₀ ^ q)
    (hBL : HasTwistBL C A M u (chartHenselSubring C₁ a))
    (hg : IsIsometric g) (ha : ∀ i, g (a i) = a i) (hM : ∀ x ∈ M, g x = x) {l : Fin N₀}
    (hu : g (u i₀) = u i₀ * (1 + a l)) (hfix : ∀ i, i ≠ i₀ → g (u i) = u i)
    (ha1 : absVal (1 + a l) = 1) : IsStableAt C₁ a g := by
  have hT : ∀ x ∈ C₁.ring, x ∈ chartHenselSubring C₁ a := fun x hx =>
    le_hensClosure _ (Subring.subset_closure (Or.inl hx))
  have hlog : ∀ x, (∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ x = m * u i₀ ^ q) →
      IsTwistLogAdapted k M (chartHenselSubring C₁ a) u x := by
    rintro x ⟨m, q, hm, rfl⟩
    exact (isTwistLogAdapted_of_isMonomial hC hden hrep hBL hm).mul
      ((isTwistLogAdapted_X hu0).zpow q)
  refine isStableAt_of_torus hg ha hM hu hfix ha1 hmodel ?_ fun j => hlog _ (hz j)
  rintro s (hs | hs)
  · exact isTwistAdapted_of_mem_ring hC hden hrep hBL (fun x hx => hT x (hR hx))
      (mem_localRing_of_mem hs)
  · exact (hlog _ (hE s hs).2).isTwistAdapted (hT _ (hE s hs).1)

/-- **(ii-c′)** Under the hypotheses of `isStableAt_of_torus_of_laurent` on `C`, let `ζ_j = z^{p_j} u_{i₀}^{q_j}` (the field `ζ_eq` of `IsExchangeData`), and assume (BL) relative to `H(C♭, a)` for the exchanged chart `C♭` of Lemma V with `u = u_{i₀}`. Then every torus twist `g` of `u_{i₀}` is stable at `C♭`. -/
theorem isStableAt_exchangeChart_of_torus [DecidableEq ι] (hC : IsRegularLocalChart L C)
    (hden : HasMonomialDenominators C (A : Set (HahnSeries ℝ κ)))
    (hrep : ∀ x ∈ A, ∃ c : MvPolynomial ι (HahnSeries ℝ κ), (∀ n, c.coeff n ∈ M) ∧
      MvPolynomial.eval u c = x)
    {i₀ : ι} (hu0 : u i₀ ≠ 0) {N : ℕ} {ν : Fin C.r → ℤ} {h : Polynomial (HahnSeries ℝ κ)}
    {ζ : Fin C.r → HahnSeries ℝ κ} {w' : Fin C.s → HahnSeries ℝ κ}
    (hζ : ∀ j, ∃ (p : Fin C.r → ℤ) (q : ℤ), ζ j = zMonomial C p * u i₀ ^ q)
    (hBL : HasTwistBL C A M u (chartHenselSubring (exchangeChart C (u i₀) N ν h ζ w') a))
    (hg : IsIsometric g) (ha : ∀ i, g (a i) = a i) (hM : ∀ x ∈ M, g x = x) {l : Fin N₀}
    (hu : g (u i₀) = u i₀ * (1 + a l)) (hfix : ∀ i, i ≠ i₀ → g (u i) = u i)
    (ha1 : absVal (1 + a l) = 1) : IsStableAt (exchangeChart C (u i₀) N ν h ζ w') a g := by
  have hζL : ∀ j, ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ ζ j = m * u i₀ ^ q :=
    fun j => by
      obtain ⟨p, q, hpq⟩ := hζ j
      exact ⟨_, q, isMonomial_zMonomial p, hpq⟩
  refine isStableAt_of_torus_of_laurent (C₁ := exchangeChart C (u i₀) N ν h ζ w') hC hden hrep
    hu0 ring_le_exchangeChart (E := Set.range ζ ∪ {exchangeUnit C (u i₀) N ν}) ?_ ?_
    (fun j => hζL j) hBL hg ha hM hu hfix ha1
  · show Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range ζ ∪
      {exchangeUnit C (u i₀) N ν}) = _
    rw [Set.union_assoc]
  · rintro e (⟨j, rfl⟩ | rfl)
    · exact ⟨ζ_mem_exchangeChart_ring j, hζL j⟩
    · refine ⟨mem_localRing_of_mem exchangeUnit_mem_exchangeChart_model,
        (zMonomial C ν)⁻¹, N, isMonomial_inv (isMonomial_zMonomial ν), ?_⟩
      rw [exchangeUnit, zpow_natCast, div_eq_inv_mul]

/-- **(ii-d′)** Under the hypotheses of `isStableAt_exchangeChart_of_torus`, let `C₁` be a toric refinement of the exchanged chart `C♭`, and assume (BL) relative to `H(C₁, a)`. Then every torus twist `g` of `u_{i₀}` is stable at `C₁`. -/
theorem isStableAt_toricChart_exchangeChart_of_torus [DecidableEq ι]
    (hC : IsRegularLocalChart L C) (hden : HasMonomialDenominators C (A : Set (HahnSeries ℝ κ)))
    (hrep : ∀ x ∈ A, ∃ c : MvPolynomial ι (HahnSeries ℝ κ), (∀ n, c.coeff n ∈ M) ∧
      MvPolynomial.eval u c = x)
    {i₀ : ι} (hu0 : u i₀ ≠ 0) {N : ℕ} {ν : Fin C.r → ℤ} {h : Polynomial (HahnSeries ℝ κ)}
    {ζ : Fin C.r → HahnSeries ℝ κ} {w' : Fin C.s → HahnSeries ℝ κ}
    (hζ : ∀ j, ∃ (p : Fin C.r → ℤ) (q : ℤ), ζ j = zMonomial C p * u i₀ ^ q)
    (b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ))
    (hBL : HasTwistBL C A M u
      (chartHenselSubring (toricChart (exchangeChart C (u i₀) N ν h ζ w') b) a))
    (hg : IsIsometric g) (ha : ∀ i, g (a i) = a i) (hM : ∀ x ∈ M, g x = x) {l : Fin N₀}
    (hu : g (u i₀) = u i₀ * (1 + a l)) (hfix : ∀ i, i ≠ i₀ → g (u i) = u i)
    (ha1 : absVal (1 + a l) = 1) :
    IsStableAt (toricChart (exchangeChart C (u i₀) N ν h ζ w') b) a g := by
  have hzC := hC.z_ne_zero
  have hζL : ∀ j, ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧ ζ j = m * u i₀ ^ q :=
    fun j => by
      obtain ⟨p, q, hpq⟩ := hζ j
      exact ⟨_, q, isMonomial_zMonomial p, hpq⟩
  have hϖ : ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧
      exchangeUnit C (u i₀) N ν = m * u i₀ ^ q := by
    refine ⟨(zMonomial C ν)⁻¹, N, isMonomial_inv (isMonomial_zMonomial ν), ?_⟩
    rw [exchangeUnit, zpow_natCast, div_eq_inv_mul]
  have hz'' : ∀ j, ∃ (m : HahnSeries ℝ κ) (q : ℤ), IsMonomial C m ∧
      zMonomial (exchangeChart C (u i₀) N ν h ζ w') (b j) = m * u i₀ ^ q := fun j =>
    laurent_prod hzC hu0 Finset.univ fun i _ => laurent_zpow hzC (hζL i) (b j i)
  have hmod₁ : (exchangeChart C (u i₀) N ν h ζ w').model ≤
      (toricChart (exchangeChart C (u i₀) N ν h ζ w') b).model := fun _ hx =>
    Algebra.subset_adjoin (Or.inl hx)
  have hR₁ : (exchangeChart C (u i₀) N ν h ζ w').ring ≤
      (toricChart (exchangeChart C (u i₀) N ν h ζ w') b).ring :=
    localRing_mono hmod₁
  refine isStableAt_of_torus_of_laurent
    (C₁ := toricChart (exchangeChart C (u i₀) N ν h ζ w') b) hC hden hrep hu0
    (ring_le_exchangeChart.trans hR₁)
    (E := Set.range ζ ∪ {exchangeUnit C (u i₀) N ν} ∪
      Set.range fun j => zMonomial (exchangeChart C (u i₀) N ν h ζ w') (b j))
    (le_antisymm ?_ ?_) ?_ (fun j => hz'' j) hBL hg ha hM hu hfix ha1
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨j, rfl⟩)
    · refine (Algebra.adjoin_le ?_ : (exchangeChart C (u i₀) N ν h ζ w').model ≤ _) hx
      rintro y ((hy | ⟨j, rfl⟩) | rfl)
      · exact Algebra.subset_adjoin (Or.inl hy)
      · exact Algebra.subset_adjoin (Or.inr (Or.inl (Or.inl ⟨j, rfl⟩)))
      · exact Algebra.subset_adjoin (Or.inr (Or.inl (Or.inr rfl)))
    · exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨j, rfl⟩))
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ((⟨j, rfl⟩ | rfl) | ⟨j, rfl⟩))
    · exact hmod₁ (Algebra.subset_adjoin (Or.inl (Or.inl hx)))
    · exact hmod₁ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))
    · exact hmod₁ exchangeUnit_mem_exchangeChart_model
    · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  · rintro e ((⟨j, rfl⟩ | rfl) | ⟨j, rfl⟩)
    · exact ⟨hR₁ (ζ_mem_exchangeChart_ring j), hζL j⟩
    · exact ⟨hR₁ (mem_localRing_of_mem exchangeUnit_mem_exchangeChart_model), hϖ⟩
    · exact ⟨mem_localRing_of_mem (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)), hz'' j⟩

end Twist

namespace Datum

variable {D : Datum k κ} {ι : Type*}

/-- The finite set of the nonzero ratios `D_n(c) / c(u)` for `c` in a finite family. -/
private noncomputable def expandRatios (u : ι → HahnSeries ℝ κ)
    (Gen : Finset (MvPolynomial ι (HahnSeries ℝ κ))) : Finset (HahnSeries ℝ κ) :=
  Gen.biUnion fun c =>
    (expandAt u c).support.image fun n => (expandAt u c).coeff n / MvPolynomial.eval u c

private theorem mem_ring_of_expandRatios {C' : Chart k κ} (u : ι → HahnSeries ℝ κ)
    (Gen : Finset (MvPolynomial ι (HahnSeries ℝ κ)))
    (hGen : ∀ c ∈ Gen, ∀ n ∈ (expandAt u c).support,
      absVal ((expandAt u c).coeff n / MvPolynomial.eval u c) ≤ 1)
    (had : ∀ φ ∈ expandRatios u Gen, IsAdapted C' φ) :
    ∀ c ∈ Gen, ∀ n, (expandAt u c).coeff n / MvPolynomial.eval u c ∈ C'.ring := by
  intro c hc n
  by_cases hn : n ∈ (expandAt u c).support
  · exact (had _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image.2 ⟨n, hn, rfl⟩⟩)).2.1
      (hGen c hc n hn)
  · rw [MvPolynomial.notMem_support_iff.1 hn, zero_div]
    exact zero_mem _

private theorem isMonomial_of_expandRatios {C' : Chart k κ} (u : ι → HahnSeries ℝ κ)
    (Gen : Finset (MvPolynomial ι (HahnSeries ℝ κ)))
    (hGen : ∀ c ∈ Gen, ∀ n ∈ (expandAt u c).support,
      IsMonomial C' ((expandAt u c).coeff n / MvPolynomial.eval u c))
    (Φ : Finset (HahnSeries ℝ κ)) (hΦ : ∀ φ ∈ Φ, IsMonomial C' φ) :
    ∀ φ ∈ Φ ∪ expandRatios u Gen, IsMonomial C' φ := by
  intro φ hφ
  rcases Finset.mem_union.1 hφ with hφ | hφ
  · exact hΦ φ hφ
  · obtain ⟨c, hc, hφ⟩ := Finset.mem_biUnion.1 hφ
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hφ
    exact hGen c hc n hn

/-- **(i) The generator step**, for Statement `C♭`. Let `S` be a solution of `C♭` and `Φ` a finite set of monomials of its chart `C`. Let `Gen` be a finite family of polynomials `c` such that every nonzero `D_n(c) / c(u)` (the coefficient of `Y^n` in `c(u (1 + Y))`, divided by `c(u)`) is a monomial of `C` of absolute value at most `1`. Then the toric refinement of Lemma M can be chosen so that, besides its conclusions, every `D_n(c) / c(u)` lies in the ring of the refined chart. -/
theorem Solution.IsFlatSolution.exists_toricRefine_expandAt
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} (hGiso : ∀ g, G g → IsIsometric g)
    (hα0 : ∀ l (f : D.field), PowerSeries.constantCoeff (D.α l f) = f)
    {S : D.Solution} (hS : S.IsFlatSolution G)
    (Φ : Finset (HahnSeries ℝ κ)) (hΦ : ∀ φ ∈ Φ, IsMonomial S.C φ)
    (u : ι → HahnSeries ℝ κ) (Gen : Finset (MvPolynomial ι (HahnSeries ℝ κ)))
    (hGen : ∀ c ∈ Gen, ∀ n ∈ (expandAt u c).support,
      IsMonomial S.C ((expandAt u c).coeff n / MvPolynomial.eval u c) ∧
        absVal ((expandAt u c).coeff n / MvPolynomial.eval u c) ≤ 1) :
    ∃ b : Module.Basis (Fin S.C.r) ℤ (Fin S.C.r → ℤ),
      ({ S with C := toricChart S.C b } : D.Solution).IsFlatSolution G ∧
      S.C.ring ≤ (toricChart S.C b).ring ∧
      (∀ i, S.C.z i = ∏ j, zMonomial S.C (b j) ^ b.repr (Pi.single i 1) j) ∧
      (∀ i j, 1 ≤ b.repr (Pi.single i 1) j) ∧
      (∀ φ ∈ Φ, IsAdapted (toricChart S.C b) φ) ∧
      ∀ c ∈ Gen, ∀ n,
        (expandAt u c).coeff n / MvPolynomial.eval u c ∈ (toricChart S.C b).ring := by
  obtain ⟨b, h₁, h₂, h₃, h₄, h₅⟩ := hS.exists_toricRefine hGiso hα0 _
    (isMonomial_of_expandRatios u Gen (fun c hc n hn => (hGen c hc n hn).1) Φ hΦ)
  exact ⟨b, h₁, h₂, h₃, h₄, fun φ hφ => h₅ φ (Finset.mem_union_left _ hφ),
    mem_ring_of_expandRatios u Gen (fun c hc n hn => (hGen c hc n hn).2)
      fun φ hφ => h₅ φ (Finset.mem_union_right _ hφ)⟩

/-- **(i) The generator step**, for Statement C: the same as `Solution.IsFlatSolution.exists_toricRefine_expandAt` for a solution of Statement C. -/
theorem Solution.IsSolution.exists_toricRefine_expandAt
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} (hGiso : ∀ g, G g → IsIsometric g)
    (hα0 : ∀ l (f : D.field), PowerSeries.constantCoeff (D.α l f) = f)
    {S : D.Solution} (hS : S.IsSolution G)
    (Φ : Finset (HahnSeries ℝ κ)) (hΦ : ∀ φ ∈ Φ, IsMonomial S.C φ)
    (u : ι → HahnSeries ℝ κ) (Gen : Finset (MvPolynomial ι (HahnSeries ℝ κ)))
    (hGen : ∀ c ∈ Gen, ∀ n ∈ (expandAt u c).support,
      IsMonomial S.C ((expandAt u c).coeff n / MvPolynomial.eval u c) ∧
        absVal ((expandAt u c).coeff n / MvPolynomial.eval u c) ≤ 1) :
    ∃ b : Module.Basis (Fin S.C.r) ℤ (Fin S.C.r → ℤ),
      ({ S with C := toricChart S.C b } : D.Solution).IsSolution G ∧
      S.C.ring ≤ (toricChart S.C b).ring ∧
      (∀ i, S.C.z i = ∏ j, zMonomial S.C (b j) ^ b.repr (Pi.single i 1) j) ∧
      (∀ i j, 1 ≤ b.repr (Pi.single i 1) j) ∧
      (∀ φ ∈ Φ, IsAdapted (toricChart S.C b) φ) ∧
      ∀ c ∈ Gen, ∀ n,
        (expandAt u c).coeff n / MvPolynomial.eval u c ∈ (toricChart S.C b).ring := by
  obtain ⟨b, h₁, h₂, h₃, h₄, h₅⟩ := hS.exists_toricRefine hGiso hα0 _
    (isMonomial_of_expandRatios u Gen (fun c hc n hn => (hGen c hc n hn).1) Φ hΦ)
  exact ⟨b, h₁, h₂, h₃, h₄, fun φ hφ => h₅ φ (Finset.mem_union_left _ hφ),
    mem_ring_of_expandRatios u Gen (fun c hc n hn => (hGen c hc n hn).2)
      fun φ hφ => h₅ φ (Finset.mem_union_right _ hφ)⟩

end Datum

end Singularity.Charts
