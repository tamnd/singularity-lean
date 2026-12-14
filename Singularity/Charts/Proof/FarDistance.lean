/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.RationalGauss

/-!
# The distance to algebraic elements after a Gauss extension

The Gauss step and Lemma O of the proof of Statement C (Volume 10, Section 21.3, issue #1435).
Let `F ⊆ M` be subfields of `Ω`, `ω ∈ M` and `Y` a Gauss tuple of radii `c` over `M`. Every `φ`
algebraic over `F(Y)` is at least as far from `ω` as some `ψ` algebraic over `F`. So adjoining a
Gauss tuple over a field containing `ω` neither brings the algebraic elements closer to `ω` nor
creates a closest one. Lemma O applies this to `ω = x_0` and `Y = (x_{≥1} - a) + P`, for a centre
`a` algebraic over `F` with `|x_i - a_i| ≤ c_i` and a Gauss tuple `P` of radii `c` over `M`.

## Main results

* `Charts.absVal_aeval_sub_lt_of_far`: if every element algebraic over `F` is farther from `ω`
  than `φ`, then `|μ(φ) - μ(ω)| < |μ(ω)|` for every non-zero polynomial `μ` over `F`.
* `Charts.exists_isAlgebraic_absVal_sub_le_of_isGaussTuple`: the Gauss step.
* `Charts.exists_isAlgebraic_absVal_sub_le_of_far`: Lemma O.

## The proof

Suppose that `|ω - ψ| > |ω - φ|` for every `ψ` algebraic over `F`, and clear denominators in an
equation of `φ` over `F(Y)`: `q(T) = ∑_d Y^d μ_d(T)` with `μ_d ∈ F[T]` and `q(φ) = 0`. Each root
`r` of `μ_d` over `Ω` is algebraic over `F`, so `|φ - r| = |ω - r|` and
`|μ_d(φ) - μ_d(ω)| < |μ_d(ω)|` by induction on the roots. The coefficients `μ_d(ω)` lie in `M`,
so `|q(ω)| = max_d |μ_d(ω)| c^d` since `Y` is Gauss over `M`, while
`|q(φ) - q(ω)| ≤ max_d |μ_d(φ) - μ_d(ω)| c^d` by the ultrametric inequality. The first maximum is
positive, as `q ≠ 0`, so `|q(ω)| > |q(φ) - q(ω)| = |q(ω)|`, a contradiction.

An earlier form of these statements assumed `M` relatively algebraically closed in `Ω`. The proof
above does not use it, so the Gauss step does not assume it, and Lemma O assumes only that the
centre `a` lies in `M`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {ι : Type*}

section Far

/-- A ring map between rings over `Ω` that commutes with the maps to `Ω` and is injective carries
algebraic elements to algebraic elements. -/
theorem isAlgebraic_of_ringHom {A B : Type*} [CommRing A] [CommRing B] [Algebra A (HahnSeries ℝ κ)]
    [Algebra B (HahnSeries ℝ κ)] (f : A →+* B) (hf : Function.Injective f)
    (hfc : ∀ a, algebraMap B (HahnSeries ℝ κ) (f a) = algebraMap A (HahnSeries ℝ κ) a)
    {z : HahnSeries ℝ κ} (hz : IsAlgebraic A z) : IsAlgebraic B z := by
  obtain ⟨p, hp, hpz⟩ := hz
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  have hc : (algebraMap B (HahnSeries ℝ κ)).comp f = algebraMap A (HahnSeries ℝ κ) :=
    RingHom.ext hfc
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.aeval_def, hpz]

/-- The ultrametric bound for a polynomial over `Ω`: if `|b_i| ≤ c_i`, then `|P(b)| ≤ ‖P‖_c`. -/
theorem absVal_eval_le_ambientGaussNorm {b : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0}
    (hb : ∀ i, absVal (b i) ≤ c i) (P : MvPolynomial ι (HahnSeries ℝ κ)) :
    absVal (eval b P) ≤ ambientGaussNorm P c := by
  classical
  rw [eval_eq]
  refine Valuation.map_sum_le _ fun d _ => ?_
  refine le_trans ?_ (le_ambientGaussNorm P d)
  rw [map_mul, map_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ => ?_) zero_le
  rw [map_pow]
  exact pow_le_pow_left₀ zero_le (hb i) _

/-- A Gauss tuple over `M` evaluates a polynomial over `Ω` with coefficients in `M` to its Gauss
norm. -/
theorem IsGaussTuple.absVal_eval_eq {M : IntermediateField k (HahnSeries ℝ κ)}
    {Y : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hY : IsGaussTuple M Y c)
    (P : MvPolynomial ι (HahnSeries ℝ κ)) (hP : ∀ d, P.coeff d ∈ M) :
    absVal (eval Y P) = ambientGaussNorm P c := by
  obtain ⟨P', rfl⟩ := exists_map_eq_of_coeff_mem M P hP
  rw [eval_map, ← aeval_def, hY P', ambientGaussNorm_map]
  rfl

/-- Moving `ω` to `φ` changes a product of factors `ω - r` by less than its size, when `φ` is
closer to `ω` than every `r`. -/
theorem absVal_prod_sub_lt {ω φ : HahnSeries ℝ κ} (s : Multiset (HahnSeries ℝ κ))
    (hs : ∀ r ∈ s, absVal (ω - φ) < absVal (ω - r)) :
    absVal ((s.map fun r => φ - r).prod - (s.map fun r => ω - r).prod) <
      absVal (s.map fun r => ω - r).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have ih := ih fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr')
    have hr := hs r (Multiset.mem_cons_self r s)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    set A := (s.map fun r => φ - r).prod
    set B := (s.map fun r => ω - r).prod
    have e : (φ - r) * A - (ω - r) * B = (φ - r) * (A - B) + (φ - ω) * B := by ring
    have hr0 : 0 < absVal (ω - r) := lt_of_le_of_lt zero_le hr
    have hB0 : 0 < absVal B := lt_of_le_of_lt zero_le ih
    have hφr : absVal (φ - r) = absVal (ω - r) := by
      have e' : φ - r = (ω - r) + (φ - ω) := by ring
      rw [e', Valuation.map_add_eq_of_lt_left]
      rwa [Valuation.map_sub_swap]
    rw [e, map_mul]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul, hφr]
      exact mul_lt_mul_of_pos_left ih hr0
    · rw [map_mul, Valuation.map_sub_swap]
      exact mul_lt_mul_of_pos_right hr hB0

/-- If every element algebraic over `F` is farther from `ω` than `φ`, then moving `ω` to `φ`
changes the value of a non-zero polynomial `μ` over `F` by less than `|μ(ω)|`. -/
theorem absVal_aeval_sub_lt_of_far [IsAlgClosed κ] {F : IntermediateField k (HahnSeries ℝ κ)}
    {ω φ : HahnSeries ℝ κ} (hfar : ∀ ψ, IsAlgebraic F ψ → absVal (ω - φ) < absVal (ω - ψ))
    {μ : Polynomial F} (hμ : μ ≠ 0) :
    absVal (Polynomial.aeval φ μ - Polynomial.aeval ω μ) < absVal (Polynomial.aeval ω μ) := by
  set μΩ := μ.map (algebraMap F (HahnSeries ℝ κ)) with hμΩdef
  have hμΩ : μΩ ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F _).injective).2 hμ
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := μΩ))
  have hev : ∀ z, Polynomial.aeval z μ =
      μΩ.leadingCoeff * (μΩ.roots.map fun r => z - r).prod := by
    intro z
    have h := congrArg (Polynomial.eval z) hsplit
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map] at h
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← hμΩdef, ← h]
    simp
  have hroots : ∀ r ∈ μΩ.roots, absVal (ω - φ) < absVal (ω - r) := by
    intro r hr
    refine hfar r ⟨μ, hμ, ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (Polynomial.mem_roots hμΩ).1 hr
  have hlc : 0 < absVal μΩ.leadingCoeff :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 (Polynomial.leadingCoeff_ne_zero.2 hμΩ))
  rw [hev, hev, ← mul_sub, map_mul, map_mul]
  exact mul_lt_mul_of_pos_left (absVal_prod_sub_lt _ hroots) hlc

/-- The value at `z` of a polynomial over `F` lies in every subfield `M ⊇ F` that contains `z`. -/
theorem polynomial_aeval_mem_of_le {F M : IntermediateField k (HahnSeries ℝ κ)} (hFM : F ≤ M)
    {z : HahnSeries ℝ κ} (hz : z ∈ M) (μ : Polynomial F) : Polynomial.aeval z μ ∈ M := by
  rw [Polynomial.aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hFM (μ.coeff i).2) (pow_mem hz _)

/-- The core of the Gauss step: a non-zero polynomial `q` over `Ω` whose coefficients are values
at `Y` of polynomials over `F` does not vanish at `φ` when every element algebraic over `F` is
farther from `ω` than `φ`. -/
theorem eval_ne_zero_of_far [IsAlgClosed κ] {F M : IntermediateField k (HahnSeries ℝ κ)}
    (hFM : F ≤ M) {ω φ : HahnSeries ℝ κ} (hω : ω ∈ M) {Y : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0}
    (hY : IsGaussTuple M Y c) (hfar : ∀ ψ, IsAlgebraic F ψ → absVal (ω - φ) < absVal (ω - ψ))
    {q : Polynomial (HahnSeries ℝ κ)} (hq : q ≠ 0) (Q : ℕ → MvPolynomial ι F)
    (hQ : ∀ j, aeval Y (Q j) = q.coeff j) : q.eval φ ≠ 0 := by
  classical
  intro hqφ
  set N := q.natDegree + 1
  -- `μ_d = ∑_j (Q_j)_d T^j` and `A_z = ∑_j z^j Q_j`, so that `A_z(Y) = q(z)` and `(A_z)_d = μ_d(z)`.
  set μ : (ι →₀ ℕ) → Polynomial F :=
    fun d => ∑ j ∈ Finset.range N, Polynomial.monomial j ((Q j).coeff d) with hμdef
  set A : HahnSeries ℝ κ → MvPolynomial ι (HahnSeries ℝ κ) :=
    fun z => ∑ j ∈ Finset.range N, C (z ^ j) * (Q j).map (algebraMap F (HahnSeries ℝ κ)) with hAdef
  have hAeval : ∀ z, eval Y (A z) = q.eval z := by
    intro z
    rw [Polynomial.eval_eq_sum_range, hAdef, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, eval_C, eval_map, ← aeval_def, hQ, mul_comm]
  have hAcoeff : ∀ z d, (A z).coeff d = Polynomial.aeval z (μ d) := by
    intro z d
    simp only [hAdef, hμdef, coeff_sum, coeff_C_mul, coeff_map, map_sum,
      Polynomial.aeval_monomial]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hY1 : ∀ i, absVal (Y i) ≤ c i := fun i => (hY.absVal_eq i).le
  have hAωM : ∀ d, (A ω).coeff d ∈ M := fun d => by
    rw [hAcoeff]
    exact polynomial_aeval_mem_of_le hFM hω _
  set Nω := ambientGaussNorm (A ω) c with hNω
  have hgauss : absVal (q.eval ω) = Nω := by
    rw [← hAeval]
    exact hY.absVal_eval_eq _ hAωM
  -- `‖A_ω‖_c > 0`: the leading coefficient of `q` gives a term `(Q_j)_d ≠ 0` with `c^d > 0`.
  have hpos : 0 < Nω := by
    set j := q.natDegree
    have hj : aeval Y (Q j) ≠ 0 := by
      rw [hQ]
      exact Polynomial.leadingCoeff_ne_zero.2 hq
    have hj0 : 0 < gaussNorm (Q j) c :=
      lt_of_lt_of_le (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 hj))
        (absVal_aeval_le_gaussNorm hY1 _)
    obtain ⟨d, -, hd⟩ := (Finset.lt_sup_iff (f := fun d => absVal ((Q j).coeff d :
      HahnSeries ℝ κ) * d.prod fun i e => c i ^ e)).1 hj0
    have hQd : (Q j).coeff d ≠ 0 := fun h => by simp [h] at hd
    have hw : 0 < d.prod fun i e => c i ^ e := pos_of_mul_pos_right hd zero_le
    have hμd : μ d ≠ 0 := by
      intro h
      have h' := congrArg (fun p => Polynomial.coeff p j) h
      simp only [hμdef, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Finset.sum_ite_eq', Finset.mem_range, Polynomial.coeff_zero] at h'
      have h'' : j ≤ q.natDegree → (Q j).coeff d = 0 := by simpa [N] using h'
      exact hQd (h'' le_rfl)
    have hμω : 0 < absVal (Polynomial.aeval ω (μ d)) :=
      lt_of_le_of_lt zero_le (absVal_aeval_sub_lt_of_far hfar hμd)
    refine lt_of_lt_of_le (mul_pos hμω hw) ?_
    rw [← hAcoeff]
    exact le_ambientGaussNorm _ d
  -- `‖A_ω - A_φ‖_c < ‖A_ω‖_c`, term by term.
  have hlt : ambientGaussNorm (A ω - A φ) c < Nω := by
    refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 hpos.ne')).2 fun d _ => ?_
    rw [coeff_sub, hAcoeff, hAcoeff, Valuation.map_sub_swap]
    by_cases hμd : μ d = 0
    · simpa [hμd] using hpos
    by_cases hw : (d.prod fun i e => c i ^ e) = 0
    · simpa [hw] using hpos
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (absVal_aeval_sub_lt_of_far hfar hμd)
      (pos_iff_ne_zero.2 hw)) ?_
    rw [← hAcoeff]
    exact le_ambientGaussNorm _ d
  have hdiff : eval Y (A ω - A φ) = q.eval ω := by
    rw [map_sub, hAeval, hAeval, hqφ, sub_zero]
  have h := absVal_eval_le_ambientGaussNorm hY1 (A ω - A φ)
  rw [hdiff, hgauss] at h
  exact (lt_irrefl _ (lt_of_le_of_lt h hlt))

/-- Clearing denominators over `F(Y)`: every element of `F(Y)` times some non-zero value at `Y` of
a polynomial over `F` is again such a value. -/
theorem exists_mul_mem_range_aeval {F : IntermediateField k (HahnSeries ℝ κ)}
    (Y : ι → HahnSeries ℝ κ) {z : HahnSeries ℝ κ} (hz : z ∈ adjoinTuple F Y) :
    ∃ t ∈ (aeval Y : MvPolynomial ι F →ₐ[F] HahnSeries ℝ κ).range, t ≠ 0 ∧
      t * z ∈ (aeval Y : MvPolynomial ι F →ₐ[F] HahnSeries ℝ κ).range := by
  set R := (aeval Y : MvPolynomial ι F →ₐ[F] HahnSeries ℝ κ).range
  have hR : Algebra.adjoin k ((F : Set (HahnSeries ℝ κ)) ∪ Set.range Y) ≤ R.restrictScalars k := by
    refine Algebra.adjoin_le (Set.union_subset (fun f hf => ⟨C ⟨f, hf⟩, by simp⟩) ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, aeval_X _ _⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  by_cases hb0 : b = 0
  · refine ⟨1, R.one_mem, one_ne_zero, ?_⟩
    rw [hb0, div_zero, mul_zero]
    exact R.zero_mem
  · refine ⟨b, hR hb, hb0, ?_⟩
    rw [mul_div_cancel₀ _ hb0]
    exact hR ha

/-- An element algebraic over `F(Y)` is a root of a non-zero polynomial over `Ω` whose
coefficients are values at `Y` of polynomials over `F`. -/
theorem exists_polynomial_of_isAlgebraic_adjoinTuple {F : IntermediateField k (HahnSeries ℝ κ)}
    {Y : ι → HahnSeries ℝ κ} {φ : HahnSeries ℝ κ} (hφ : IsAlgebraic (adjoinTuple F Y) φ) :
    ∃ q : Polynomial (HahnSeries ℝ κ), q ≠ 0 ∧ q.eval φ = 0 ∧
      ∀ j, q.coeff j ∈ (aeval Y : MvPolynomial ι F →ₐ[F] HahnSeries ℝ κ).range := by
  classical
  set R := (aeval Y : MvPolynomial ι F →ₐ[F] HahnSeries ℝ κ).range
  obtain ⟨p, hp, hpφ⟩ := hφ
  set q₀ := p.map (algebraMap (adjoinTuple F Y) (HahnSeries ℝ κ))
  have hq₀ : q₀ ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap (adjoinTuple F Y) (HahnSeries ℝ κ)).injective).2 hp
  have hclear : ∀ s : Finset ℕ, ∃ t ∈ R, t ≠ 0 ∧ ∀ j ∈ s, t * q₀.coeff j ∈ R := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, R.one_mem, one_ne_zero, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert j s _ ih =>
      obtain ⟨t, ht, ht0, hts⟩ := ih
      obtain ⟨u, hu, hu0, huj⟩ := exists_mul_mem_range_aeval Y (F := F)
        (z := q₀.coeff j) (by rw [Polynomial.coeff_map]; exact (p.coeff j).2)
      refine ⟨t * u, R.mul_mem ht hu, mul_ne_zero ht0 hu0, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [mul_assoc]
        exact R.mul_mem ht huj
      · rw [mul_comm t u, mul_assoc]
        exact R.mul_mem hu (hts i hi)
  obtain ⟨t, -, ht0, ht⟩ := hclear q₀.support
  refine ⟨Polynomial.C t * q₀, mul_ne_zero (Polynomial.C_ne_zero.2 ht0) hq₀, ?_, fun j => ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, hpφ, mul_zero]
  · rw [Polynomial.coeff_C_mul]
    by_cases hj : j ∈ q₀.support
    · exact ht j hj
    · rw [Polynomial.notMem_support_iff.1 hj, mul_zero]
      exact R.zero_mem

/-- **The Gauss step.** Let `F ⊆ M` be subfields of `Ω`, `ω ∈ M` and `Y` a Gauss tuple of radii
`c` over `M`. For every `φ` algebraic over `F(Y)` there is `ψ` algebraic over `F` with
`|ω - ψ| ≤ |ω - φ|`: adjoining a Gauss tuple over a field containing `ω` does not bring algebraic
approximants of `ω` closer. -/
theorem exists_isAlgebraic_absVal_sub_le_of_isGaussTuple [IsAlgClosed κ]
    {F M : IntermediateField k (HahnSeries ℝ κ)} (hFM : F ≤ M) {ω : HahnSeries ℝ κ} (hω : ω ∈ M)
    {Y : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hY : IsGaussTuple M Y c)
    (φ : HahnSeries ℝ κ) (hφ : IsAlgebraic (adjoinTuple F Y) φ) :
    ∃ ψ : HahnSeries ℝ κ, IsAlgebraic F ψ ∧ absVal (ω - ψ) ≤ absVal (ω - φ) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q, hq, hqφ, hcoef⟩ := exists_polynomial_of_isAlgebraic_adjoinTuple hφ
  choose Q hQ using hcoef
  exact eval_ne_zero_of_far hFM hω hY hcon hq Q hQ hqφ

/-- **Lemma O.** Let `F ⊆ M` be subfields of `Ω` and `x = (x_0, x_1, …, x_e)` a tuple in `M`. Let
`a` be a tuple in `M` algebraic over `F` with `|x_{i+1} - a_i| ≤ c_i`, and `P` a Gauss tuple of
radii `c` over `M`. For every `φ` algebraic over `F(x_{≥1} + P)` there is `ψ` algebraic over `F`
with `|x_0 - ψ| ≤ |x_0 - φ|`. So the distance of `x_0` to the elements algebraic over
`F(x_{≥1} + P)` is its distance to `F^alg`, and it is attained if and only if it is attained over
`F`. -/
theorem exists_isAlgebraic_absVal_sub_le_of_far [IsAlgClosed κ]
    {F M : IntermediateField k (HahnSeries ℝ κ)} (hFM : F ≤ M) {e : ℕ}
    {x : Fin (e + 1) → HahnSeries ℝ κ} {a P : Fin e → HahnSeries ℝ κ} {c : Fin e → ℝ≥0}
    (hxM : ∀ i, x i ∈ M) (haM : ∀ i, a i ∈ M) (ha : ∀ i, IsAlgebraic F (a i))
    (hxa : ∀ i, absVal (x i.succ - a i) ≤ c i) (hP : IsGaussTuple M P c)
    (φ : HahnSeries ℝ κ) (hφ : IsAlgebraic (adjoinTuple F fun i => x i.succ + P i) φ) :
    ∃ ψ : HahnSeries ℝ κ, IsAlgebraic F ψ ∧ absVal (x 0 - ψ) ≤ absVal (x 0 - φ) := by
  set F' := adjoinTuple F a
  have hF'M : F' ≤ M := IntermediateField.adjoin_le_iff.2
    (Set.union_subset hFM (Set.range_subset_iff.2 haM))
  set Y : Fin e → HahnSeries ℝ κ := (fun i => x i.succ - a i) + P with hYdef
  have hY : IsGaussTuple M Y c := hP.add (fun i => sub_mem (hxM _) (haM i)) hxa
  have hle : adjoinTuple F (fun i => x i.succ + P i) ≤ adjoinTuple F' Y := by
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset
      ((le_adjoinTuple F a).trans (le_adjoinTuple F' Y)) ?_)
    rintro _ ⟨i, rfl⟩
    show x i.succ + P i ∈ (adjoinTuple F' Y : Set (HahnSeries ℝ κ))
    have e' : x i.succ + P i = Y i + a i := by
      simp only [hYdef, Pi.add_apply]
      ring
    rw [e']
    exact add_mem (mem_adjoinTuple F' Y i) (le_adjoinTuple F' Y (mem_adjoinTuple F a i))
  have hφ' : IsAlgebraic (adjoinTuple F' Y) φ :=
    isAlgebraic_of_ringHom (IntermediateField.inclusion hle).toRingHom
      (IntermediateField.inclusion hle).injective (fun _ => rfl) hφ
  obtain ⟨ψ, hψ, hψle⟩ :=
    exists_isAlgebraic_absVal_sub_le_of_isGaussTuple hF'M (hxM 0) hY φ hφ'
  -- `F' = F(a)` lies in the algebraic closure `K` of `F` in `Ω`, so `ψ` is algebraic over `F`.
  set K := algebraicClosure F (HahnSeries ℝ κ)
  have hF'K : ∀ z ∈ F', z ∈ K := by
    intro z hz
    refine (IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_) :
      F' ≤ K.restrictScalars k) hz
    · intro f hf
      exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨f, hf⟩ : F))
    · rintro _ ⟨i, rfl⟩
      exact mem_algebraicClosure_iff.2 (ha i)
  let f : F' →+* K :=
    { toFun := fun z => ⟨z, hF'K z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hψK : IsAlgebraic K ψ :=
    isAlgebraic_of_ringHom f (fun z w h => Subtype.ext
      (show ((f z : K) : HahnSeries ℝ κ) = f w from congrArg Subtype.val h)) (fun _ => rfl) hψ
  exact ⟨ψ, hψK.restrictScalars F, hψle⟩

end Far

end Singularity.Charts
