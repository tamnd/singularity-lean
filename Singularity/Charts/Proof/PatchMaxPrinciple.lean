/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DeltaHensel

/-!
# The maximum principle on a patch ring

This file proves the maximum principle for the patch rings of route Θ for Statement C♭ (item Θ3 of Statement C, part II of the patch base). Let `τ` be a Gauss tuple of radii `r ≤ 1` over a subfield `F ⊇ S`, and let `|δ(τ)| = 1`. A local contraction `σ` of the patch ring `R = patchRing S τ δ` that keeps absolute values on `S` and sends `τ_i` into the disc of radius `r_i` does not increase absolute values on `R`. The outward form is the one the chart tower needs: for `y ∈ R` with `|y| < c` there is `ρ > 1` such that `|σ y| < c` for every such `σ` with `|σ τ_i| ≤ ρ r_i`.

## Main results

* `Charts.PatchMax.absVal_map_evalR_le`: the Gauss estimate `|σ p(τ)| ≤ ρ^N |p(τ)|` for a polynomial `p` over `S` of total degree `N`.
* `Charts.PatchMax.approxRing`: the elements of `R` that are uniformly approximated by the fractions `p(τ)/δ(τ)^n`, a subring of `R`.
* `Charts.PatchMax.exists_forall_absVal_map_le`: the uniform bound. For `y` in `approxRing` with `|y| < c` there are `c' < c` and `ρ > 1` with `|σ y| ≤ c'` for every admissible `σ` of radius `ρ`.

## The proofs

A fraction `q = p(τ)/δ(τ)^n` satisfies `|σ q| ≤ ρ^N |q|` for every admissible `σ` of radius `ρ ≥ 1`: expand `σ p(τ)` in monomials, bound each term by `ρ^N |p_d| r^d`, and read `|p(τ)| = max_d |p_d| r^d` off the Gauss tuple. The denominator has `|σ δ(τ)| = 1` since `δ(τ)⁻¹` lies in `R`. An element `y` is uniformly approximated when for each `ε > 0` there are a fraction `q` and `ρ > 1` with `|σ y - σ q| ≤ ε` for all admissible `σ` of radius `ρ`. The inclusion of `R` is admissible, so this also gives `|y - q| ≤ ε`. The uniform bound follows: take `|y| < ε < c`, so `|q| ≤ ε`, and then `ρ` with `ρ^N ε < c`.

## The choices

* The admissible maps `IsAdm r ρ σ` ask `|σ x| ≤ |x|` on `S`, not equality, so the inclusion of `R` and the specializations of the chart tower are both admissible.
* `approxRing` is a subring of `R`, not of `Ω`, so that the maps `σ` apply to its elements without membership proofs.
-/

open NNReal Polynomial Filter Topology

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace PatchMax

variable {S : Subring (HahnSeries ℝ κ)} {e : ℕ} {τ : Fin e → HahnSeries ℝ κ}
  {δ : MvPolynomial (Fin e) S} {r : Fin e → ℝ≥0}

/-! ### Evaluation at `τ` in the patch ring -/

/-- The value `p(τ)` of a polynomial over `S`, as an element of the patch ring. -/
noncomputable def evalR (τ : Fin e → HahnSeries ℝ κ) (δ : MvPolynomial (Fin e) S) :
    MvPolynomial (Fin e) S →+* patchRing S τ δ :=
  MvPolynomial.eval₂Hom (Subring.inclusion patchRing.left_le) fun i => ⟨τ i, patchRing.τ_mem i⟩

/-- A ring hom out of the patch ring evaluates `p(τ)` termwise. -/
theorem map_evalR (ψ : patchRing S τ δ →+* HahnSeries ℝ κ) (p : MvPolynomial (Fin e) S) :
    ψ (evalR τ δ p) = MvPolynomial.eval₂ (ψ.comp (Subring.inclusion patchRing.left_le))
      (fun i => ψ ⟨τ i, patchRing.τ_mem i⟩) p :=
  by rw [evalR, MvPolynomial.coe_eval₂Hom]; exact MvPolynomial.eval₂_comp_left ψ _ _ p

/-- In `Ω`, `evalR τ δ p` is `p(τ)`. -/
theorem coe_evalR (p : MvPolynomial (Fin e) S) :
    (evalR τ δ p : Ω) = MvPolynomial.eval₂ S.subtype τ p := by
  have h : (patchRing S τ δ).subtype.comp (Subring.inclusion patchRing.left_le) = S.subtype :=
    RingHom.ext fun _ => rfl
  rw [show (evalR τ δ p : Ω) = (patchRing S τ δ).subtype (evalR τ δ p) from rfl, map_evalR, h]
  rfl

/-- The inverse of `δ(τ)` in the patch ring. -/
noncomputable def deltaInv (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) : patchRing S τ δ :=
  ⟨(MvPolynomial.eval₂ S.subtype τ δ)⁻¹, inv_delta_mem_deltaHens (eval₂_mem_adjoinRing τ δ) hδ⟩

theorem evalR_mul_deltaInv (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) :
    evalR τ δ δ * deltaInv hδ = 1 := by
  refine Subtype.ext ?_
  change (evalR τ δ δ : Ω) * (MvPolynomial.eval₂ S.subtype τ δ)⁻¹ = 1
  rw [coe_evalR]
  exact mul_inv_cancel₀ fun h => by simp [h] at hδ

theorem absVal_deltaInv (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) :
    absVal (deltaInv hδ : Ω) = 1 := by
  change absVal (MvPolynomial.eval₂ S.subtype τ δ)⁻¹ = 1
  rw [map_inv₀, hδ, inv_one]

/-- A local contraction of the patch ring keeps `|δ(τ)| = 1`. -/
theorem absVal_map_evalR_delta (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1)
    {ψ : patchRing S τ δ →+* HahnSeries ℝ κ} (hψ : IsLocalContraction ψ) :
    absVal (ψ (evalR τ δ δ)) = 1 :=
  hψ.absVal_map_eq_one (evalR_mul_deltaInv hδ)

/-! ### Admissible maps and the Gauss estimate -/

variable {F : IntermediateField k (HahnSeries ℝ κ)}

/-- `|τ_i| = r_i` for a Gauss tuple. -/
theorem absVal_tau (hτ : IsGaussTuple F τ r) (i : Fin e) : absVal (τ i) = r i := by
  simpa [MvPolynomial.support_X, Finsupp.prod_single_index, Finsupp.single_apply, pow_ite,
    Finset.prod_ite_eq, Finset.prod_ite_eq'] using hτ (MvPolynomial.X i)

/-- The patch ring lies in `𝒪` when `S` does and `r ≤ 1`. -/
theorem patchRing_le_integer (hS : S ≤ (absVal (κ := κ)).integer) (hτ : IsGaussTuple F τ r)
    (hr : ∀ i, r i ≤ 1) : patchRing S τ δ ≤ (absVal (κ := κ)).integer :=
  deltaHens_le_integer (Subring.closure_le.2 (Set.union_subset (fun _ hx => hS hx)
    (Set.range_subset_iff.2 fun i =>
      (Valuation.mem_integer_iff _ _).2 ((absVal_tau hτ i).trans_le (hr i)))))

/-- `σ` is **admissible of radius `ρ`**: a local contraction of the patch ring with `|σ x| ≤ |x|` on `S` and `|σ τ_i| ≤ ρ r_i`. -/
def IsAdm (r : Fin e → ℝ≥0) (ρ : ℝ≥0) (σ : patchRing S τ δ →+* HahnSeries ℝ κ) : Prop :=
  IsLocalContraction σ ∧ (∀ x : S, absVal (σ ⟨x, patchRing.left_le x.2⟩) ≤ absVal (x : Ω)) ∧
    ∀ i, absVal (σ ⟨τ i, patchRing.τ_mem i⟩) ≤ ρ * r i

theorem IsAdm.mono {ρ ρ' : ℝ≥0} (hρ : ρ ≤ ρ') {σ : patchRing S τ δ →+* HahnSeries ℝ κ}
    (h : IsAdm r ρ σ) : IsAdm r ρ' σ :=
  ⟨h.1, h.2.1, fun i => (h.2.2 i).trans (mul_le_mul' hρ le_rfl)⟩

/-- The inclusion of the patch ring is admissible of every radius `ρ ≥ 1`. -/
theorem isAdm_subtype (hS : S ≤ (absVal (κ := κ)).integer) (hτ : IsGaussTuple F τ r)
    (hr : ∀ i, r i ≤ 1) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) : IsAdm r ρ (patchRing S τ δ).subtype :=
  ⟨IsLocalContraction.of_isometric (patchRing_le_integer hS hτ hr) fun _ => rfl, fun _ => le_rfl,
    fun i => (absVal_tau hτ i).le.trans (le_mul_of_one_le_left zero_le hρ)⟩

/-- `S ⊆ F` as a ring hom. -/
def toField (hSF : (S : Set (HahnSeries ℝ κ)) ⊆ F) : S →+* F where
  toFun x := ⟨x, hSF x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The **Gauss estimate**: an admissible map of radius `ρ ≥ 1` multiplies `|p(τ)|` by at most `ρ^N`, `N` the total degree of `p`. -/
theorem absVal_map_evalR_le (hSF : (S : Set (HahnSeries ℝ κ)) ⊆ F) (hτ : IsGaussTuple F τ r)
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) {ψ : patchRing S τ δ →+* HahnSeries ℝ κ} (hψ : IsAdm r ρ ψ)
    (p : MvPolynomial (Fin e) S) :
    absVal (ψ (evalR τ δ p)) ≤ ρ ^ p.totalDegree * absVal (evalR τ δ p : Ω) := by
  have hinj : Function.Injective (toField hSF) := fun x y h =>
    Subtype.ext (congrArg (fun z : F => (z : Ω)) h)
  have hG := hτ (p.map (toField hSF))
  have hcomp : (algebraMap F Ω).comp (toField hSF) = S.subtype := RingHom.ext fun _ => rfl
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp, ← coe_evalR (δ := δ),
    MvPolynomial.support_map_of_injective _ hinj] at hG
  rw [map_evalR, MvPolynomial.eval₂_eq']
  refine Valuation.map_sum_le _ fun d hd => ?_
  have hdeg : ∑ i, d i ≤ p.totalDegree := by
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  have hterm : absVal (p.coeff d : Ω) * ∏ i, r i ^ d i ≤ absVal (evalR τ δ p : Ω) := by
    rw [hG]
    refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun d =>
      absVal (((p.map (toField hSF)).coeff d : F) : Ω) * d.prod fun i e => r i ^ e) hd)
    rw [MvPolynomial.coeff_map, Finsupp.prod_pow]
    rfl
  rw [map_mul, map_prod]
  calc absVal ((ψ.comp (Subring.inclusion patchRing.left_le)) (p.coeff d)) *
        ∏ i, absVal (ψ ⟨τ i, patchRing.τ_mem i⟩ ^ d i)
      ≤ absVal (p.coeff d : Ω) * ∏ i, (ρ * r i) ^ d i := by
        refine mul_le_mul' (hψ.2.1 (p.coeff d)) (Finset.prod_le_prod fun i _ => ?_)
        rw [map_pow]
        exact pow_le_pow_left' (hψ.2.2 i) _
    _ = ρ ^ (∑ i, d i) * (absVal (p.coeff d : Ω) * ∏ i, r i ^ d i) := by
        rw [Finset.prod_congr rfl fun i _ => mul_pow ρ (r i) (d i), Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum]
        ring
    _ ≤ ρ ^ p.totalDegree * absVal (evalR τ δ p : Ω) :=
        mul_le_mul' (pow_le_pow_right₀ hρ hdeg) hterm

/-! ### Fractions -/

/-- The **fractions** `p(τ)/δ(τ)^n` with `p` a polynomial over `S`, a subring of the patch ring. -/
noncomputable def fracRing (τ : Fin e → HahnSeries ℝ κ) (δ : MvPolynomial (Fin e) S) :
    Subring (patchRing S τ δ) where
  carrier := {q | ∃ (p : MvPolynomial (Fin e) S) (n : ℕ), q * evalR τ δ δ ^ n = evalR τ δ p}
  mul_mem' := by
    rintro a b ⟨p, m, hp⟩ ⟨p', n, hp'⟩
    exact ⟨p * p', m + n, by rw [map_mul, ← hp, ← hp', pow_add]; ring⟩
  one_mem' := ⟨1, 0, by rw [pow_zero, mul_one, map_one]⟩
  add_mem' := by
    rintro a b ⟨p, m, hp⟩ ⟨p', n, hp'⟩
    refine ⟨p * δ ^ n + p' * δ ^ m, m + n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hp', pow_add]
    ring
  zero_mem' := ⟨0, 0, by rw [zero_mul, map_zero]⟩
  neg_mem' := by
    rintro a ⟨p, m, hp⟩
    exact ⟨-p, m, by rw [map_neg, ← hp, neg_mul]⟩

theorem evalR_mem_fracRing (p : MvPolynomial (Fin e) S) : evalR τ δ p ∈ fracRing τ δ :=
  ⟨p, 0, by rw [pow_zero, mul_one]⟩

theorem deltaInv_mem_fracRing (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) :
    deltaInv hδ ∈ fracRing τ δ :=
  ⟨1, 1, by rw [pow_one, map_one, mul_comm, evalR_mul_deltaInv]⟩

/-- The Gauss estimate for a fraction: `|σ q| ≤ ρ^N |q|` for every admissible `σ` of radius `ρ ≥ 1`. -/
theorem exists_absVal_map_le_of_mem_fracRing (hSF : (S : Set (HahnSeries ℝ κ)) ⊆ F)
    (hτ : IsGaussTuple F τ r) (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1)
    {q : patchRing S τ δ} (hq : q ∈ fracRing τ δ) :
    ∃ N : ℕ, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ ψ : patchRing S τ δ →+* HahnSeries ℝ κ, IsAdm r ρ ψ →
      absVal (ψ q) ≤ ρ ^ N * absVal (q : Ω) := by
  obtain ⟨p, n, hp⟩ := hq
  refine ⟨p.totalDegree, fun ρ hρ ψ hψ => ?_⟩
  have h := absVal_map_evalR_le hSF hτ hρ hψ p
  have h1 : absVal (evalR τ δ δ : Ω) = 1 := by rw [coe_evalR]; exact hδ
  rwa [← hp, map_mul, map_mul, map_pow, map_pow, absVal_map_evalR_delta hδ hψ.1, one_pow, mul_one,
    Subring.coe_mul, Subring.coe_pow, map_mul, map_pow, h1, one_pow, mul_one] at h

/-! ### Uniform approximation -/

/-- `y` is **uniformly approximated** by fractions: for each `ε > 0` there are a fraction `q` and `ρ > 1` with `|σ y - σ q| ≤ ε` for every admissible `σ` of radius `ρ`. -/
def IsUnifApprox (r : Fin e → ℝ≥0) (y : patchRing S τ δ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ q ∈ fracRing τ δ, ∃ ρ : ℝ≥0, 1 < ρ ∧
    ∀ ψ : patchRing S τ δ →+* HahnSeries ℝ κ, IsAdm r ρ ψ → absVal (ψ y - ψ q) ≤ ε

theorem isUnifApprox_of_mem_fracRing {q : patchRing S τ δ} (hq : q ∈ fracRing τ δ) :
    IsUnifApprox r q := fun _ _ =>
  ⟨q, hq, 2, one_lt_two, fun ψ _ => by rw [sub_self, map_zero]; exact zero_le⟩

/-- A limit of uniformly approximated elements, uniformly in the admissible maps, is uniformly approximated. -/
theorem IsUnifApprox.of_approx {y : patchRing S τ δ}
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ z, IsUnifApprox r z ∧ ∃ ρ : ℝ≥0, 1 < ρ ∧
      ∀ ψ : patchRing S τ δ →+* HahnSeries ℝ κ, IsAdm r ρ ψ → absVal (ψ y - ψ z) ≤ ε) :
    IsUnifApprox r y := by
  intro ε hε
  obtain ⟨z, hz, ρ, hρ, hyz⟩ := h ε hε
  obtain ⟨q, hq, ρ', hρ', hzq⟩ := hz ε hε
  refine ⟨q, hq, min ρ ρ', lt_min hρ hρ', fun ψ hψ => ?_⟩
  rw [← sub_add_sub_cancel (ψ y) (ψ z) (ψ q)]
  exact (Valuation.map_add _ _ _).trans (max_le (hyz ψ (hψ.mono (min_le_left _ _)))
    (hzq ψ (hψ.mono (min_le_right _ _))))

/-- The elements of the patch ring that are uniformly approximated by fractions. -/
noncomputable def approxRing (r : Fin e → ℝ≥0) : Subring (patchRing S τ δ) where
  carrier := {y | IsUnifApprox r y}
  mul_mem' := by
    intro a b ha hb ε hε
    obtain ⟨q, hq, ρ, hρ, ha⟩ := ha ε hε
    obtain ⟨q', hq', ρ', hρ', hb⟩ := hb ε hε
    refine ⟨q * q', mul_mem hq hq', min ρ ρ', lt_min hρ hρ', fun ψ hψ => ?_⟩
    rw [map_mul, map_mul,
      show ψ a * ψ b - ψ q * ψ q' = ψ a * (ψ b - ψ q') + ψ q' * (ψ a - ψ q) by ring]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_of_le_one_left zero_le (hψ.1.1 a)).trans (hb ψ (hψ.mono (min_le_right _ _)))
    · exact (mul_le_of_le_one_left zero_le (hψ.1.1 q')).trans (ha ψ (hψ.mono (min_le_left _ _)))
  one_mem' := isUnifApprox_of_mem_fracRing (one_mem _)
  add_mem' := by
    intro a b ha hb ε hε
    obtain ⟨q, hq, ρ, hρ, ha⟩ := ha ε hε
    obtain ⟨q', hq', ρ', hρ', hb⟩ := hb ε hε
    refine ⟨q + q', add_mem hq hq', min ρ ρ', lt_min hρ hρ', fun ψ hψ => ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact (Valuation.map_add _ _ _).trans (max_le (ha ψ (hψ.mono (min_le_left _ _)))
      (hb ψ (hψ.mono (min_le_right _ _))))
  zero_mem' := isUnifApprox_of_mem_fracRing (zero_mem _)
  neg_mem' := by
    intro a ha ε hε
    obtain ⟨q, hq, ρ, hρ, ha⟩ := ha ε hε
    refine ⟨-q, neg_mem hq, ρ, hρ, fun ψ hψ => ?_⟩
    rw [map_neg, map_neg, neg_sub_neg, Valuation.map_sub_swap]
    exact ha ψ hψ

theorem mem_approxRing_iff {y : patchRing S τ δ} : y ∈ approxRing r ↔ IsUnifApprox r y :=
  Iff.rfl

theorem fracRing_le_approxRing : fracRing τ δ ≤ approxRing (S := S) r :=
  fun _ hq => isUnifApprox_of_mem_fracRing hq

/-- For each `a < b` and `N` there is `ρ > 1` with `ρ^N a < b`. -/
theorem exists_one_lt_pow_mul_lt {a b : ℝ≥0} (hab : a < b) (N : ℕ) :
    ∃ ρ : ℝ≥0, 1 < ρ ∧ ρ ^ N * a < b := by
  have hc : Continuous fun ρ : ℝ≥0 => ρ ^ N * a := (continuous_pow N).mul continuous_const
  have h1 : ∀ᶠ ρ in 𝓝 (1 : ℝ≥0), ρ ^ N * a < b :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hab)
  obtain ⟨ρ, hρ, h1ρ⟩ :=
    ((h1.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ≥0)))).and
      (self_mem_nhdsWithin : Set.Ioi (1 : ℝ≥0) ∈ 𝓝[Set.Ioi 1] 1)).exists
  exact ⟨ρ, h1ρ, hρ⟩

/-- The **uniform bound**: if `y` is uniformly approximated and `|y| < c`, then there are `c' < c` and `ρ > 1` with `|σ y| ≤ c'` for every admissible `σ` of radius `ρ`. -/
theorem exists_forall_absVal_map_le (hS : S ≤ (absVal (κ := κ)).integer)
    (hSF : (S : Set (HahnSeries ℝ κ)) ⊆ F) (hτ : IsGaussTuple F τ r) (hr : ∀ i, r i ≤ 1)
    (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) {y : patchRing S τ δ}
    (hy : y ∈ approxRing r) {c : ℝ≥0} (hyc : absVal (y : Ω) < c) :
    ∃ c' < c, ∃ ρ : ℝ≥0, 1 < ρ ∧
      ∀ ψ : patchRing S τ δ →+* HahnSeries ℝ κ, IsAdm r ρ ψ → absVal (ψ y) ≤ c' := by
  obtain ⟨ε, hyε, hεc⟩ := exists_between hyc
  obtain ⟨q, hq, ρ₁, hρ₁, hyq⟩ := hy ε (zero_le.trans_lt hyε)
  obtain ⟨N, hN⟩ := exists_absVal_map_le_of_mem_fracRing hSF hτ hδ hq
  have hqε : absVal (q : Ω) ≤ ε := by
    have h : absVal ((y : Ω) - (q : Ω)) ≤ ε := hyq _ (isAdm_subtype hS hτ hr hρ₁.le)
    calc absVal (q : Ω) = absVal ((y : Ω) - ((y : Ω) - (q : Ω))) := by rw [sub_sub_cancel]
      _ ≤ max (absVal (y : Ω)) (absVal ((y : Ω) - (q : Ω))) := Valuation.map_sub _ _ _
      _ ≤ ε := max_le hyε.le h
  obtain ⟨ρ₂, hρ₂, hρ₂c⟩ := exists_one_lt_pow_mul_lt hεc N
  refine ⟨ρ₂ ^ N * ε, hρ₂c, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ψ hψ => ?_⟩
  have hρ : 1 ≤ min ρ₁ ρ₂ := (lt_min hρ₁ hρ₂).le
  rw [← sub_add_cancel (ψ y) (ψ q)]
  refine (Valuation.map_add _ _ _).trans (max_le ((hyq ψ (hψ.mono (min_le_left _ _))).trans
    (le_mul_of_one_le_left zero_le (one_le_pow₀ hρ₂.le))) ?_)
  calc absVal (ψ q) ≤ min ρ₁ ρ₂ ^ N * absVal (q : Ω) := hN _ hρ ψ hψ
    _ ≤ ρ₂ ^ N * ε := mul_le_mul' (pow_le_pow_left' (min_le_right _ _) _) hqε

end PatchMax

end Singularity.Charts
