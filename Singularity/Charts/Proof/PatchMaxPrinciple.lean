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
* `Charts.PatchMax.mem_approxRing`: every element of `R` lies in `approxRing`.
* `Charts.PatchMax.mem_approxRingOf`: the same for any admissible family `A ρ` of local contractions with the uniform bound, in place of the admissible maps of radius `ρ`.
* `Charts.exists_absVal_specialize_lt`: the outward form of the maximum principle.
* `Charts.absVal_specialize_le`: the maximum principle.

## The proofs

A fraction `q = p(τ)/δ(τ)^n` satisfies `|σ q| ≤ ρ^N |q|` for every admissible `σ` of radius `ρ ≥ 1`: expand `σ p(τ)` in monomials, bound each term by `ρ^N |p_d| r^d`, and read `|p(τ)| = max_d |p_d| r^d` off the Gauss tuple. The denominator has `|σ δ(τ)| = 1` since `δ(τ)⁻¹` lies in `R`. An element `y` is uniformly approximated when for each `ε > 0` there are a fraction `q` and `ρ > 1` with `|σ y - σ q| ≤ ε` for all admissible `σ` of radius `ρ`. The inclusion of `R` is admissible, so this also gives `|y - q| ≤ ε`. The uniform bound follows: take `|y| < ε < c`, so `|q| ≤ ε`, and then `ρ` with `ρ^N ε < c`.

It remains to show that `approxRing` is all of `R`. It contains `S` and `τ`, so it is enough that its image in `Ω` is `δ(τ)`-Hensel closed. For a `δ(τ)`-unit `u` with `|u w - δ(τ)^n| < 1`, put `x = (u w - δ(τ)^n) δ(τ)^{-n}`, so that `u w δ(τ)^{-n} = 1 + x` and `u⁻¹ = w δ(τ)^{-n} ∑_j (-x)^j`. The uniform bound gives `c < 1` and `ρ > 1` with `|σ x| ≤ c` for all admissible `σ` of radius `ρ`, so the partial sums approximate `u⁻¹` within `c^J`, uniformly. For a root `ϑ` of `P` near `ϑ₀` with `P'(ϑ₀)` a `δ(τ)`-unit, the Newton iterates `ϑ_{J+1} = ϑ_J - v P(ϑ_J)` with the fixed slope `v = P'(ϑ₀)⁻¹` satisfy `|σ(ϑ_J - ϑ)| ≤ |σ(ϑ₀ - ϑ)|^{J+1}`, and `|σ(ϑ₀ - ϑ)| = |σ P(ϑ₀)|`, which the uniform bound makes at most some `c < 1`. The maximum principle follows from the outward form for every `c > |y|`.

## The choices

* The admissible maps `IsAdm r ρ σ` ask `|σ x| ≤ |x|` on `S`, not equality, so the inclusion of `R` and the specializations of the chart tower are both admissible.
* `approxRing` is a subring of `R`, not of `Ω`, so that the maps `σ` apply to its elements without membership proofs.
* The approximation argument runs over an abstract family `A ρ` (`IsAdmFamily`), growing in `ρ`, with the uniform bound for `|y| < 1` as a hypothesis (`HasUnifBound`). The admissible maps `IsAdm r ρ` are one instance. A fixed class of local contractions, constant in `ρ`, is another; the two-edge bound on the outer patch uses it.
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

/-- A family `A ρ` of ring homs out of the patch ring, indexed by a radius `ρ`, is **admissible** when it grows with `ρ` and consists of local contractions. The maps `IsAdm r ρ` form such a family, and so does any fixed class of local contractions. -/
structure IsAdmFamily (A : ℝ≥0 → (patchRing S τ δ →+* HahnSeries ℝ κ) → Prop) : Prop where
  mono {ρ ρ' : ℝ≥0} {ψ : patchRing S τ δ →+* HahnSeries ℝ κ} : ρ ≤ ρ' → A ρ ψ → A ρ' ψ
  isLocalContraction {ρ : ℝ≥0} {ψ : patchRing S τ δ →+* HahnSeries ℝ κ} :
    A ρ ψ → IsLocalContraction ψ

/-- The admissible maps of each radius form an admissible family. -/
theorem isAdmFamily_isAdm (r : Fin e → ℝ≥0) :
    IsAdmFamily fun ρ (ψ : patchRing S τ δ →+* HahnSeries ℝ κ) => IsAdm r ρ ψ :=
  ⟨fun hρ h => h.mono hρ, fun h => h.1⟩

variable {A : ℝ≥0 → (patchRing S τ δ →+* HahnSeries ℝ κ) → Prop}

/-- `y` is **uniformly approximated** by fractions on the family `A`: for each `ε > 0` there are a fraction `q` and `ρ > 1` with `|σ y - σ q| ≤ ε` for every `σ` in `A ρ`. -/
def IsUnifApproxOf (A : ℝ≥0 → (patchRing S τ δ →+* HahnSeries ℝ κ) → Prop)
    (y : patchRing S τ δ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ q ∈ fracRing τ δ, ∃ ρ : ℝ≥0, 1 < ρ ∧
    ∀ ψ : patchRing S τ δ →+* HahnSeries ℝ κ, A ρ ψ → absVal (ψ y - ψ q) ≤ ε

theorem isUnifApproxOf_of_mem_fracRing {q : patchRing S τ δ} (hq : q ∈ fracRing τ δ) :
    IsUnifApproxOf A q := fun _ _ =>
  ⟨q, hq, 2, one_lt_two, fun ψ _ => by rw [sub_self, map_zero]; exact zero_le⟩

/-- A limit of uniformly approximated elements, uniformly on the family, is uniformly approximated. -/
theorem IsUnifApproxOf.of_approx (hA : IsAdmFamily A) {y : patchRing S τ δ}
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ z, IsUnifApproxOf A z ∧ ∃ ρ : ℝ≥0, 1 < ρ ∧
      ∀ ψ : patchRing S τ δ →+* HahnSeries ℝ κ, A ρ ψ → absVal (ψ y - ψ z) ≤ ε) :
    IsUnifApproxOf A y := by
  intro ε hε
  obtain ⟨z, hz, ρ, hρ, hyz⟩ := h ε hε
  obtain ⟨q, hq, ρ', hρ', hzq⟩ := hz ε hε
  refine ⟨q, hq, min ρ ρ', lt_min hρ hρ', fun ψ hψ => ?_⟩
  rw [← sub_add_sub_cancel (ψ y) (ψ z) (ψ q)]
  exact (Valuation.map_add _ _ _).trans (max_le (hyz ψ (hA.mono (min_le_left _ _) hψ))
    (hzq ψ (hA.mono (min_le_right _ _) hψ)))

/-- The elements of the patch ring that are uniformly approximated by fractions on the family `A`. -/
noncomputable def approxRingOf (hA : IsAdmFamily A) : Subring (patchRing S τ δ) where
  carrier := {y | IsUnifApproxOf A y}
  mul_mem' := by
    intro a b ha hb ε hε
    obtain ⟨q, hq, ρ, hρ, ha⟩ := ha ε hε
    obtain ⟨q', hq', ρ', hρ', hb⟩ := hb ε hε
    refine ⟨q * q', mul_mem hq hq', min ρ ρ', lt_min hρ hρ', fun ψ hψ => ?_⟩
    have hψ1 := (hA.isLocalContraction hψ).1
    rw [map_mul, map_mul,
      show ψ a * ψ b - ψ q * ψ q' = ψ a * (ψ b - ψ q') + ψ q' * (ψ a - ψ q) by ring]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_of_le_one_left zero_le (hψ1 a)).trans (hb ψ (hA.mono (min_le_right _ _) hψ))
    · exact (mul_le_of_le_one_left zero_le (hψ1 q')).trans (ha ψ (hA.mono (min_le_left _ _) hψ))
  one_mem' := isUnifApproxOf_of_mem_fracRing (one_mem _)
  add_mem' := by
    intro a b ha hb ε hε
    obtain ⟨q, hq, ρ, hρ, ha⟩ := ha ε hε
    obtain ⟨q', hq', ρ', hρ', hb⟩ := hb ε hε
    refine ⟨q + q', add_mem hq hq', min ρ ρ', lt_min hρ hρ', fun ψ hψ => ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact (Valuation.map_add _ _ _).trans (max_le (ha ψ (hA.mono (min_le_left _ _) hψ))
      (hb ψ (hA.mono (min_le_right _ _) hψ)))
  zero_mem' := isUnifApproxOf_of_mem_fracRing (zero_mem _)
  neg_mem' := by
    intro a ha ε hε
    obtain ⟨q, hq, ρ, hρ, ha⟩ := ha ε hε
    refine ⟨-q, neg_mem hq, ρ, hρ, fun ψ hψ => ?_⟩
    rw [map_neg, map_neg, neg_sub_neg, Valuation.map_sub_swap]
    exact ha ψ hψ

theorem mem_approxRingOf_iff (hA : IsAdmFamily A) {y : patchRing S τ δ} :
    y ∈ approxRingOf hA ↔ IsUnifApproxOf A y :=
  Iff.rfl

theorem fracRing_le_approxRingOf (hA : IsAdmFamily A) : fracRing τ δ ≤ approxRingOf hA :=
  fun _ hq => isUnifApproxOf_of_mem_fracRing hq

/-- The family `A` has the **uniform bound** when every `y` in `approxRingOf` with `|y| < 1` has `|σ y| ≤ c` for some `c < 1`, uniformly for `σ` in `A ρ` for some `ρ > 1`. -/
def HasUnifBound (hA : IsAdmFamily A) : Prop :=
  ∀ y ∈ approxRingOf hA, absVal (y : Ω) < 1 → ∃ c < 1, ∃ ρ : ℝ≥0, 1 < ρ ∧
    ∀ ψ : patchRing S τ δ →+* HahnSeries ℝ κ, A ρ ψ → absVal (ψ y) ≤ c

/-- `y` is **uniformly approximated** by fractions: for each `ε > 0` there are a fraction `q` and `ρ > 1` with `|σ y - σ q| ≤ ε` for every admissible `σ` of radius `ρ`. -/
def IsUnifApprox (r : Fin e → ℝ≥0) (y : patchRing S τ δ) : Prop :=
  IsUnifApproxOf (fun ρ ψ => IsAdm r ρ ψ) y

theorem isUnifApprox_of_mem_fracRing {q : patchRing S τ δ} (hq : q ∈ fracRing τ δ) :
    IsUnifApprox r q :=
  isUnifApproxOf_of_mem_fracRing hq

/-- A limit of uniformly approximated elements, uniformly in the admissible maps, is uniformly approximated. -/
theorem IsUnifApprox.of_approx {y : patchRing S τ δ}
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ z, IsUnifApprox r z ∧ ∃ ρ : ℝ≥0, 1 < ρ ∧
      ∀ ψ : patchRing S τ δ →+* HahnSeries ℝ κ, IsAdm r ρ ψ → absVal (ψ y - ψ z) ≤ ε) :
    IsUnifApprox r y :=
  IsUnifApproxOf.of_approx (isAdmFamily_isAdm r) h

/-- The elements of the patch ring that are uniformly approximated by fractions. -/
noncomputable def approxRing (r : Fin e → ℝ≥0) : Subring (patchRing S τ δ) :=
  approxRingOf (isAdmFamily_isAdm r)

theorem mem_approxRing_iff {y : patchRing S τ δ} : y ∈ approxRing r ↔ IsUnifApprox r y :=
  Iff.rfl

theorem fracRing_le_approxRing : fracRing τ δ ≤ approxRing (S := S) r :=
  fracRing_le_approxRingOf (isAdmFamily_isAdm r)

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

/-- The admissible maps of radius `ρ` have the uniform bound. -/
theorem hasUnifBound_isAdm (hS : S ≤ (absVal (κ := κ)).integer)
    (hSF : (S : Set (HahnSeries ℝ κ)) ⊆ F) (hτ : IsGaussTuple F τ r) (hr : ∀ i, r i ≤ 1)
    (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) :
    HasUnifBound (isAdmFamily_isAdm (S := S) (τ := τ) (δ := δ) r) :=
  fun _ hy hy1 => exists_forall_absVal_map_le hS hSF hτ hr hδ hy hy1

/-! ### Inverses and Hensel roots -/

theorem evalR_C (a : S) : evalR τ δ (MvPolynomial.C a) = ⟨a, patchRing.left_le a.2⟩ :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem evalR_X (i : Fin e) : evalR τ δ (MvPolynomial.X i) = ⟨τ i, patchRing.τ_mem i⟩ :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- An element approximated to within `c^J` by elements of `approxRingOf`, for every `J` and uniformly on `A ρ` for a radius `ρ > 1`, lies in `approxRingOf`. -/
theorem mem_approxRingOf_of_pow (hA : IsAdmFamily A) {y : patchRing S τ δ} {c ρ : ℝ≥0}
    (hc : c < 1) (hρ : 1 < ρ)
    (h : ∀ J : ℕ, ∃ z ∈ approxRingOf hA, ∀ ψ : patchRing S τ δ →+* HahnSeries ℝ κ, A ρ ψ →
      absVal (ψ y - ψ z) ≤ c ^ J) : y ∈ approxRingOf hA := by
  refine IsUnifApproxOf.of_approx hA fun ε hε => ?_
  obtain ⟨J, hJ⟩ := _root_.exists_pow_lt_of_lt_one hε hc
  obtain ⟨z, hz, hyz⟩ := h J
  exact ⟨z, hz, ρ, hρ, fun ψ hψ => (hyz ψ hψ).trans hJ.le⟩

/-- An element approximated to within `c^J` by elements of `approxRing`, for every `J` and uniformly in the admissible maps of a radius `ρ > 1`, lies in `approxRing`. -/
theorem mem_approxRing_of_pow {y : patchRing S τ δ} {c ρ : ℝ≥0} (hc : c < 1) (hρ : 1 < ρ)
    (h : ∀ J : ℕ, ∃ z ∈ approxRing r, ∀ ψ : patchRing S τ δ →+* HahnSeries ℝ κ, IsAdm r ρ ψ →
      absVal (ψ y - ψ z) ≤ c ^ J) : y ∈ approxRing r :=
  mem_approxRingOf_of_pow (isAdmFamily_isAdm r) hc hρ h

/-- `approxRingOf` holds the inverse `v` of its elements `u` with `|u w - δ(τ)^n| < 1` for some `w` in `approxRingOf`: `v` is the sum of the series `w δ(τ)^{-n} ∑_j (-x)^j` with `x = (u w - δ(τ)^n) δ(τ)^{-n}`. -/
theorem mem_approxRingOf_of_mul_eq_one (hA : IsAdmFamily A) (hB : HasUnifBound hA)
    (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) {u v w : patchRing S τ δ}
    (hu : u ∈ approxRingOf hA) (huv : u * v = 1) (hw : w ∈ approxRingOf hA) {n : ℕ}
    (hn : absVal ((u : Ω) * (w : Ω) - (evalR τ δ δ : Ω) ^ n) < 1) : v ∈ approxRingOf hA := by
  set D := deltaInv hδ ^ n with hDdef
  set x := (u * w - evalR τ δ δ ^ n) * D with hxdef
  have hD : evalR τ δ δ ^ n * D = 1 := by rw [hDdef, ← mul_pow, evalR_mul_deltaInv, one_pow]
  have hDA : D ∈ approxRingOf hA :=
    pow_mem (fracRing_le_approxRingOf hA (deltaInv_mem_fracRing hδ)) n
  have hxA : x ∈ approxRingOf hA := mul_mem (sub_mem (mul_mem hu hw)
    (pow_mem (fracRing_le_approxRingOf hA (evalR_mem_fracRing δ)) n)) hDA
  have hx1 : absVal (x : Ω) < 1 := by
    rw [hxdef, Subring.coe_mul, AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_pow, map_mul,
      hDdef, Subring.coe_pow, map_pow, absVal_deltaInv, one_pow, mul_one]
    exact hn
  obtain ⟨c, hc, ρ, hρ, hxc⟩ := hB x hxA hx1
  have huw : u * (w * D) = 1 + x := by
    rw [hxdef]
    linear_combination hD
  have hvs : ∀ J, v - w * D * ∑ j ∈ Finset.range J, (-x) ^ j = v * (-x) ^ J := fun J => by
    linear_combination (-v) * mul_neg_geom_sum (-x) J -
      (v * ∑ j ∈ Finset.range J, (-x) ^ j) * huw + (w * D * ∑ j ∈ Finset.range J, (-x) ^ j) * huv
  refine mem_approxRingOf_of_pow hA hc hρ fun J => ⟨w * D * ∑ j ∈ Finset.range J, (-x) ^ j,
    mul_mem (mul_mem hw hDA) (sum_mem fun j _ => pow_mem (neg_mem hxA) j), fun ψ hψ => ?_⟩
  rw [← map_sub, hvs J, map_mul, map_pow, map_neg, map_mul, map_pow, Valuation.map_neg]
  exact (mul_le_of_le_one_left zero_le ((hA.isLocalContraction hψ).1 v)).trans
    (pow_le_pow_left' (hxc ψ hψ) J)

/-- `approxRing` holds the inverse `v` of its elements `u` with `|u w - δ(τ)^n| < 1` for some `w` in `approxRing`: `v` is the sum of the series `w δ(τ)^{-n} ∑_j (-x)^j` with `x = (u w - δ(τ)^n) δ(τ)^{-n}`. -/
theorem mem_approxRing_of_mul_eq_one (hS : S ≤ (absVal (κ := κ)).integer)
    (hSF : (S : Set (HahnSeries ℝ κ)) ⊆ F) (hτ : IsGaussTuple F τ r) (hr : ∀ i, r i ≤ 1)
    (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) {u v w : patchRing S τ δ}
    (hu : u ∈ approxRing r) (huv : u * v = 1) (hw : w ∈ approxRing r) {n : ℕ}
    (hn : absVal ((u : Ω) * (w : Ω) - (evalR τ δ δ : Ω) ^ n) < 1) : v ∈ approxRing r :=
  mem_approxRingOf_of_mul_eq_one (isAdmFamily_isAdm r) (hasUnifBound_isAdm hS hSF hτ hr hδ) hδ hu
    huv hw hn

/-- Newton's iteration with the fixed slope `v = P'(ϑ₀)⁻¹` converges to the root `ϑ` at the rate `|ψ(ϑ₀ - ϑ)|^(n+1)` under every ring hom `ψ` into the closed unit ball. -/
private theorem absVal_newton_le {A : Type*} [CommRing A] (ψ : A →+* HahnSeries ℝ κ)
    (hψ : ∀ x, absVal (ψ x) ≤ 1) (P : A[X]) {ϑ ϑ₀ v : A} (h0 : P.eval ϑ = 0)
    (hv : v * P.derivative.eval ϑ₀ = 1) (n : ℕ) :
    absVal (ψ ((fun s => s - v * P.eval s)^[n] ϑ₀ - ϑ)) ≤ absVal (ψ (ϑ₀ - ϑ)) ^ (n + 1) := by
  obtain ⟨g, hg⟩ := Polynomial.evalSubFactor P.derivative ϑ₀ ϑ
  have hA : absVal (ψ (ϑ₀ - ϑ)) ≤ 1 := hψ _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (fun s => s - v * P.eval s)^[n] ϑ₀ = t at ih ⊢
    show absVal (ψ (t - v * P.eval t - ϑ)) ≤ _
    obtain ⟨h, hh⟩ := Polynomial.binomExpansion P ϑ (t - ϑ)
    rw [show ϑ + (t - ϑ) = t by ring] at hh
    have hstep : t - v * P.eval t - ϑ = (t - ϑ) * v * (g * (ϑ₀ - ϑ) - h * (t - ϑ)) := by
      linear_combination (-v) * hh - v * h0 - (t - ϑ) * hv + (t - ϑ) * v * hg
    have hB : absVal (ψ (t - ϑ)) ≤ absVal (ψ (ϑ₀ - ϑ)) :=
      ih.trans (pow_le_of_le_one zero_le hA n.succ_ne_zero)
    have hC : absVal (ψ (g * (ϑ₀ - ϑ) - h * (t - ϑ))) ≤ absVal (ψ (ϑ₀ - ϑ)) := by
      rw [map_sub]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_mul]
      · exact mul_le_of_le_one_left zero_le (hψ g)
      · exact (mul_le_of_le_one_left zero_le (hψ h)).trans hB
    rw [hstep]
    simp only [map_mul]
    calc absVal (ψ (t - ϑ)) * absVal (ψ v) * absVal (ψ (g * (ϑ₀ - ϑ) - h * (t - ϑ)))
        ≤ absVal (ψ (ϑ₀ - ϑ)) ^ (n + 1) * 1 * absVal (ψ (ϑ₀ - ϑ)) :=
          mul_le_mul' (mul_le_mul' ih (hψ v)) hC
      _ = absVal (ψ (ϑ₀ - ϑ)) ^ (n + 1 + 1) := by ring

/-- Near a root `ϑ` of `P` with `P'(ϑ₀)` invertible, `|ψ(ϑ₀ - ϑ)| = |ψ P(ϑ₀)|` under every ring hom `ψ` into the closed unit ball with `|ψ(ϑ₀ - ϑ)| < 1`. -/
private theorem absVal_map_sub_eq {A : Type*} [CommRing A] (ψ : A →+* HahnSeries ℝ κ)
    (hψ : ∀ x, absVal (ψ x) ≤ 1) (P : A[X]) {ϑ ϑ₀ v : A} (h0 : P.eval ϑ = 0)
    (hv : v * P.derivative.eval ϑ₀ = 1) (hlt : absVal (ψ (ϑ₀ - ϑ)) < 1) :
    absVal (ψ (ϑ₀ - ϑ)) = absVal (ψ (P.eval ϑ₀)) := by
  obtain ⟨g, hg⟩ := Polynomial.evalSubFactor P.derivative ϑ₀ ϑ
  obtain ⟨h, hh⟩ := Polynomial.binomExpansion P ϑ (ϑ₀ - ϑ)
  rw [show ϑ + (ϑ₀ - ϑ) = ϑ₀ by ring] at hh
  have hP : P.eval ϑ₀ = (ϑ₀ - ϑ) * (P.derivative.eval ϑ₀ + (h - g) * (ϑ₀ - ϑ)) := by
    linear_combination hh + h0 - (ϑ₀ - ϑ) * hg
  have hu : absVal (ψ (P.derivative.eval ϑ₀)) = 1 := by
    refine le_antisymm (hψ _) ?_
    calc (1 : ℝ≥0) = absVal (ψ v) * absVal (ψ (P.derivative.eval ϑ₀)) := by
          rw [← map_mul absVal, ← map_mul ψ, hv, map_one, map_one]
      _ ≤ absVal (ψ (P.derivative.eval ϑ₀)) := mul_le_of_le_one_left zero_le (hψ v)
  have hsmall : absVal (ψ ((h - g) * (ϑ₀ - ϑ))) < absVal (ψ (P.derivative.eval ϑ₀)) := by
    rw [hu, map_mul, map_mul]
    exact (mul_le_of_le_one_left zero_le (hψ _)).trans_lt hlt
  have h2 : absVal (ψ (P.derivative.eval ϑ₀ + (h - g) * (ϑ₀ - ϑ))) = 1 := by
    rw [map_add, Valuation.map_add_eq_of_lt_left _ hsmall, hu]
  rw [hP, map_mul ψ, map_mul absVal, h2, mul_one]

/-- `approxRingOf` holds the root `ϑ` of a polynomial `P` over `approxRingOf` within `|ϑ₀ - ϑ| < 1` of a point `ϑ₀ ∈ approxRingOf` at which `P'` has an inverse `v ∈ approxRingOf`. The fixed-slope Newton iterates converge to `ϑ` uniformly on the family. -/
theorem mem_approxRingOf_of_isRoot (hA : IsAdmFamily A) (hB : HasUnifBound hA)
    (hR : patchRing S τ δ ≤ (absVal (κ := κ)).integer) {P : (patchRing S τ δ)[X]}
    (hc : ∀ i, P.coeff i ∈ approxRingOf hA) {ϑ ϑ₀ v : patchRing S τ δ} (h0 : P.eval ϑ = 0)
    (hϑ₀ : ϑ₀ ∈ approxRingOf hA) (hv : v * P.derivative.eval ϑ₀ = 1) (hvA : v ∈ approxRingOf hA)
    (hlt : absVal ((ϑ₀ - ϑ : patchRing S τ δ) : Ω) < 1) : ϑ ∈ approxRingOf hA := by
  have heval : ∀ x ∈ approxRingOf hA, P.eval x ∈ approxRingOf hA := fun x hx => by
    rw [Polynomial.eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hc i) (pow_mem hx i)
  have hiter : ∀ J, (fun s => s - v * P.eval s)^[J] ϑ₀ ∈ approxRingOf hA := fun J => by
    induction J with
    | zero => exact hϑ₀
    | succ J ih =>
      rw [Function.iterate_succ_apply']
      exact sub_mem ih (mul_mem hvA (heval _ ih))
  have hsub : ∀ x : patchRing S τ δ, absVal ((patchRing S τ δ).subtype x) ≤ 1 := fun x =>
    (Valuation.mem_integer_iff _ _).1 (hR x.2)
  have hP1 : absVal ((P.eval ϑ₀ : patchRing S τ δ) : Ω) < 1 :=
    (absVal_map_sub_eq _ hsub P h0 hv hlt).symm.trans_lt hlt
  obtain ⟨c, hc1, ρ, hρ, hbound⟩ := hB _ (heval _ hϑ₀) hP1
  refine mem_approxRingOf_of_pow hA hc1 hρ fun J => ⟨_, hiter J, fun ψ hψ => ?_⟩
  have hψ := hA.isLocalContraction hψ
  have hA' : absVal (ψ (ϑ₀ - ϑ)) ≤ c := by
    rw [absVal_map_sub_eq ψ hψ.1 P h0 hv (hψ.2 _ hlt)]
    exact hbound ψ ‹_›
  rw [Valuation.map_sub_swap, ← map_sub]
  calc absVal (ψ ((fun s => s - v * P.eval s)^[J] ϑ₀ - ϑ)) ≤ absVal (ψ (ϑ₀ - ϑ)) ^ (J + 1) :=
        absVal_newton_le ψ hψ.1 P h0 hv J
    _ ≤ c ^ (J + 1) := pow_le_pow_left' hA' _
    _ ≤ c ^ J := pow_le_pow_of_le_one zero_le hc1.le J.le_succ

/-- `approxRing` holds the root `ϑ` of a polynomial `P` over `approxRing` within `|ϑ₀ - ϑ| < 1` of a point `ϑ₀ ∈ approxRing` at which `P'` has an inverse `v ∈ approxRing`. The fixed-slope Newton iterates converge to `ϑ` uniformly in the admissible maps. -/
theorem mem_approxRing_of_isRoot (hS : S ≤ (absVal (κ := κ)).integer)
    (hSF : (S : Set (HahnSeries ℝ κ)) ⊆ F) (hτ : IsGaussTuple F τ r) (hr : ∀ i, r i ≤ 1)
    (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) {P : (patchRing S τ δ)[X]}
    (hc : ∀ i, P.coeff i ∈ approxRing r) {ϑ ϑ₀ v : patchRing S τ δ} (h0 : P.eval ϑ = 0)
    (hϑ₀ : ϑ₀ ∈ approxRing r) (hv : v * P.derivative.eval ϑ₀ = 1) (hvA : v ∈ approxRing r)
    (hlt : absVal ((ϑ₀ - ϑ : patchRing S τ δ) : Ω) < 1) : ϑ ∈ approxRing r :=
  mem_approxRingOf_of_isRoot (isAdmFamily_isAdm r) (hasUnifBound_isAdm hS hSF hτ hr hδ)
    (patchRing_le_integer hS hτ hr) hc h0 hϑ₀ hv hvA hlt

/-! ### The maximum principle -/

theorem coe_mem_map_iff {T : Subring (patchRing S τ δ)} {x : patchRing S τ δ} :
    (x : Ω) ∈ T.map (patchRing S τ δ).subtype ↔ x ∈ T :=
  ⟨fun h => by
    obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 h
    exact (Subtype.ext hyx : y = x) ▸ hy, fun hx => Subring.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- `approxRingOf`, read in `Ω`, is `δ(τ)`-Hensel closed. -/
theorem isDeltaHenselClosed_map_approxRingOf (hA : IsAdmFamily A) (hB : HasUnifBound hA)
    (hR : patchRing S τ δ ≤ (absVal (κ := κ)).integer)
    (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) :
    IsDeltaHenselClosed (MvPolynomial.eval₂ S.subtype τ δ)
      ((approxRingOf hA).map (patchRing S τ δ).subtype) := by
  set M := (approxRingOf hA).map (patchRing S τ δ).subtype
  have hH := isDeltaHenselClosed_deltaHens (adjoinRing S τ) (MvPolynomial.eval₂ S.subtype τ δ)
  have hle : M ≤ patchRing S τ δ := fun x hx => by
    obtain ⟨y, -, rfl⟩ := Subring.mem_map.1 hx
    exact y.2
  have hne : ∀ {u : HahnSeries ℝ κ}, absVal u = 1 → u ≠ 0 := fun h h0 => by simp [h0] at h
  have hinv : ∀ u ∈ M, IsDeltaUnit M (MvPolynomial.eval₂ S.subtype τ δ) u → u⁻¹ ∈ M := by
    intro u hu hδu
    obtain ⟨u, huA, rfl⟩ := Subring.mem_map.1 hu
    have hv : ((u : Ω))⁻¹ ∈ patchRing S τ δ := hH.1 _ u.2 (hδu.mono hle)
    obtain ⟨h1, w, hw, n, hn⟩ := hδu
    obtain ⟨w, hwA, rfl⟩ := Subring.mem_map.1 hw
    refine Subring.mem_map.2 ⟨⟨_, hv⟩, mem_approxRingOf_of_mul_eq_one hA hB hδ huA
      (Subtype.ext (mul_inv_cancel₀ (hne h1))) hwA (n := n) ?_, rfl⟩
    rw [coe_evalR]
    exact hn
  refine ⟨hinv, fun P hP hc ϑ h0 ϑ₀ hϑ₀ hlt hδu => ?_⟩
  have hcR : ∀ i, P.coeff i ∈ patchRing S τ δ := fun i => hle (hc i)
  have hϑ : ϑ ∈ patchRing S τ δ := hH.2 P hP hcR ϑ h0 ϑ₀ (hle hϑ₀) hlt (hδu.mono hle)
  obtain ⟨ϑ₀, hϑ₀A, rfl⟩ := Subring.mem_map.1 hϑ₀
  have hcs : (P.coeffs : Set (HahnSeries ℝ κ)) ⊆ patchRing S τ δ := fun x hx => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    exact hcR n
  set P₀ := P.toSubring (patchRing S τ δ) hcs
  have hmap : P₀.map (patchRing S τ δ).subtype = P := Polynomial.map_toSubring _ _ _
  have hcoeff : ∀ n, P₀.coeff n = ⟨P.coeff n, hcR n⟩ := fun n =>
    Subtype.ext (Polynomial.coeff_toSubring P (patchRing S τ δ) hcs)
  have heval : ∀ x : patchRing S τ δ, P.eval (x : Ω) = ((P₀.eval x : patchRing S τ δ) : Ω) :=
    fun x => by
      rw [← hmap]
      exact Polynomial.eval_map_apply (f := (patchRing S τ δ).subtype) x
  have heval' : ∀ x : patchRing S τ δ,
      P.derivative.eval (x : Ω) = ((P₀.derivative.eval x : patchRing S τ δ) : Ω) := fun x => by
    rw [← hmap, Polynomial.derivative_map]
    exact Polynomial.eval_map_apply (f := (patchRing S τ δ).subtype) x
  have hcA : ∀ i, P₀.coeff i ∈ approxRingOf hA := fun i => by
    rw [hcoeff]
    exact coe_mem_map_iff.1 (hc i)
  have hu'A : P₀.derivative.eval ϑ₀ ∈ approxRingOf hA := by
    rw [Polynomial.eval_eq_sum_range]
    refine sum_mem fun i _ => mul_mem ?_ (pow_mem hϑ₀A i)
    rw [Polynomial.coeff_derivative]
    exact mul_mem (hcA _) (add_mem (natCast_mem _ i) (one_mem _))
  have hu'δ : IsDeltaUnit M (MvPolynomial.eval₂ S.subtype τ δ)
      ((P₀.derivative.eval ϑ₀ : patchRing S τ δ) : Ω) := by
    rw [← heval']
    exact hδu
  obtain ⟨v, hvA, hvv⟩ := Subring.mem_map.1 (hinv _ (Subring.mem_map.2 ⟨_, hu'A, rfl⟩) hu'δ)
  have hv : v * P₀.derivative.eval ϑ₀ = 1 := Subtype.ext <| by
    change (v : Ω) * ((P₀.derivative.eval ϑ₀ : patchRing S τ δ) : Ω) = 1
    rw [show (v : Ω) = _ from hvv]
    exact inv_mul_cancel₀ (hne hu'δ.1)
  have h0R : P₀.eval ⟨ϑ, hϑ⟩ = 0 := Subtype.ext <| by
    rw [← heval]
    exact h0
  have hlt' : absVal ((ϑ₀ - ⟨ϑ, hϑ⟩ : patchRing S τ δ) : Ω) < 1 := by
    rw [Valuation.map_sub_swap] at hlt
    exact hlt
  exact Subring.mem_map.2 ⟨⟨ϑ, hϑ⟩,
    mem_approxRingOf_of_isRoot hA hB hR hcA h0R hϑ₀A hv hvA hlt', rfl⟩

/-- `approxRing`, read in `Ω`, is `δ(τ)`-Hensel closed. -/
theorem isDeltaHenselClosed_map_approxRing (hS : S ≤ (absVal (κ := κ)).integer)
    (hSF : (S : Set (HahnSeries ℝ κ)) ⊆ F) (hτ : IsGaussTuple F τ r) (hr : ∀ i, r i ≤ 1)
    (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) :
    IsDeltaHenselClosed (MvPolynomial.eval₂ S.subtype τ δ)
      ((approxRing (S := S) (τ := τ) (δ := δ) r).map (patchRing S τ δ).subtype) :=
  isDeltaHenselClosed_map_approxRingOf (isAdmFamily_isAdm r) (hasUnifBound_isAdm hS hSF hτ hr hδ)
    (patchRing_le_integer hS hτ hr) hδ

/-- Every element of the patch ring is uniformly approximated by fractions on an admissible family with the uniform bound. -/
theorem mem_approxRingOf (hA : IsAdmFamily A) (hB : HasUnifBound hA)
    (hR : patchRing S τ δ ≤ (absVal (κ := κ)).integer)
    (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) (y : patchRing S τ δ) :
    y ∈ approxRingOf hA := by
  refine coe_mem_map_iff.1 (deltaHens_le ?_ (isDeltaHenselClosed_map_approxRingOf hA hB hR hδ) y.2)
  refine Subring.closure_le.2 (Set.union_subset (fun x hx => ?_) (Set.range_subset_iff.2 fun i => ?_))
  · refine Subring.mem_map.2 ⟨⟨x, patchRing.left_le hx⟩, fracRing_le_approxRingOf hA ?_, rfl⟩
    have h := evalR_mem_fracRing (τ := τ) (δ := δ) (MvPolynomial.C ⟨x, hx⟩)
    rwa [evalR_C] at h
  · refine Subring.mem_map.2 ⟨⟨τ i, patchRing.τ_mem i⟩, fracRing_le_approxRingOf hA ?_, rfl⟩
    have h := evalR_mem_fracRing (τ := τ) (δ := δ) (MvPolynomial.X i)
    rwa [evalR_X] at h

/-- Every element of the patch ring is uniformly approximated by fractions. -/
theorem mem_approxRing (hS : S ≤ (absVal (κ := κ)).integer)
    (hSF : (S : Set (HahnSeries ℝ κ)) ⊆ F) (hτ : IsGaussTuple F τ r) (hr : ∀ i, r i ≤ 1)
    (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1) (y : patchRing S τ δ) :
    y ∈ approxRing r :=
  mem_approxRingOf (isAdmFamily_isAdm r) (hasUnifBound_isAdm hS hSF hτ hr hδ)
    (patchRing_le_integer hS hτ hr) hδ y

end PatchMax

open PatchMax in
/-- **The maximum principle on a patch ring, outward form.** Let `τ` be a Gauss tuple of radii `r ≤ 1` over `F ⊇ S` with `|δ(τ)| = 1`, and `y` an element of the patch ring with `|y| < c`. There is `ρ > 1` such that `|σ y| < c` for every local contraction `σ` of the patch ring that restricts to an isometric `π` on `S` and has `|σ τ_i| ≤ ρ r_i`. -/
theorem exists_absVal_specialize_lt {F : IntermediateField k (HahnSeries ℝ κ)}
    {S : Subring (HahnSeries ℝ κ)} (hS : S ≤ (absVal (κ := κ)).integer)
    (hSF : (S : Set (HahnSeries ℝ κ)) ⊆ F) {e : ℕ} {τ : Fin e → HahnSeries ℝ κ}
    {r : Fin e → ℝ≥0} (hτ : IsGaussTuple F τ r) (hr : ∀ i, r i ≤ 1)
    {δ : MvPolynomial (Fin e) S} (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1)
    (y : patchRing S τ δ) {c : ℝ≥0} (hy : absVal (y : Ω) < c) :
    ∃ ρ : ℝ≥0, 1 < ρ ∧ ∀ π : S →+* HahnSeries ℝ κ, (∀ x : S, absVal (π x) = absVal (x : Ω)) →
      ∀ σ : patchRing S τ δ →+* HahnSeries ℝ κ, IsLocalContraction σ →
        (∀ x : S, σ ⟨x, patchRing.left_le x.2⟩ = π x) →
        (∀ i, absVal (σ ⟨τ i, patchRing.τ_mem i⟩) ≤ ρ * r i) → absVal (σ y) < c := by
  obtain ⟨c', hc', ρ, hρ, h⟩ :=
    exists_forall_absVal_map_le hS hSF hτ hr hδ (mem_approxRing hS hSF hτ hr hδ y) hy
  refine ⟨ρ, hρ, fun π hπ σ hσ hσS hστ => (h σ ⟨hσ, fun x => ?_, hστ⟩).trans_lt hc'⟩
  rw [hσS]
  exact (hπ x).le

/-- **The maximum principle on a patch ring.** Under the hypotheses of `exists_absVal_specialize_lt`, a local contraction `σ` of the patch ring that restricts to an isometric `π` on `S` and sends `τ_i` to `t_i` with `|t_i| ≤ r_i` does not increase absolute values. -/
theorem absVal_specialize_le {F : IntermediateField k (HahnSeries ℝ κ)}
    {S : Subring (HahnSeries ℝ κ)} (hS : S ≤ (absVal (κ := κ)).integer)
    (hSF : (S : Set (HahnSeries ℝ κ)) ⊆ F) {e : ℕ} {τ : Fin e → HahnSeries ℝ κ}
    {r : Fin e → ℝ≥0} (hτ : IsGaussTuple F τ r) (hr : ∀ i, r i ≤ 1)
    {δ : MvPolynomial (Fin e) S} (hδ : absVal (MvPolynomial.eval₂ S.subtype τ δ) = 1)
    {π : S →+* HahnSeries ℝ κ} (hπ : ∀ x : S, absVal (π x) = absVal (x : Ω))
    {t : Fin e → HahnSeries ℝ κ} (ht : ∀ i, absVal (t i) ≤ r i)
    {σ : patchRing S τ δ →+* HahnSeries ℝ κ} (hσ : IsLocalContraction σ)
    (hσS : ∀ x : S, σ ⟨x, patchRing.left_le x.2⟩ = π x)
    (hστ : ∀ i, σ ⟨τ i, patchRing.τ_mem i⟩ = t i) :
    ∀ y, absVal (σ y) ≤ absVal (y : Ω) := fun y =>
  le_of_forall_gt_imp_ge_of_dense fun c hc => by
    obtain ⟨ρ, hρ, h⟩ := exists_absVal_specialize_lt hS hSF hτ hr hδ y hc
    refine (h π hπ σ hσ hσS fun i => ?_).le
    rw [hστ]
    exact (ht i).trans (le_mul_of_one_le_left zero_le hρ.le)

end Singularity.Charts
