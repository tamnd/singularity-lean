/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Flows.OrthogonalPBasis
import Singularity.Flows.Proof.Large.Defs

/-!
# Orthogonal and orthonormal `p`-bases of spherically complete fields

This file is item F14 of the proof of Statement F (issue #1434). Let `v` be a rank one valuation of a field `K` of characteristic `p`, and assume that `(K, v)` is spherically complete (`Singularity.IsSphericallyComplete`). Then the members `τ_i, ℓ(y)` of an initial-form `p`-basis (`Singularity.IsInitialFormPBasis`, Section 19.3) form an orthogonal `p`-basis of `K`: the monomials span `K` over `K^p`, and not only a dense subspace. When every value is a `p`-th power, so that the `τ_i` are not needed, the lifts `ℓ(y)` of a `p`-basis of the residue field alone form an orthonormal `p`-basis: `|∑_I a_I^p ℓ^I| = max_I |a_I|^p`.

## Main definitions

* `Singularity.IsOrthonormalPBasis p v τ`: an orthogonal `p`-basis whose members have value `1`.

## Main results

* `Singularity.exists_eq_sum_pow_mul_of_isSphericallyComplete`: in a spherically complete field, finitely many elements `m_j` whose combinations `∑_j a_j^p m_j` dominate their components and approximate every element span `K` over `K^p`.
* `Singularity.IsOrthogonalPBasis.comp_equiv`: orthogonal `p`-bases may be reindexed.
* `Singularity.IsInitialFormPBasis.isOrthogonalPBasis_of_isSphericallyComplete`: an initial-form `p`-basis of a spherically complete field is an orthogonal `p`-basis.
* `Singularity.exists_isOrthogonalPBasis_of_isSphericallyComplete`: a spherically complete field with `Γ_v / pΓ_v` finite and a finite `p`-basis of `κ_v` has an orthogonal `p`-basis.
* `Singularity.IsOrthonormalPBasis.valuation_sum_pow`: for an orthonormal `p`-basis and every `N`, `|∑_f z_f^(p^N) τ^f| = max_f |z_f|^(p^N)` over the exponents `f` with entries below `p^N`.
* `Singularity.isOrthonormalPBasis_of_isSphericallyComplete` and `Singularity.exists_isOrthonormalPBasis_of_isSphericallyComplete`: if moreover every value is a `p`-th power, the lifts of a `p`-basis of `κ_v` form an orthonormal `p`-basis.

## Proof

Orthogonality is Proposition 19.3.2(b) (`Singularity.valuation_sum_initialMonomial`), and each `f ≠ 0` has a combination `s` of the monomials with `|f - s| < |f|` by Proposition 19.3.2(d) (`Singularity.exists_valuation_sub_sum_initialMonomial_lt`). Suppose that `f` is not a combination, and let `d` be the infimum of `|f - s|` over the combinations `s`. Choose combinations `s_n` with `|f - s_n| < d + 1/(n + 1)`. By orthogonality, the coefficients of the `s_n` at each monomial lie in a decreasing sequence of closed balls, which has a common point by spherical completeness. So there is a combination `w` with `|f - w| ≤ d`, and `f - w ≠ 0` has a combination `s` with `|f - w - s| < |f - w| ≤ d`, against the choice of `d`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal IsLocalRing Singularity.Algebra

universe u

namespace Singularity

section Span

variable {K : Type u} [Field K] {v : Valuation K ℝ≥0} {p : ℕ}

/-- **Spanning in a spherically complete field.** Let `(K, v)` be spherically complete with `v` of rank one, of characteristic `p`, and let `m_j` be finitely many elements such that every combination `∑_j b_j^p m_j` has value at least that of each component, and every `f ≠ 0` has a combination `s` with `|f - s| < |f|`. Then every element of `K` is such a combination. -/
theorem exists_eq_sum_pow_mul_of_isSphericallyComplete [hp : Fact p.Prime] [CharP K p]
    (hsc : IsSphericallyComplete v) {J : Type*} [Fintype J]
    (m : J → K) (horth : ∀ (b : J → K) (j : J), v (b j ^ p * m j) ≤ v (∑ i, b i ^ p * m i))
    (happrox : ∀ f : K, f ≠ 0 → ∃ a : J → K, v (f - ∑ j, a j ^ p * m j) < v f) (f : K) :
    ∃ a : J → K, f = ∑ j, a j ^ p * m j := by
  classical
  set S : (J → K) → K := fun a => ∑ j, a j ^ p * m j with hS
  have hSadd : ∀ a b, S (a + b) = S a + S b := fun a b => by
    simp only [hS, Pi.add_apply, add_pow_char, add_mul, Finset.sum_add_distrib]
  have hSsub : ∀ a b, S (a - b) = S a - S b := fun a b => by
    simp only [hS, Pi.sub_apply, sub_pow_char, sub_mul, Finset.sum_sub_distrib]
  by_contra hf
  push Not at hf
  -- The infimum `d` of the distances from `f` to the combinations.
  set D : Set ℝ≥0 := Set.range fun a => v (f - S a) with hD_def
  set d := sInf D with hd_def
  have hd : ∀ a, d ≤ v (f - S a) := fun a => csInf_le (OrderBot.bddBelow _) ⟨a, rfl⟩
  have hD : D.Nonempty := ⟨_, 0, rfl⟩
  set ρ : ℕ → ℝ≥0 := fun n => d + 1 / ((n : ℝ≥0) + 1) with hρ_def
  have hρ : Antitone ρ := fun n k hnk => by
    simp only [hρ_def]
    gcongr
  have hseq : ∀ n, ∃ a, v (f - S a) < ρ n := fun n => by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_csInf_lt hD
      (lt_add_of_pos_right d (by positivity) : d < ρ n)
    exact ⟨a, ha⟩
  choose a ha using hseq
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  -- The coefficients of the `s_n` stay in decreasing balls, so they converge in the ball sense.
  have hcoord : ∀ j, ∃ x : K, ∀ n, v ((x - a n j) ^ p * m j) ≤ ρ n := fun j => by
    by_cases hmj : m j = 0
    · exact ⟨0, fun n => by simp [hmj]⟩
    have hμ : 0 < v (m j) := (Valuation.pos_iff v).2 hmj
    have hiff : ∀ (z : K) (r : ℝ≥0), v z ≤ (r / v (m j)) ^ (p : ℝ)⁻¹ ↔ v (z ^ p * m j) ≤ r :=
      fun z r => by
        rw [NNReal.le_rpow_inv_iff hpos, NNReal.rpow_natCast, le_div_iff₀ hμ, map_mul, map_pow]
    have hnest : ∀ n k, n ≤ k → v (a k j - a n j) ≤ (ρ n / v (m j)) ^ (p : ℝ)⁻¹ :=
      fun n k hnk => by
        rw [hiff]
        calc v ((a k j - a n j) ^ p * m j) ≤ v (S (a k - a n)) := horth (a k - a n) j
          _ = v ((f - S (a n)) - (f - S (a k))) := by rw [hSsub]; ring_nf
          _ ≤ ρ n := v.map_sub_le (ha n).le ((ha k).le.trans (hρ hnk))
    obtain ⟨x, hx⟩ := hsc.exists_forall (fun n => a n j) (fun n => (ρ n / v (m j)) ^ (p : ℝ)⁻¹)
      fun n k => by
        rcases le_total n k with hnk | hkn
        · rw [Valuation.map_sub_swap]
          exact (hnest n k hnk).trans (le_max_left _ _)
        · exact (hnest k n hkn).trans (le_max_right _ _)
    exact ⟨x, fun n => (hiff _ _).1 (hx n)⟩
  choose x hx using hcoord
  -- The combination `w` with these coefficients is within `d` of `f`.
  have hw : ∀ n, v (f - S x) ≤ ρ n := fun n => by
    have h1 : v (S x - S (a n)) ≤ ρ n := by
      rw [← hSsub]
      exact v.map_sum_le fun j _ => hx j n
    calc v (f - S x) = v ((f - S (a n)) - (S x - S (a n))) := by ring_nf
      _ ≤ ρ n := v.map_sub_le (ha n).le h1
  have hle : v (f - S x) ≤ d := by
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hlt)
    have := hw n
    simp only [hρ_def] at this
    have h2 : d + 1 / ((n : ℝ≥0) + 1) < v (f - S x) := by
      calc d + 1 / ((n : ℝ≥0) + 1) < d + (v (f - S x) - d) := by gcongr
        _ = v (f - S x) := add_tsub_cancel_of_le hlt.le
    exact this.not_gt h2
  obtain ⟨b, hb⟩ := happrox (f - S x) (sub_ne_zero.2 (hf x))
  have hfb : f - S x - S b = f - S (x + b) := by rw [hSadd]; ring
  rw [hfb] at hb
  exact (hb.trans_le hle).not_ge (hd _)

end Span

section Reindex

variable {K : Type*} [Field K] {p : ℕ} [ExpChar K p] {v : Valuation K ℝ≥0} {σ σ' : Type*}
  [Fintype σ] [Fintype σ'] [DecidableEq σ']

omit [ExpChar K p] [DecidableEq σ'] in
/-- The monomials of `τ ∘ e` are the monomials of `τ`, reindexed by `α ↦ α ∘ e⁻¹`. -/
theorem prod_comp_equiv_pow (τ : σ → K) (e : σ' ≃ σ) (α : σ' → Fin p) :
    ∏ s, (τ ∘ e) s ^ (α s : ℕ) = ∏ s, τ s ^ ((e.arrowCongr (Equiv.refl (Fin p)) α) s : ℕ) :=
  Fintype.prod_equiv e _ _ fun s => by simp

/-- An orthogonal `p`-basis stays orthogonal after reindexing. -/
theorem IsOrthogonalPBasis.comp_equiv {_ : DecidableEq σ} {τ : σ → K} (h : IsOrthogonalPBasis p v τ) (e : σ' ≃ σ) :
    IsOrthogonalPBasis p v (τ ∘ e) := by
  set E := e.arrowCongr (Equiv.refl (Fin p)) with hE
  have hmon : (fun α : σ' → Fin p => ∏ s, (τ ∘ e) s ^ (α s : ℕ)) =
      (fun α : σ → Fin p => ∏ s, τ s ^ (α s : ℕ)) ∘ E :=
    funext fun α => prod_comp_equiv_pow τ e α
  refine ⟨⟨?_, ?_⟩, fun a => ?_⟩
  · rw [hmon]
    exact h.1.1.comp E E.injective
  · rw [hmon, E.surjective.range_comp]
    exact h.1.2
  · have hterm : ∀ α : σ' → Fin p, a α ^ p * ∏ s, (τ ∘ e) s ^ (α s : ℕ) =
        (a ∘ E.symm) (E α) ^ p * ∏ s, τ s ^ (E α s : ℕ) := fun α => by
      rw [prod_comp_equiv_pow, Function.comp_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_equiv E _ (fun β => (a ∘ E.symm) β ^ p * ∏ s, τ s ^ (β s : ℕ)) hterm, h.2]
    refine le_antisymm (Finset.sup_le fun β _ => ?_) (Finset.sup_le fun α _ => ?_)
    · rw [← E.apply_symm_apply β, ← hterm]
      exact Finset.le_sup (f := fun α => v (a α ^ p * ∏ s, (τ ∘ e) s ^ (α s : ℕ)))
        (Finset.mem_univ _)
    · rw [hterm]
      exact Finset.le_sup (f := fun β => v ((a ∘ E.symm) β ^ p * ∏ s, τ s ^ (β s : ℕ)))
        (Finset.mem_univ _)

end Reindex

section Orthogonal

variable {K : Type u} [Field K] {v : Valuation K ℝ≥0} {p : ℕ} {ι : Type*} [Fintype ι]

open scoped Classical in
/-- **Orthogonal `p`-bases of a spherically complete field** (item F14 of the proof of Statement F). If `(K, v)` is spherically complete with `v` of rank one, the members `τ_i, ℓ(y)` of an initial-form `p`-basis form an orthogonal `p`-basis of `K`. -/
theorem IsInitialFormPBasis.isOrthogonalPBasis_of_isSphericallyComplete [hp : Fact p.Prime]
    [CharP K p] (hsc : IsSphericallyComplete v) {τ : ι → K}
    {T : Finset (ResidueField v.valuationSubring)} (h : IsInitialFormPBasis v p τ T)
    {ℓ : ResidueField v.valuationSubring → v.valuationSubring}
    (hℓ : ∀ y, residue v.valuationSubring (ℓ y) = y) :
    IsOrthogonalPBasis p v (Sum.elim τ fun y : T => (ℓ y : K)) := by
  obtain ⟨hτ0, hτ, hτs, hT⟩ := h
  have hli := linearIndependent_prod_sumElim hτ0 hτ hT.1 hℓ
  have hsum := valuation_sum_initialMonomial hτ0 hτ hT.1 hℓ
  let e := Equiv.sumArrowEquivProdArrow ι T (Fin p)
  refine ⟨⟨hli, eq_top_iff.2 fun f _ => ?_⟩, fun a => ?_⟩
  · -- Spanning, from spherical completeness.
    obtain ⟨a, rfl⟩ := exists_eq_sum_pow_mul_of_isSphericallyComplete hsc (initialMonomial τ ℓ)
      (fun b j => by
        rw [hsum b]
        exact Finset.le_sup (f := fun j => v (b j ^ p * initialMonomial τ ℓ j))
          (Finset.mem_univ j))
      (fun f hf => exists_valuation_sub_sum_initialMonomial_lt hτ0 hτs hT hℓ hf) f
    rw [← e.sum_comp]
    refine Submodule.sum_mem _ fun α _ => ?_
    rw [← prod_sumElim_pow]
    have hmem : a (e α) ^ p ∈ (frobenius K p).fieldRange := ⟨a (e α), frobenius_def _ _⟩
    exact Submodule.smul_mem _ (⟨_, hmem⟩ : (frobenius K p).fieldRange)
      (Submodule.subset_span ⟨α, rfl⟩)
  · -- Orthogonality is Proposition 19.3.2(b), after reindexing.
    have hterm : ∀ α : ι ⊕ T → Fin p,
        a α ^ p * ∏ s, Sum.elim τ (fun y : T => (ℓ y : K)) s ^ (α s : ℕ) =
          (a ∘ e.symm) (e α) ^ p * initialMonomial τ ℓ (e α) := fun α => by
      rw [prod_sumElim_pow, Function.comp_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_equiv e (fun α => a α ^ p *
        ∏ s, Sum.elim τ (fun y : T => (ℓ y : K)) s ^ (α s : ℕ))
      (fun j => (a ∘ e.symm) j ^ p * initialMonomial τ ℓ j) hterm, hsum]
    refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun α _ => ?_)
    · rw [← e.apply_symm_apply j, ← hterm]
      exact Finset.le_sup (f := fun α => v (a α ^ p *
        ∏ s, Sum.elim τ (fun y : T => (ℓ y : K)) s ^ (α s : ℕ))) (Finset.mem_univ _)
    · rw [hterm]
      exact Finset.le_sup (f := fun j => v ((a ∘ e.symm) j ^ p * initialMonomial τ ℓ j))
        (Finset.mem_univ _)

/-- Every class in `Γ_v / pΓ_v` is the class of the value of some `x ≠ 0`. -/
theorem exists_valueClass_eq (g : ModN (Additive v.valuationSubring.ValueGroupˣ) p) :
    ∃ x : K, x ≠ 0 ∧ valueClass v.valuationSubring p x = g := by
  obtain ⟨g', hg⟩ := Submodule.mkQ_surjective _ g
  obtain ⟨x, hx⟩ := ValuationSubring.valuation_surjective _
    ((Additive.toMul g' : v.valuationSubring.ValueGroupˣ) : v.valuationSubring.ValueGroup)
  have hx0 : x ≠ 0 := fun h => (Additive.toMul g').ne_zero (by rw [← hx, h, map_zero])
  have hg' : Additive.ofMul (Units.mk0 (v.valuationSubring.valuation x)
      ((Valuation.ne_zero_iff _).2 hx0)) = g' := by
    rw [← ofMul_toMul g']
    exact congrArg Additive.ofMul (Units.ext hx)
  refine ⟨x, hx0, ?_⟩
  rw [valueClass, dite_eq_right hx0, hg']
  exact hg

/-- **Existence of orthogonal `p`-bases in a spherically complete field.** If `(K, v)` is spherically complete with `v` of rank one, `Γ_v / pΓ_v` is finite and the residue field has a finite `p`-basis, then `K` has an orthogonal `p`-basis. -/
theorem exists_isOrthogonalPBasis_of_isSphericallyComplete [hp : Fact p.Prime] [CharP K p]
    (hsc : IsSphericallyComplete v)
    (hΓ : Module.Finite (ZMod p) (ModN (Additive v.valuationSubring.ValueGroupˣ) p))
    {T : Finset (ResidueField v.valuationSubring)}
    (hT : IsPBasis (⊥ : Subfield (ResidueField v.valuationSubring)) p T) :
    ∃ (σ : Type u) (_ : Fintype σ) (_ : DecidableEq σ) (τ : σ → K), IsOrthogonalPBasis p v τ := by
  classical
  let b := Module.finBasis (ZMod p) (ModN (Additive v.valuationSubring.ValueGroupˣ) p)
  choose τ hτ0 hτ using fun i => exists_valueClass_eq (v := v) (b i)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ResidueField v.valuationSubring → v.valuationSubring,
      ∀ y, residue v.valuationSubring (ℓ y) = y :=
    ⟨fun y => (residue_surjective y).choose, fun y => (residue_surjective y).choose_spec⟩
  have h : IsInitialFormPBasis v p τ T :=
    ⟨hτ0, by simpa only [hτ] using b.linearIndependent, by simpa only [hτ] using b.span_eq, hT⟩
  exact ⟨_, _, _, _, h.isOrthogonalPBasis_of_isSphericallyComplete hsc hℓ⟩

end Orthogonal

section Orthonormal

variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (v : Valuation K ℝ≥0) {σ : Type*} [Fintype σ]
  [DecidableEq σ]

/-- **Orthonormal `p`-bases.** The finite family `τ` is an orthogonal `p`-basis of `K` whose members have value `1`, so `|∑_I a_I^p τ^I| = max_I |a_I|^p` for all coefficients `a_I`. -/
def IsOrthonormalPBasis (τ : σ → K) : Prop :=
  IsOrthogonalPBasis p v τ ∧ ∀ i, v (τ i) = 1

variable {p v}

/-- For an orthonormal `p`-basis, the value of a combination is the largest `p`-th power of the value of a coefficient. -/
theorem IsOrthonormalPBasis.valuation_sum {τ : σ → K} (h : IsOrthonormalPBasis p v τ)
    (a : (σ → Fin p) → K) :
    v (∑ α, a α ^ p * ∏ i, τ i ^ (α i : ℕ)) = Finset.univ.sup fun α => v (a α) ^ p := by
  rw [h.1.2 a]
  congr 1
  funext α
  simp [map_prod, h.2]

/-- **Iterated orthonormal `p`-bases.** For an orthonormal `p`-basis `τ` and every `N`, the value of
`∑_f z_f^(p^N) τ^f`, over the exponents `f` with entries below `p^N`, is the largest value
`|z_f|^(p^N)` of a term. -/
theorem IsOrthonormalPBasis.valuation_sum_pow {τ : σ → K} (h : IsOrthonormalPBasis p v τ) (N : ℕ)
    (z : (σ → Fin (p ^ N)) → K) :
    v (∑ f, z f ^ p ^ N * ∏ i, τ i ^ (f i : ℕ)) = Finset.univ.sup fun f => v (z f) ^ p ^ N := by
  induction N with
  | zero =>
    have h0 : ∀ f : σ → Fin (p ^ 0), f = fun _ => ⟨0, by simp⟩ := fun f => funext fun i =>
      Fin.ext (by have := (f i).2; simp only [pow_zero, Nat.lt_one_iff] at this; exact this)
    have hu : (Finset.univ : Finset (σ → Fin (p ^ 0))) = {fun _ => ⟨0, by simp⟩} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun f _ => h0 f⟩
    rw [hu, Finset.sum_singleton, Finset.sup_singleton]
    simp
  | succ N ih =>
    -- Split each exponent `F_i` below `p^(N+1)` as `α_i + p g_i` with `α_i < p` and `g_i < p^N`.
    let e : (σ → Fin (p ^ N)) × (σ → Fin p) ≃ (σ → Fin (p ^ (N + 1))) :=
      (Equiv.arrowProdEquivProdArrow σ (fun _ => Fin (p ^ N)) fun _ => Fin p).symm.trans
        (Equiv.piCongrRight fun _ => finProdFinEquiv.trans (finCongr (pow_succ p N).symm))
    have he : ∀ y i, (e y i : ℕ) = y.2 i + p * y.1 i := fun _ _ => rfl
    set a : (σ → Fin p) → K := fun α => ∑ g, z (e (g, α)) ^ p ^ N * ∏ i, τ i ^ (g i : ℕ) with ha
    have hsum : ∑ F, z F ^ p ^ (N + 1) * ∏ i, τ i ^ (F i : ℕ) =
        ∑ α, a α ^ p * ∏ i, τ i ^ (α i : ℕ) := by
      rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hfrob := map_sum (frobenius K p)
        (fun g => z (e (g, α)) ^ p ^ N * ∏ i, τ i ^ (g i : ℕ)) Finset.univ
      simp only [frobenius_def] at hfrob
      rw [ha, hfrob, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_succ, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [he, pow_add, pow_mul', mul_comm]
    rw [hsum, h.valuation_sum]
    simp only [ha, ih]
    refine le_antisymm (Finset.sup_le fun α _ => ?_) (Finset.sup_le fun F _ => ?_)
    · have hp0 : p ≠ 0 := (expChar_pos K p).ne'
      rw [Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x : ℝ≥0 => x ^ p) (pow_left_mono p)
        (zero_pow hp0)]
      refine Finset.sup_le fun g _ => ?_
      simp only [Function.comp_apply, ← pow_mul, ← pow_succ]
      exact Finset.le_sup (f := fun F => v (z F) ^ p ^ (N + 1)) (Finset.mem_univ (e (g, α)))
    · obtain ⟨⟨g, α⟩, rfl⟩ := e.surjective F
      calc v (z (e (g, α))) ^ p ^ (N + 1) = (v (z (e (g, α))) ^ p ^ N) ^ p := by
            rw [← pow_mul, ← pow_succ]
        _ ≤ (Finset.univ.sup fun g' => v (z (e (g', α))) ^ p ^ N) ^ p := by
            gcongr
            exact Finset.le_sup (f := fun g' => v (z (e (g', α))) ^ p ^ N) (Finset.mem_univ g)
        _ ≤ _ := Finset.le_sup
            (f := fun α => (Finset.univ.sup fun g' => v (z (e (g', α))) ^ p ^ N) ^ p)
            (Finset.mem_univ α)

end Orthonormal

section OrthonormalExistence

variable {K : Type u} [Field K] {v : Valuation K ℝ≥0} {p : ℕ}

open scoped Classical in
/-- **Orthonormal `p`-bases of a spherically complete field** (item F14 of the proof of Statement F). Let `(K, v)` be spherically complete with `v` of rank one, and assume that every value is a `p`-th power, `|x| = |c|^p`. Then lifts `ℓ(y)` of a finite `p`-basis `T` of the residue field form an orthonormal `p`-basis of `K`. -/
theorem isOrthonormalPBasis_of_isSphericallyComplete [hp : Fact p.Prime] [CharP K p]
    (hsc : IsSphericallyComplete v)
    (hdiv : ∀ x : K, x ≠ 0 → ∃ c : K, v x = v c ^ p)
    {T : Finset (ResidueField v.valuationSubring)}
    (hT : IsPBasis (⊥ : Subfield (ResidueField v.valuationSubring)) p T)
    {ℓ : ResidueField v.valuationSubring → v.valuationSubring}
    (hℓ : ∀ y, residue v.valuationSubring (ℓ y) = y) :
    IsOrthonormalPBasis p v fun y : T => (ℓ y : K) := by
  -- With no `τ_i`, the empty family spans `Γ_v / pΓ_v = 0`.
  have hspan : Submodule.span (ZMod p) (Set.range fun i : Empty =>
      valueClass v.valuationSubring p (Empty.elim i : K)) = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨x, hx0, rfl⟩ := exists_valueClass_eq (v := v) g
    obtain ⟨c, hc⟩ := hdiv x hx0
    rw [valueClass_eq_of_valuation_eq (p := p) (show v x = v (c ^ p) by rw [map_pow, hc]),
      valueClass_pow_self]
    exact Submodule.zero_mem _
  have h : IsInitialFormPBasis v p (fun i : Empty => (Empty.elim i : K)) T :=
    ⟨fun i => i.elim, linearIndependent_empty_type, hspan, hT⟩
  have ho := (h.isOrthogonalPBasis_of_isSphericallyComplete hsc hℓ).comp_equiv
    (Equiv.emptySum Empty T).symm
  refine ⟨?_, fun y => ?_⟩
  · convert ho using 1
    funext y
    rfl
  · -- The lifts are units, since `0 ∉ T`.
    have hy : residue v.valuationSubring (ℓ y) ≠ 0 := by
      rw [hℓ]
      exact fun h0 => zero_notMem_of_isPIndependent hT.1 (h0 ▸ y.2)
    have hle : v (ℓ y : K) ≤ 1 := (v.mem_valuationSubring_iff _).1 (ℓ y).2
    refine le_antisymm hle (not_lt.1 fun hlt => hy ?_)
    exact (residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff (v := v)).2 hlt)

/-- **Existence of orthonormal `p`-bases in a spherically complete field.** If `(K, v)` is spherically complete with `v` of rank one, every value is a `p`-th power and the residue field has a finite `p`-basis, then `K` has an orthonormal `p`-basis. -/
theorem exists_isOrthonormalPBasis_of_isSphericallyComplete [hp : Fact p.Prime] [CharP K p]
    (hsc : IsSphericallyComplete v)
    (hdiv : ∀ x : K, x ≠ 0 → ∃ c : K, v x = v c ^ p)
    {T : Finset (ResidueField v.valuationSubring)}
    (hT : IsPBasis (⊥ : Subfield (ResidueField v.valuationSubring)) p T) :
    ∃ (σ : Type u) (_ : Fintype σ) (_ : DecidableEq σ) (τ : σ → K), IsOrthonormalPBasis p v τ := by
  classical
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ResidueField v.valuationSubring → v.valuationSubring,
      ∀ y, residue v.valuationSubring (ℓ y) = y :=
    ⟨fun y => (residue_surjective y).choose, fun y => (residue_surjective y).choose_spec⟩
  exact ⟨T, inferInstance, inferInstance, _,
    isOrthonormalPBasis_of_isSphericallyComplete hsc hdiv hT hℓ⟩

end OrthonormalExistence

end Singularity
