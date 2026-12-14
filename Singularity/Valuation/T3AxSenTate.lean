/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3PDegreeAtMostM
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.Trace.Basic

/-!
# The theorem of Ax, Sen and Tate in characteristic `p`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), step B5.1 of the proof tree, in the case `d ≤ m`. It proves Lemma 7.2.10 (Lemma 6.8.7) and Proposition 7.2.11 (Proposition 6.8.8) of Volume 9 of the handbook. Let `H` be a henselian valued field of characteristic `p` and rank one, and let `K ⊆ H`. If each element of `H` is a limit of elements that are algebraic over `K`, then each element of `H` is a limit of elements of the perfect closure of `M = K̃ ∩ H`.

The fields are subfields of one algebraically closed valued field `Ω` with values in `ℝ≥0`. In the handbook `Ω` is the completion `Ω_H` of an algebraic closure of `H`. The algebraic closure `K̃` of `K` in `Ω` is `algebraicClosure K Ω`. The perfect closure of `M` in `Ω` is the set `rootSet M p` of the `x` with `x ^ p ^ n ∈ M` for some `n` (`Singularity.T3PDegreeAtMostM.rootSet`).

## Main results

* `Singularity.T3AxSenTate.IsHenselianIn`: the field `H` is henselian, in the form that conjugate elements over `H` have the same value.
* `Singularity.T3AxSenTate.exists_valuation_sub_le_two_mul`: Lemma 7.2.10 (Lemma 6.8.7), the almost trace. Let `F` be a perfect field in `Ω`, and let `α` be integral over `F`. If each conjugate `β` of `α` over `F` has `v (β - α) ≤ δ`, and conjugates over `F` of the elements of `F(α)` have equal values, then some `a ∈ F` has `v (α - a) ≤ 2 δ`.
* `Singularity.T3AxSenTate.isConjRoot_of_isConjRoot`: let `F` contain `M = K̃ ∩ H`. Then two elements of `K̃` that are conjugate over `F` are conjugate over `H`.
* `Singularity.T3AxSenTate.subset_closure_rootSet`: Proposition 7.2.11 (Proposition 6.8.8). If `H` is henselian and `H` is in the closure of `K̃`, then `H` is in the closure of the perfect closure of `K̃ ∩ H`.

## The proof

For Lemma 7.2.10, let `L = F(α)`. The trace of `L` over `F` is onto, so some `c₁ ∈ L` has the trace `1`. The field `L` is perfect, so `c = c₁ ^ (1 / p ^ n)` is in `L`, and `v c ≤ 2` for a large `n`. The sum `∑ σ c` over the embeddings `σ` of `L` in `Ω` is `1`, because its `p ^ n`-th power is `∑ σ c₁ = 1`. Put `a = Tr (c α)`. Then `a - α = ∑ σ c (σ α - α)`. Each `σ c` is a conjugate of `c`, so `v (σ c) = v c ≤ 2`, and each `σ α` is a conjugate of `α`, so `v (σ α - α) ≤ δ`.

For Proposition 7.2.11 the handbook extends each automorphism of `K̃` over `M` to an automorphism of an algebraic closure of `H` with infinite Galois theory. Here the proof uses the minimal polynomials. Let `γ ∈ K̃`, and let `g` be the minimal polynomial of `γ` over `H`. The roots of `g` are conjugates of `γ` over `K`, so they are in `K̃`. The coefficients of `g` are sums of products of the roots, so they are in `K̃ ∩ H = M`. So `g` is a polynomial over `M`, and the minimal polynomial of `γ` over a field `F ⊇ M` divides `g`. So a conjugate of `γ` over `F` is a conjugate over `H`. Let `u ∈ H` and take `α ∈ K̃` near `u`. A conjugate `β` of `α` over `H` has `v (β - u) = v (α - u)`, since `H` is henselian. So the conjugates of `α` over the perfect closure `F` of `M` are near `α`, and Lemma 7.2.10 gives `a ∈ F` near `α`, so near `u`.

## The scope

* A henselian field `H` is here a subfield of `Ω` such that conjugate elements over `H` in `Ω` have the same value (`IsHenselianIn`). This is the property of a henselian field that the handbook uses: each automorphism of an algebraic closure of `H` over `H` is an isometry. The bridge from other definitions of a henselian field to this one is not in this file.
* The handbook asks that `Ω` is the completion of an algebraic closure of `H`. Here `Ω` is an algebraically closed valued field that contains `H`, and it need not be complete. The proof does not use that `M` is henselian (quoted in the handbook from the book of Kuhlmann), and it does not use infinite Galois theory.
* Theorem 7.2.12 (Theorem 6.8.9), Corollary 7.2.13 (Corollary 6.8.10) and Theorem 7.3.12 (Theorem 6.8.3) are not proved here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.2: Lemma 7.2.10 (Lemma 6.8.7) and Proposition 7.2.11 (Proposition 6.8.8).
* The handbook, Volume 9, Section 6.8: the case `d ≤ m`.
* J. Ax, Zeros of polynomials over local fields: the Galois action, J. Algebra 15 (1970), 417-428.
-/

open scoped NNReal Polynomial

open Polynomial Singularity.T3PDegreeAtMostM

namespace Singularity

namespace T3AxSenTate

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]

/-- **A henselian subfield.** The subfield `H` of `Ω` is henselian in this form: if `y ∈ Ω` is a conjugate over `H` of an element `x ∈ Ω` that is integral over `H`, then `v y = v x`. When `Ω` is algebraically closed, this says that each automorphism of the algebraic closure of `H` in `Ω` over `H` is an isometry. It is the property of a henselian field that the proof of Proposition 7.2.11 (Proposition 6.8.8) in Volume 9 of the handbook uses. -/
def IsHenselianIn (H : Subfield Ω) : Prop :=
  ∀ x y : Ω, IsIntegral H x → IsConjRoot H x y → Valued.v y = Valued.v x

section AlmostTrace

variable [IsAlgClosed Ω]

omit [Valued Ω ℝ≥0] in
/-- **The sum of the embeddings of `c₁ ^ (1 / p ^ n)`.** Let `L` be finite and separable over `F` inside `Ω`, and let `c ^ p ^ n` have the trace `1`. Then the sum of the images of `c` under the embeddings of `L` in `Ω` over `F` is `1`. -/
theorem sum_embeddings_eq_one {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {F L : Type*} [Field F] [Field L] [Algebra F L] [Algebra F Ω]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] {c : L} {n : ℕ}
    (hc : Algebra.trace F L (c ^ p ^ n) = 1) : ∑ σ : L →ₐ[F] Ω, σ c = 1 := by
  have h1 : (∑ σ : L →ₐ[F] Ω, σ c) ^ p ^ n = 1 := by
    rw [sum_pow_char_pow]
    simp_rw [← map_pow]
    rw [← trace_eq_sum_embeddings (E := Ω), hc, map_one]
  have h2 : ((∑ σ : L →ₐ[F] Ω, σ c) - 1) ^ p ^ n = 0 := by
    rw [sub_pow_char_pow, h1, one_pow, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp h2)

/-- **The almost trace.** Volume 9, Lemma 7.2.10 (Lemma 6.8.7), of the handbook. Let `F` be a perfect field with `Ω` an algebra over `F`, and let `α ∈ Ω` be integral over `F`. Assume that each conjugate `β` of `α` over `F` has `v (β - α) ≤ δ`, and that conjugate elements of `F(α)` over `F` have the same value. Then some `a ∈ F` has `v (α - a) ≤ 2 δ`. In the handbook `δ` is the largest value of the `σ α - α`, and the factor `2` is any real number greater than `1`. -/
theorem exists_valuation_sub_le_two_mul (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] {F : Type*}
    [Field F] [Algebra F Ω] [PerfectField F] {α : Ω} (hα : IsIntegral F α) {δ : ℝ≥0}
    (hconj : ∀ β : Ω, IsConjRoot F α β → Valued.v (β - α) ≤ δ)
    (hval : ∀ γ ∈ IntermediateField.adjoin F {α}, ∀ β : Ω, IsConjRoot F γ β →
      Valued.v β = Valued.v γ) :
    ∃ a : F, Valued.v (α - algebraMap F Ω a) ≤ 2 * δ := by
  classical
  set L := IntermediateField.adjoin F {α} with hL
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hα
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
  have : PerfectField L := Algebra.IsAlgebraic.perfectField F
  have : CharP L p := (algebraMap L Ω).charP (algebraMap L Ω).injective p
  have : PerfectRing L p := PerfectField.toPerfectRing p
  obtain ⟨c₁, hc₁⟩ := Algebra.trace_surjective F L 1
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Valued.v (c₁ : Ω)) (one_lt_two : (1 : ℝ≥0) < 2)
  set n := k with hn
  set c : L := (iterateFrobeniusEquiv L p n).symm c₁ with hcdef
  have hcp : c ^ p ^ n = c₁ := (iterateFrobeniusEquiv_def L p n c).symm.trans
    ((iterateFrobeniusEquiv L p n).apply_symm_apply c₁)
  -- The value of `c` is at most `2`.
  have hc2 : Valued.v (c : Ω) ≤ 2 := by
    have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    refine le_of_pow_le_pow_left₀ hpn zero_le ?_
    rw [← map_pow, ← IntermediateField.coe_pow, hcp]
    refine hk.le.trans (pow_le_pow_right₀ one_le_two ?_)
    exact (Nat.lt_pow_self hp.out.one_lt).le
  have hsum : ∑ σ : L →ₐ[F] Ω, σ c = 1 := sum_embeddings_eq_one (p := p) (hcp ▸ hc₁)
  set α' : L := IntermediateField.AdjoinSimple.gen F α with hα'
  -- The conjugates of the elements of `L`.
  have hroot : ∀ (σ : L →ₐ[F] Ω) (x : L), IsConjRoot F (x : Ω) (σ x) := by
    intro σ x
    rw [isConjRoot_def, minpoly.algHom_eq σ σ.toRingHom.injective,
      ← minpoly.algHom_eq L.val L.val.toRingHom.injective]
    rfl
  refine ⟨Algebra.trace F L (c * α'), ?_⟩
  have heq : algebraMap F Ω (Algebra.trace F L (c * α')) - α =
      ∑ σ : L →ₐ[F] Ω, σ c * (σ α' - α) := by
    rw [trace_eq_sum_embeddings (E := Ω)]
    simp_rw [mul_sub, Finset.sum_sub_distrib, map_mul, ← Finset.sum_mul, hsum, one_mul]
  rw [Valuation.map_sub_swap, heq]
  refine Valuation.map_sum_le _ fun σ _ => ?_
  have e1 : Valued.v (σ c) ≤ 2 := by
    rw [hval (c : Ω) c.2 (σ c) (hroot σ c)]
    exact hc2
  have e2 : Valued.v (σ α' - α) ≤ δ := hconj (σ α') (hroot σ α')
  rw [map_mul]
  gcongr

end AlmostTrace

section Closure

variable [IsAlgClosed Ω]

/-- **The algebraic closure of `K` in `Ω`, as a subfield.** -/
noncomputable abbrev algClosure (K : Subfield Ω) : Subfield Ω :=
  (algebraicClosure K Ω).toSubfield

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
/-- **Integral over a larger field.** Let `K ≤ H` be subfields of `Ω`. An element of `Ω` that is integral over `K` is integral over `H`. -/
theorem isIntegral_of_le {K H : Subfield Ω} (hKH : K ≤ H) {x : Ω} (hx : IsIntegral K x) :
    IsIntegral H x :=
  IsIntegral.map_of_comp_eq (Subfield.inclusion hKH) (RingHom.id Ω) (RingHom.ext fun _ => rfl) hx

omit [Valued Ω ℝ≥0] in
/-- **Conjugates over a field that contains `K̃ ∩ H`.** Let `K ≤ H` be subfields of `Ω`, and let `F` be a field over which `Ω` is an algebra, whose image contains `M = K̃ ∩ H`. Let `γ ∈ K̃`. Then each conjugate of `γ` over `F` is a conjugate of `γ` over `H`. The minimal polynomial `g` of `γ` over `H` has its roots in `K̃`, so its coefficients are in `M`, and the minimal polynomial of `γ` over `F` divides `g`. -/
theorem isConjRoot_of_isConjRoot {K H : Subfield Ω} (hKH : K ≤ H) {F : Type*} [Field F]
    [Algebra F Ω] (hMF : ∀ x ∈ algClosure K ⊓ H, x ∈ (algebraMap F Ω).range) {γ β : Ω}
    (hγ : γ ∈ algClosure K) (h : IsConjRoot F γ β) : IsConjRoot H γ β := by
  classical
  have hγK : IsIntegral K γ := hγ
  have hγH : IsIntegral H γ := isIntegral_of_le hKH hγK
  have hcomp : (algebraMap H Ω).comp (Subfield.inclusion hKH) = algebraMap K Ω :=
    RingHom.ext fun _ => rfl
  set g := minpoly H γ with hg
  set G := g.map (algebraMap H Ω) with hG
  -- The roots of `G` are in `K̃`.
  have hroots : ∀ r ∈ G.roots, r ∈ algClosure K := by
    intro r hr
    have hr0 : aeval r g = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (mem_roots'.mp hr).2
    have hdvd : g ∣ (minpoly K γ).map (Subfield.inclusion hKH) := by
      refine minpoly.dvd H γ ?_
      rw [aeval_def, eval₂_map, hcomp, ← aeval_def]
      exact minpoly.aeval K γ
    obtain ⟨q, hq⟩ := hdvd
    have h1 : aeval r ((minpoly K γ).map (Subfield.inclusion hKH)) = 0 := by
      rw [hq, map_mul, hr0, zero_mul]
    have h2 : aeval r (minpoly K γ) = 0 := by
      rw [aeval_def, eval₂_map, hcomp, ← aeval_def] at h1
      exact h1
    show IsIntegral K r
    exact (isAlgebraic_iff_isIntegral.mp ⟨minpoly K γ, minpoly.ne_zero hγK, h2⟩)
  -- So the coefficients of `G` are in `K̃`.
  have hGK : G ∈ lifts (algClosure K).subtype := by
    have hmon : G.Monic := (minpoly.monic hγH).map _
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon IsAlgClosed.card_roots_eq_natDegree,
      lifts_iff_liftsRing]
    refine Subring.multiset_prod_mem _ _ fun q hq => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
    refine Subring.sub_mem _ ?_ ?_ <;> rw [← lifts_iff_liftsRing]
    · exact X_mem_lifts _
    · exact C_mem_lifts _ (⟨r, hroots r hr⟩ : algClosure K)
  -- So `G` is a polynomial over `F`.
  have hGF : G ∈ lifts (algebraMap F Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [lifts_iff_coeff_lifts] at hGK
    obtain ⟨x, hx⟩ := hGK i
    refine hMF _ (Subfield.mem_inf.mpr ⟨?_, ?_⟩)
    · rw [← hx]
      exact x.2
    · rw [hG, coeff_map]
      exact (g.coeff i).2
  obtain ⟨g', hg'⟩ := (mem_lifts G).mp hGF
  have hg'γ : aeval γ g' = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hg', hG, ← eval₂_eq_eval_map, ← aeval_def]
    exact minpoly.aeval H γ
  obtain ⟨q, hq⟩ := minpoly.dvd F γ hg'γ
  have hβ : aeval β g' = 0 := by
    rw [hq, map_mul, h.aeval_eq_zero, zero_mul]
  refine isConjRoot_of_aeval_eq_zero hγH ?_
  rw [aeval_def, eval₂_eq_eval_map, ← hG, ← hg', ← eval₂_eq_eval_map, ← aeval_def]
  exact hβ

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

/-- **The invariants of the closure.** Volume 9, Proposition 7.2.11 (Proposition 6.8.8), of the handbook, a form of the theorem of Ax, Sen and Tate in characteristic `p`. Let `Ω` be an algebraically closed valued field of characteristic `p` with values in `ℝ≥0` and a valuation that is not trivial. Let `K ≤ H` be subfields of `Ω`, where `H` is henselian (`IsHenselianIn`). Let `K̃` be the algebraic closure of `K` in `Ω`, and assume that `H` is in the closure of `K̃`. Then `H` is in the closure of the perfect closure `rootSet (K̃ ∩ H) p` of `K̃ ∩ H`. -/
theorem subset_closure_rootSet {K H : Subfield Ω} (hKH : K ≤ H) (hH : IsHenselianIn H)
    (hHC : (H : Set Ω) ⊆ closure (algClosure K : Set Ω)) :
    (H : Set Ω) ⊆ closure (rootSet (algClosure K ⊓ H) p) := by
  classical
  intro u hu
  set M : Subfield Ω := algClosure K ⊓ H with hM
  have : CharP M p := (algebraMap M Ω).charP (algebraMap M Ω).injective p
  set F := perfectClosure M Ω with hF
  have hMF : ∀ x ∈ M, x ∈ (algebraMap F Ω).range := fun x hx =>
    ⟨⟨x, F.algebraMap_mem ⟨x, hx⟩⟩, rfl⟩
  have hFroot : ∀ a : F, (a : Ω) ∈ rootSet M p := by
    intro a
    obtain ⟨n, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).mp a.2
    refine ⟨n, ?_⟩
    rw [← hy]
    exact y.2
  have hFK : ∀ a : F, (a : Ω) ∈ algClosure K := by
    intro a
    obtain ⟨n, hn⟩ := hFroot a
    have h0 : IsIntegral K ((a : Ω) ^ p ^ n) := (Subfield.mem_inf.mp hn).1
    have h1 : IsAlgebraic K ((a : Ω) ^ p ^ n) := isAlgebraic_iff_isIntegral.mpr h0
    exact isAlgebraic_iff_isIntegral.mp (IsAlgebraic.of_pow (pow_pos hp.out.pos n) h1)
  have hKM : K ≤ M := fun x hx =>
    Subfield.mem_inf.mpr ⟨(isIntegral_algebraMap : IsIntegral K (algebraMap K Ω ⟨x, hx⟩)), hKH hx⟩
  rw [mem_closure_iff_valuation]
  intro ε hε
  obtain ⟨α, hαK, hα⟩ := mem_closure_iff_valuation.mp (hHC hu) (ε / 2) (half_pos hε)
  have hαK' : IsIntegral K α := hαK
  have hαF : IsIntegral F α :=
    IsIntegral.map_of_comp_eq ((algebraMap M F).comp (Subfield.inclusion hKM)) (RingHom.id Ω)
      (RingHom.ext fun _ => rfl) hαK'
  set δ := Valued.v (u - α) with hδ
  -- The conjugates of `α` over `F` are near `α`.
  have hconj : ∀ β : Ω, IsConjRoot F α β → Valued.v (β - α) ≤ δ := by
    intro β hβ
    have h1 : IsConjRoot H α β := isConjRoot_of_isConjRoot hKH hMF hαK hβ
    have h2 : IsConjRoot H (α - u) (β - u) := h1.sub_algebraMap ⟨u, hu⟩
    have hi : IsIntegral H (α - u) :=
      (isIntegral_of_le hKH hαK').sub (isIntegral_algebraMap (x := (⟨u, hu⟩ : H)))
    have h3 : Valued.v (β - u) = Valued.v (α - u) := hH _ _ hi h2
    calc Valued.v (β - α) = Valued.v ((β - u) + (u - α)) := by rw [sub_add_sub_cancel]
      _ ≤ max (Valued.v (β - u)) (Valued.v (u - α)) := Valuation.map_add _ _ _
      _ = δ := by rw [h3, Valuation.map_sub_swap, max_self]
  -- Conjugate elements of `F(α)` have the same value.
  have hval : ∀ γ ∈ IntermediateField.adjoin F {α}, ∀ β : Ω, IsConjRoot F γ β →
      Valued.v β = Valued.v γ := by
    intro γ hγ β hβ
    have hγK : γ ∈ algClosure K := by
      have hle : (IntermediateField.adjoin F {α}).toSubfield ≤ algClosure K := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro x (⟨a, rfl⟩ | hx)
        · exact hFK a
        · rw [Set.mem_singleton_iff.mp hx]
          exact hαK
      exact hle hγ
    exact hH _ _ (isIntegral_of_le hKH hγK) (isConjRoot_of_isConjRoot hKH hMF hγK hβ)
  obtain ⟨a, ha⟩ := exists_valuation_sub_le_two_mul p hαF hconj hval
  refine ⟨(a : Ω), hFroot a, ?_⟩
  have hδε : 2 * δ < ε := by
    have := mul_lt_mul_of_pos_left hα (zero_lt_two : (0 : ℝ≥0) < 2)
    rwa [mul_div_cancel₀ ε two_ne_zero] at this
  have ha' : Valued.v (α - (a : Ω)) ≤ 2 * δ := ha
  calc Valued.v (u - a) = Valued.v ((u - α) + (α - (a : Ω))) := by rw [sub_add_sub_cancel]
    _ ≤ max (Valued.v (u - α)) (Valued.v (α - (a : Ω))) := Valuation.map_add _ _ _
    _ < ε := max_lt (lt_of_le_of_lt (le_mul_of_one_le_left zero_le one_le_two) hδε)
        (ha'.trans_lt hδε)

end Closure

end T3AxSenTate

end Singularity
