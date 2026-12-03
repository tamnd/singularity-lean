/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.Delta
import Mathlib.RingTheory.LocalRing.Length

/-!
# The multiplicity of the strict transform of a curve, and the contacts of the components

Handbook: Volume 4, Section 3.1 (Embedded resolution and history).

This file proves Volume 4, Lemma 3.1.7, part 4 of the handbook, in a length form, and the algebraic steps of the proof of Theorem 3.1.8, part 2.

Lemma 3.1.7, part 4 says that each point `Q` of the strict transform `C'` over `P` has multiplicity at most `m`. The proof in the handbook works in the local ring `A = 𝒪_{S',Q}`. The ring `A/(u)` is the local ring of the exceptional curve `E` at `Q`, a discrete valuation ring. Let `f'` be the local equation of `C'` at `Q`, with `f' ∈ 𝔪_Q^μ`. The image of `f'` in `A/(u)` lies in the `μ`-th power of its maximal ideal, so `μ ≤ ℓ(A/(u, f'))`. By part 3, the sum of these lengths over all points `Q` is `ℓ(O'/uO') = m`.

The proof of Theorem 3.1.8, part 2, measures the contact of two components with local equations `a`, `b` at a point `Q` by `ℓ_Q = ℓ(𝒪_Q/(a, b))`. The algebra of Steps 3 and 4 is: `ℓ_Q = 1` if and only if `(a, b)` is the maximal ideal, the contact goes down by `1` under the blowup, and the two counts `τ` and the number of triple points reach `0` after finitely many blowups.

## Main results

* `Singularity.length_quotient_sup_eq_length_quotient_map`: for ideals `I`, `J` of `A`, the length of `A/(I + J)` over `A` is the length of `(A/I)/J(A/I)` over `A/I`.
* `Singularity.le_length_quotient_span_of_mem_pow`: in a discrete valuation ring `D`, if `g ∈ 𝔪^μ`, then `μ ≤ ℓ(D/(g))`.
* `Singularity.blowupCurve_mult_le_length`: let `A` be a local ring and let `u ∈ A` with `A/(u)` a discrete valuation ring. If `g ∈ 𝔪_A^μ`, then `μ ≤ ℓ(A/(u, g))`. This is the local step of the proof of part 4.
* `Singularity.blowupCurve_multiplicity_le`: Lemma 3.1.7, part 4, in a length form. Let `ℓ(O'/uO') = m` over `R`, let `O'/uO' ≅ ∏_Q A_Q/(u, g_Q)` for local rings `A_Q` over `R` with the same residue field, let `A_Q/(u)` be a discrete valuation ring and let `g_Q ∈ 𝔪_Q^(μ_Q)`. Then `μ_Q ≤ m` for each `Q`.
* `Singularity.length_quotient_eq_one_iff_eq_maximalIdeal`: in a local ring, `ℓ(A/I) = 1` if and only if `I = 𝔪`. With `I = (a, b)`, this is the claim of Step 3 that `ℓ_Q = 1` if and only if `a, b` is a regular system of parameters.
* `Singularity.length_quotient_span_mul_irreducible`: in a discrete valuation ring with uniformizer `ϖ`, `ℓ(D/(ϖ x)) = ℓ(D/(x)) + 1`.
* `Singularity.blowupCurve_contact_succ`: let `B/(t)` be a discrete valuation ring, and let the image of `w` be a uniformizer. Then `ℓ(B/(t, w b')) = ℓ(B/(t, b')) + 1`. With `w = u`, `b = u b'`, this is the drop of the contact from `ℓ_Q` to `ℓ_Q - 1` in Step 3.
* `Singularity.exists_iterate_snc`: the count of Steps 3 and 4. If a blowup `b₃` lowers `τ` while `τ > 0`, and a blowup `b₄` keeps `τ = 0` and lowers the number `t` of triple points while `t > 0`, then at most `τ` steps of the first kind and then at most `t` steps of the second kind make both counts `0`.

## What is not proved

The scheme statements are not proved. In part 4 of Lemma 3.1.7, the decomposition `O'/uO' ≅ ∏_Q 𝒪_{S',Q}/(u, f')` over the points `Q` of `C'` over `P`, the fact that `𝒪_{S',Q}/(u)` is a discrete valuation ring and the length `ℓ(O'/uO') = m` (proved in `Singularity/Surface/Embedded/Length.lean` from the chart facts) are hypotheses. In part 2 of Theorem 3.1.8, the identification `B/(t) ≅ R/(v)` of Step 3, the fact that `b ∈ (v) + 𝔪^2` when `ℓ_Q ≥ 2`, the behaviour of the other pairs of components and the facts that each blowup lowers `τ` or the number of triple points are hypotheses. The conclusion that the reduced total transform has simple normal crossings in the sense of Definition 3.1.2 is not proved.

## References

* [Har] R. Hartshorne, Algebraic Geometry, Section V.3.
-/

namespace Singularity

open IsLocalRing Finset
open scoped Pointwise

section Quotient

variable {A : Type*} [CommRing A]

/-- Let `I`, `J` be ideals of `A`. Then the length of `A/(I + J)` over `A` is the length of `(A/I)/J(A/I)` over `A/I`. With `I = (u)` and `J = (f')`, this is `ℓ(A/(u, f')) = ℓ_{A/(u)}((A/(u))/(f'))` (Volume 4, Lemma 3.1.7, part 4 of the handbook). -/
theorem length_quotient_sup_eq_length_quotient_map (I J : Ideal A) :
    Module.length A (A ⧸ (I ⊔ J)) =
      Module.length (A ⧸ I) ((A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) := by
  have hs : Function.Surjective (algebraMap A (A ⧸ I)) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.mk_surjective
  rw [← Module.length_eq_of_surjective (S := A) hs]
  exact ((DoubleQuot.quotQuotEquivQuotSupₐ A I J).toLinearEquiv.length_eq).symm

/-- Let `A` be a local ring and let `I` be an ideal of `A`. Then `ℓ(A/I) = 1` if and only if `I` is the maximal ideal. For `I = (a, b)` in a regular local ring of dimension `2`, this says that `ℓ(A/(a, b)) = 1` if and only if `a, b` is a regular system of parameters (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem length_quotient_eq_one_iff_eq_maximalIdeal [IsLocalRing A] (I : Ideal A) :
    Module.length A (A ⧸ I) = 1 ↔ I = maximalIdeal A := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def,
    IsLocalRing.isMaximal_iff]

end Quotient

section DVR

variable {D : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]

/-- Let `D` be a discrete valuation ring and let `g ∈ 𝔪^μ`. Then `μ ≤ ℓ(D/(g))`. The order of `g` is at least `μ` (Volume 4, Lemma 3.1.7, part 4 of the handbook). -/
theorem le_length_quotient_span_of_mem_pow {g : D} {μ : ℕ} (hg : g ∈ maximalIdeal D ^ μ) :
    (μ : ℕ∞) ≤ Module.length D (D ⧸ Ideal.span {g}) := by
  have hle : Ideal.span {g} ≤ maximalIdeal D ^ μ := (Ideal.span_singleton_le_iff_mem _).mpr hg
  rw [← IsDiscreteValuationRing.length_quotient_pow_maximalIdeal D μ]
  exact Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

/-- Let `D` be a discrete valuation ring with uniformizer `ϖ`. Then `ℓ(D/(ϖ x)) = ℓ(D/(x)) + 1`. The order of `ϖ x` is the order of `x` plus `1` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
theorem length_quotient_span_mul_irreducible {ϖ : D} (hϖ : Irreducible ϖ) (x : D) :
    Module.length D (D ⧸ Ideal.span {ϖ * x}) = Module.length D (D ⧸ Ideal.span {x}) + 1 := by
  have hreg : IsSMulRegular D ϖ := IsSMulRegular.of_ne_zero hϖ.ne_zero
  have h1 : Ideal.span {ϖ * x} = ϖ • Ideal.span {x} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.smul_eq_mul,
      Submodule.ideal_span_singleton_smul]
  have h2 : ϖ • (⊤ : Submodule D D) = maximalIdeal D := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top,
      hϖ.maximalIdeal_eq]
  have h3 : Module.length D (D ⧸ maximalIdeal D) = 1 := by
    have := IsDiscreteValuationRing.length_quotient_pow_maximalIdeal D 1
    rw [pow_one, Nat.cast_one] at this
    exact this
  rw [h1, length_quotient_smul_eq_add_left _ ϖ hreg, h2, h3]

end DVR

section Local

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- **The local step of Lemma 3.1.7, part 4** (Volume 4 of the handbook). Let `A` be a local ring, and let `u ∈ A` be such that `A/(u)` is a discrete valuation ring. Let `g ∈ 𝔪_A^μ`. Then `μ ≤ ℓ(A/(u, g))`. In the handbook `A = 𝒪_{S',Q}`, `A/(u)` is the local ring of the exceptional curve at `Q`, `g = f'` and `μ` is the multiplicity of `C'` at `Q`. -/
theorem blowupCurve_mult_le_length {u : A} [IsDomain (A ⧸ Ideal.span {u})]
    [IsDiscreteValuationRing (A ⧸ Ideal.span {u})] {g : A} {μ : ℕ}
    (hg : g ∈ maximalIdeal A ^ μ) :
    (μ : ℕ∞) ≤ Module.length A (A ⧸ (Ideal.span {u} ⊔ Ideal.span {g})) := by
  rw [length_quotient_sup_eq_length_quotient_map, Ideal.map_span, Set.image_singleton]
  apply le_length_quotient_span_of_mem_pow
  rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {u}))
    Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hg

end Local

section Multiplicity

/-- **Lemma 3.1.7, part 4, in a length form** (Volume 4 of the handbook). Let `R` be a local ring and let `O'` be an `R`-module with `ℓ(O'/uO') = m`. Let `A Q` be local rings over `R` for the points `Q` of a finite set, with the same residue field as `R`. Let `O'/uO' ≅ ∏_Q A Q/(u, g Q)`, let each `A Q/(u)` be a discrete valuation ring and let `g Q ∈ 𝔪_Q^(μ Q)`. Then `μ Q ≤ m` for each `Q`. In the handbook `O'` is the ring of the chart, `A Q = 𝒪_{S',Q}`, `g Q = f'` and `μ Q` is the multiplicity of the strict transform `C'` at `Q`. -/
theorem blowupCurve_multiplicity_le {R : Type*} [CommRing R] [IsLocalRing R]
    {O' : Type*} [AddCommGroup O'] [Module R O'] {u : R} {m : ℕ}
    (hM : Module.length R (O' ⧸ (u • (⊤ : Submodule R O'))) = m)
    {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ Q, CommRing (A Q)] [∀ Q, IsLocalRing (A Q)]
    [∀ Q, Algebra R (A Q)] [∀ Q, IsLocalHom (algebraMap R (A Q))]
    (hκ : ∀ Q, Module.length (ResidueField R) (ResidueField (A Q)) = 1)
    [∀ Q, IsDomain (A Q ⧸ Ideal.span {algebraMap R (A Q) u})]
    [∀ Q, IsDiscreteValuationRing (A Q ⧸ Ideal.span {algebraMap R (A Q) u})]
    (g : ∀ Q, A Q)
    (e : (O' ⧸ (u • (⊤ : Submodule R O'))) ≃ₗ[R]
      Π Q, A Q ⧸ (Ideal.span {algebraMap R (A Q) u} ⊔ Ideal.span {g Q}))
    (μ : ι → ℕ) (hμ : ∀ Q, g Q ∈ maximalIdeal (A Q) ^ μ Q) (Q : ι) : μ Q ≤ m := by
  have h1 := blowupCurve_mult_le_length (u := algebraMap R (A Q) u) (hμ Q)
  have h2 : Module.length R (A Q ⧸ (Ideal.span {algebraMap R (A Q) u} ⊔ Ideal.span {g Q})) =
      Module.length (A Q) (A Q ⧸ (Ideal.span {algebraMap R (A Q) u} ⊔ Ideal.span {g Q})) := by
    rw [IsLocalRing.length_restrictScalars R (A Q), hκ Q, mul_one]
  have h3 : Module.length R (A Q ⧸ (Ideal.span {algebraMap R (A Q) u} ⊔ Ideal.span {g Q})) ≤
      ∑ Q', Module.length R
        (A Q' ⧸ (Ideal.span {algebraMap R (A Q') u} ⊔ Ideal.span {g Q'})) :=
    Finset.single_le_sum (f := fun Q' => Module.length R
        (A Q' ⧸ (Ideal.span {algebraMap R (A Q') u} ⊔ Ideal.span {g Q'})))
      (fun _ _ => zero_le) (Finset.mem_univ Q)
  have h4 : ∑ Q', Module.length R
        (A Q' ⧸ (Ideal.span {algebraMap R (A Q') u} ⊔ Ideal.span {g Q'})) = m := by
    rw [← Module.length_pi_of_fintype R, ← e.length_eq, hM]
  have h5 : (μ Q : ℕ∞) ≤ m := by
    rw [← h4]
    exact h1.trans (h2.symm.le.trans h3)
  exact_mod_cast h5

end Multiplicity

section Contact

variable {B : Type*} [CommRing B]

/-- **The contact goes down by `1`** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). Let `B/(t)` be a discrete valuation ring, and let the image of `w` in `B/(t)` be a uniformizer. Then `ℓ(B/(t, w b')) = ℓ(B/(t, b')) + 1`. In the handbook `w = u`, `b = u b'` and `B/(t) ≅ R/(v)` has uniformizer `u`, so the new contact `ℓ(B/(t, b/u))` is `ℓ_Q - 1`. -/
theorem blowupCurve_contact_succ {t w : B} [IsDomain (B ⧸ Ideal.span {t})]
    [IsDiscreteValuationRing (B ⧸ Ideal.span {t})]
    (hw : Irreducible (Ideal.Quotient.mk (Ideal.span {t}) w)) (b' : B) :
    Module.length B (B ⧸ (Ideal.span {t} ⊔ Ideal.span {w * b'})) =
      Module.length B (B ⧸ (Ideal.span {t} ⊔ Ideal.span {b'})) + 1 := by
  rw [length_quotient_sup_eq_length_quotient_map, length_quotient_sup_eq_length_quotient_map,
    Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_mul]
  exact length_quotient_span_mul_irreducible hw _

end Contact

section Count

/-- **The count of Steps 3 and 4 of the proof of Theorem 3.1.8, part 2** (Volume 4 of the handbook). Let `b₃` be a step that lowers `τ` while `τ > 0`. Let `b₄` be a step that keeps `τ = 0` and lowers the number `t` of triple points while `t > 0`. Then after at most `τ s` steps `b₃` the count `τ` is `0`, and after at most `t` further steps `b₄` both counts are `0`. -/
theorem exists_iterate_snc {S : Type*} (τ t : S → ℕ) (b₃ b₄ : S → S)
    (h₃ : ∀ s, 0 < τ s → τ (b₃ s) < τ s)
    (h₄ : ∀ s, τ s = 0 → 0 < t s → τ (b₄ s) = 0 ∧ t (b₄ s) < t s) (s : S) :
    ∃ n ≤ τ s, τ (b₃^[n] s) = 0 ∧
      ∃ n' ≤ t (b₃^[n] s), τ (b₄^[n'] (b₃^[n] s)) = 0 ∧ t (b₄^[n'] (b₃^[n] s)) = 0 := by
  have key : ∀ N, ∀ s', τ s' = 0 → t s' = N →
      ∃ n' ≤ N, τ (b₄^[n'] s') = 0 ∧ t (b₄^[n'] s') = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro s' hτ ht
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
        · rw [Function.iterate_zero_apply]
          exact hτ
        · rw [Function.iterate_zero_apply, ht, h0]
      · have htpos : 0 < t s' := by
          rw [ht]
          exact hpos
        obtain ⟨h1, h2⟩ := h₄ s' hτ htpos
        have hlt : t (b₄ s') < N := by
          rw [← ht]
          exact h2
        obtain ⟨n', hn', hz1, hz2⟩ := ih (t (b₄ s')) hlt (b₄ s') h1 rfl
        refine ⟨n' + 1, by omega, ?_, ?_⟩
        · rw [Function.iterate_succ_apply]
          exact hz1
        · rw [Function.iterate_succ_apply]
          exact hz2
  obtain ⟨n, hn, hz⟩ := exists_iterate_eq_zero_le τ b₃ h₃ s
  exact ⟨n, hn, hz, key _ _ hz rfl⟩

end Count

end Singularity
