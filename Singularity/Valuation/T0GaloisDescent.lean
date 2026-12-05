/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The Galois descent: the elementary lemmas

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It formalizes some elementary results of Section 14.13 of the handbook, "The Galois descent". This section studies the Galois half of the smallest open form of the kernel G (`Singularity.LocalUniformizationOfAlgClosedFour`). The kernel G is open. This file does not prove it, and it does not prove a layer of it.

## Setting

The field `F₂` is the function field over `k₂`, and `F` and `k₂` are subfields of `F₂`. The valuation ring `O` of `F₂` is the valuation ring of `ν₂`, and `O ∩ F` is the valuation ring of `ν`. An element of the Galois group `H` is an automorphism `σ` of `F₂` that fixes `F` and maps `k₂` into `k₂`. It is in the decomposition group `H_{ν₂}` if `σ(O) = O`, that is, `σ b ∈ O ↔ b ∈ O` for each `b`. We write `x ∈ 𝔪_O` as `O.valuation x < 1`.

## Main results

* Definition 14.13.2 and Proposition 14.13.3, step 1 of the proof.
  * `decField F k₂ O hk`: the decomposition field `k_dec`, the subfield of the `c ∈ k₂` with an `a ∈ F ∩ O` such that `c - a ∈ 𝔪_O`. `inf_le_decField` and `decField_le` give `F ∩ k₂ ⊆ k_dec ⊆ k₂`.
  * `fix_of_mem_decField`: each `σ ∈ H_{ν₂}` fixes `k_dec`, so `H_{ν₂} ⊆ Gal(k₂/k_dec)`.
* Lemma 14.13.4, part 4 (the conjugate centers are distinct under condition (C)).
  * `fix_of_residueInBase`: let `x₂` be a prime ideal of a subring `A₂ ⊇ k₂` with `σ(A₂) ⊆ A₂` and `σ(x₂) ⊆ x₂`. If the residue of `c ∈ k₂` in `κ(x₂)` is the residue of an element `b / s` with `b, s ∈ A₂ ∩ F` and `s ∉ x₂`, then `σ c = c`.
  * `mem_decomposition_of_center_stable` and `center_ne_of_not_mem_decomposition`: under (C), if `σ(x₂) ⊆ x₂`, then `σ ∈ H_{ν₂}`. So `σ(x₂) ≠ x₂` for each `σ ∈ H \ H_{ν₂}`. This uses the inclusion `Gal(k₂/k_dec) ⊆ H_{ν₂}` of Proposition 14.13.3, part 1, as the hypothesis `hdec`.
* Lemma 14.5.15 for ideals (the lemma of Speiser for ideals). Let `K/k` be a finite Galois extension and let `A` be a commutative `k`-algebra. `galAct σ` is the action of `σ ∈ Gal(K/k)` on `A ⊗[k] K` through the second factor.
  * `ideal_eq_map_comap`: an ideal `J` of `A ⊗[k] K` that is stable under `Gal(K/k)` is extended from the ideal `J ∩ A` of `A`.
* Lemma 14.13.5 (charts along a valuation), parts 1, 2 and 4, for a subring `R` of a field `K` and a valuation `v` of `K`.
  * `centerLocalization v C`: the fractions `a / s` with `a, s ∈ C` and `v s = 1`. If `C ⊆ 𝒪_v`, this is the local ring of `C` at the center of `v`.
  * `centerLocalization_eq_of_le`: part 2.
  * `chart R I f`: the chart `R[I/f]`, the subring of `K` that `R` and the `g / f` with `g ∈ I` generate. `IsMinimal v I f` says that `f ∈ I` and `v g ≤ v f` for each `g ∈ I`, that is, `f` is `v`-minimal in `I` in the additive notation of the handbook.
  * `exists_isMinimal` and `chart_le_integer`: part 1.
  * `isMinimal_mul`, `isMinimal_prod`, `chart_mul` and `chart_prod`: part 4.

## What is not formalized

Proposition 14.13.3, part 1, the inclusion `Gal(k₂/k_dec) ⊆ H_{ν₂}`, needs the fundamental inequality, and it is not in this file. So `center_ne_of_not_mem_decomposition` takes it as a hypothesis. Condition (C) says that the image of `k_dec` in `κ(x₂)` lies in the image of `κ(x)`. Here it is stated for each element `c` of `k_dec` with representatives `b, s ∈ A₂ ∩ F` (`ResidueInBase`). In the handbook `A ⊆ A₂ ∩ F`, so (C) implies this form. Lemma 14.13.5, parts 3 and 5, are not in this file. Theorem 14.13.6 is not in this file. Its proof also needs the isomorphism `A ⊗_k k₂ ≅ A[k₂]` (Proposition 14.10.4, part 3), the transfer of the lemma of Speiser from `A ⊗_k k₂` to `A[k₂]`, and the flatness of `B_y → B[k₂]_{y₂}`. The flat descent of regularity is `Singularity.Algebra.isRegularLocalRing_of_flat`.

## References

* Volume 9, Section 14.13 of the handbook (Definition 14.13.2, Proposition 14.13.3, Lemma 14.13.4 and Lemma 14.13.5), and Section 14.5 (Lemma 14.5.15).
-/

namespace Singularity.T0GaloisDescent

/-! ### Definition 14.13.2 and Proposition 14.13.3, step 1 -/

section Decomposition

variable {F₂ : Type*} [Field F₂]

/-- An element `x` of `F₂` is in the maximal ideal of `O` if and only if `x ∈ O` and `x = 0` or `x⁻¹ ∉ O`. -/
theorem valuation_lt_one_iff_inv (O : ValuationSubring F₂) (x : F₂) :
    O.valuation x < 1 ↔ x ∈ O ∧ (x = 0 ∨ x⁻¹ ∉ O) := by
  constructor
  · intro h
    refine ⟨(O.valuation_le_one_iff x).1 h.le, ?_⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr fun hinv => ?_
      have h1 : O.valuation x * O.valuation x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx, map_one]
      have h2 : O.valuation x * O.valuation x⁻¹ ≤ O.valuation x :=
        mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hinv)
      rw [h1] at h2
      exact lt_irrefl _ (lt_of_le_of_lt h2 h)
  · rintro ⟨hx, h0 | hinv⟩
    · rw [h0, map_zero]
      exact zero_lt_one
    · refine lt_of_le_of_ne ((O.valuation_le_one_iff x).2 hx) fun h1 => hinv ?_
      rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]

/-- An automorphism `σ` of `F₂` with `σ(O) = O` maps the maximal ideal of `O` into itself. -/
theorem valuation_lt_one_map (O : ValuationSubring F₂) (σ : F₂ ≃+* F₂)
    (hσO : ∀ b, σ b ∈ O ↔ b ∈ O) {x : F₂} (hx : O.valuation x < 1) :
    O.valuation (σ x) < 1 := by
  rw [valuation_lt_one_iff_inv] at hx ⊢
  obtain ⟨hxO, h0 | hinv⟩ := hx
  · exact ⟨(hσO x).2 hxO, Or.inl (by rw [h0, map_zero])⟩
  · exact ⟨(hσO x).2 hxO, Or.inr fun h => hinv ((hσO _).1 (by rwa [map_inv₀]))⟩

/-- If a subfield `k₂` lies in `O`, then `k₂ ∩ 𝔪_O = 0`. -/
theorem eq_zero_of_valuation_lt_one (O : ValuationSubring F₂) (k₂ : Subfield F₂)
    (hk : ∀ c ∈ k₂, c ∈ O) {c : F₂} (hc : c ∈ k₂) (hlt : O.valuation c < 1) : c = 0 := by
  rcases ((valuation_lt_one_iff_inv O c).1 hlt).2 with h | h
  · exact h
  · exact absurd (hk _ (k₂.inv_mem hc)) h

/-- A nonzero element of a subfield `k₂ ⊆ O` has the value `1`. -/
theorem valuation_eq_one_of_mem (O : ValuationSubring F₂) (k₂ : Subfield F₂)
    (hk : ∀ c ∈ k₂, c ∈ O) {c : F₂} (hc : c ∈ k₂) (hc0 : c ≠ 0) : O.valuation c = 1 :=
  le_antisymm ((O.valuation_le_one_iff c).2 (hk c hc)) (not_lt.1 fun h =>
    hc0 (eq_zero_of_valuation_lt_one O k₂ hk hc h))

/-- **Definition 14.13.2 (the decomposition field).** The field `k_dec` of the `c ∈ k₂` for which there is an `a ∈ F ∩ O` with `c - a ∈ 𝔪_O`. These are the `c ∈ k₂` whose residues lie in the residue field of `ν`. -/
def decField (F k₂ : Subfield F₂) (O : ValuationSubring F₂) (hk : ∀ c ∈ k₂, c ∈ O) :
    Subfield F₂ where
  carrier := {c | c ∈ k₂ ∧ ∃ a ∈ F, a ∈ O ∧ O.valuation (c - a) < 1}
  zero_mem' := ⟨k₂.zero_mem, 0, F.zero_mem, O.zero_mem, by simp⟩
  one_mem' := ⟨k₂.one_mem, 1, F.one_mem, O.one_mem, by simp⟩
  add_mem' := by
    rintro c d ⟨hc, a, haF, haO, ha⟩ ⟨hd, b, hbF, hbO, hb⟩
    refine ⟨k₂.add_mem hc hd, a + b, F.add_mem haF hbF, add_mem haO hbO, ?_⟩
    have h : c + d - (a + b) = (c - a) + (d - b) := by ring
    rw [h]
    exact lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ha hb)
  neg_mem' := by
    rintro c ⟨hc, a, haF, haO, ha⟩
    refine ⟨k₂.neg_mem hc, -a, F.neg_mem haF, neg_mem haO, ?_⟩
    have h : -c - -a = -(c - a) := by ring
    rwa [h, Valuation.map_neg]
  mul_mem' := by
    rintro c d ⟨hc, a, haF, haO, ha⟩ ⟨hd, b, hbF, hbO, hb⟩
    refine ⟨k₂.mul_mem hc hd, a * b, F.mul_mem haF hbF, mul_mem haO hbO, ?_⟩
    have h : c * d - a * b = c * (d - b) + b * (c - a) := by ring
    rw [h]
    refine lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff c).2 (hk c hc))) hb
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff b).2 hbO)) ha
  inv_mem' := by
    rintro c ⟨hc, a, haF, haO, ha⟩
    by_cases hc0 : c = 0
    · rw [hc0, inv_zero]
      exact ⟨k₂.zero_mem, 0, F.zero_mem, O.zero_mem, by simp⟩
    have hvc : O.valuation c = 1 := valuation_eq_one_of_mem O k₂ hk hc hc0
    have hva : O.valuation a = 1 := by
      have h : a = c - (c - a) := by ring
      rw [h, Valuation.map_sub_eq_of_lt_left _ (by rw [hvc]; exact ha), hvc]
    have ha0 : a ≠ 0 := fun h => by rw [h, map_zero] at hva; exact zero_ne_one hva
    refine ⟨k₂.inv_mem hc, a⁻¹, F.inv_mem haF, ?_, ?_⟩
    · rw [← O.valuation_le_one_iff, map_inv₀, hva, inv_one]
    · have h : c⁻¹ - a⁻¹ = (a - c) * (c⁻¹ * a⁻¹) := by
        field_simp
      rw [h, map_mul, map_mul, map_inv₀, map_inv₀, hvc, hva, inv_one, mul_one, mul_one,
        Valuation.map_sub_swap]
      exact ha

theorem mem_decField {F k₂ : Subfield F₂} {O : ValuationSubring F₂} {hk : ∀ c ∈ k₂, c ∈ O}
    {c : F₂} : c ∈ decField F k₂ O hk ↔ c ∈ k₂ ∧ ∃ a ∈ F, a ∈ O ∧ O.valuation (c - a) < 1 :=
  Iff.rfl

/-- `k_dec ⊆ k₂`. -/
theorem decField_le (F k₂ : Subfield F₂) (O : ValuationSubring F₂) (hk : ∀ c ∈ k₂, c ∈ O) :
    decField F k₂ O hk ≤ k₂ := fun _ hc => hc.1

/-- `F ∩ k₂ ⊆ k_dec`. In the handbook `F ∩ k₂ = k`, so `k ⊆ k_dec`. -/
theorem inf_le_decField (F k₂ : Subfield F₂) (O : ValuationSubring F₂) (hk : ∀ c ∈ k₂, c ∈ O) :
    F ⊓ k₂ ≤ decField F k₂ O hk := fun c hc =>
  ⟨hc.2, c, hc.1, hk c hc.2, by simp⟩

/-- **Proposition 14.13.3, step 1 of the proof.** Let `σ` be an automorphism of `F₂` that fixes `F`, maps `k₂` into `k₂`, and satisfies `σ(O) = O`. Then `σ` fixes each element of the decomposition field `k_dec`. So `H_{ν₂} ⊆ Gal(k₂/k_dec)`. -/
theorem fix_of_mem_decField (F k₂ : Subfield F₂) (O : ValuationSubring F₂)
    (hk : ∀ c ∈ k₂, c ∈ O) (σ : F₂ ≃+* F₂) (hσF : ∀ c ∈ F, σ c = c)
    (hσk : ∀ c ∈ k₂, σ c ∈ k₂) (hσO : ∀ b, σ b ∈ O ↔ b ∈ O) {c : F₂}
    (hc : c ∈ decField F k₂ O hk) : σ c = c := by
  obtain ⟨hck, a, haF, -, ha⟩ := hc
  have h1 : O.valuation (σ c - a) < 1 := by
    have h := valuation_lt_one_map O σ hσO ha
    rwa [map_sub, hσF a haF] at h
  have h2 : O.valuation (σ c - c) < 1 := by
    have h : σ c - c = (σ c - a) - (c - a) := by ring
    rw [h]
    exact lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt h1 ha)
  exact sub_eq_zero.1 (eq_zero_of_valuation_lt_one O k₂ hk (k₂.sub_mem (hσk c hck) hck) h2)

end Decomposition

/-! ### Lemma 14.13.4, part 4 -/

section Centers

variable {F₂ : Type*} [Field F₂]

/-- Condition (C) at one element `c`. Let `x₂` be a prime ideal of a subring `A₂` of `F₂`. The residue of `c` in `κ(x₂)` is the residue of `b / s` with `b, s ∈ A₂ ∩ F` and `s ∉ x₂`, that is, `c s - b ∈ x₂`. -/
def ResidueInBase (F : Subfield F₂) (A₂ : Subring F₂) (x₂ : Ideal A₂) (c : F₂) : Prop :=
  ∃ b ∈ F, ∃ s ∈ F, ∃ (_ : b ∈ A₂) (hs : s ∈ A₂) (h : c * s - b ∈ A₂),
    (⟨s, hs⟩ : A₂) ∉ x₂ ∧ (⟨c * s - b, h⟩ : A₂) ∈ x₂

/-- **Lemma 14.13.4, part 4, the main step.** Let `A₂ ⊇ k₂` be a subring of `F₂` and `x₂` a prime ideal of `A₂`. Let `σ` be an automorphism of `F₂` that fixes `F`, maps `k₂` into `k₂` and `A₂` into `A₂`, and maps `x₂` into `x₂`. If `c ∈ k₂` satisfies condition (C), then `σ c = c`. -/
theorem fix_of_residueInBase (F k₂ : Subfield F₂) (A₂ : Subring F₂) (hk : ∀ c ∈ k₂, c ∈ A₂)
    (x₂ : Ideal A₂) (hx₂ : x₂.IsPrime) (σ : F₂ ≃+* F₂) (hσF : ∀ c ∈ F, σ c = c)
    (hσk : ∀ c ∈ k₂, σ c ∈ k₂) (hσA : ∀ b ∈ A₂, σ b ∈ A₂)
    (hσx : ∀ b (hb : b ∈ A₂), (⟨b, hb⟩ : A₂) ∈ x₂ → (⟨σ b, hσA b hb⟩ : A₂) ∈ x₂)
    {c : F₂} (hc : c ∈ k₂) (hC : ResidueInBase F A₂ x₂ c) : σ c = c := by
  obtain ⟨b, hbF, s, hsF, -, hsA, he, hs, hcs⟩ := hC
  by_contra hne
  have hd : σ c - c ∈ k₂ := k₂.sub_mem (hσk c hc) hc
  have hdA : σ c - c ∈ A₂ := hk _ hd
  have hσe := hσx _ he hcs
  have hmem : (⟨σ c - c, hdA⟩ : A₂) * ⟨s, hsA⟩ ∈ x₂ := by
    have h : (⟨σ c - c, hdA⟩ : A₂) * ⟨s, hsA⟩ =
        ⟨σ (c * s - b), hσA _ he⟩ - ⟨c * s - b, he⟩ := by
      apply Subtype.ext
      show (σ c - c) * s = σ (c * s - b) - (c * s - b)
      rw [map_sub, map_mul, hσF s hsF, hσF b hbF]
      ring
    rw [h]
    exact x₂.sub_mem hσe hcs
  rcases hx₂.mem_or_mem hmem with h | h
  · have hunit : IsUnit (⟨σ c - c, hdA⟩ : A₂) :=
      IsUnit.of_mul_eq_one ⟨(σ c - c)⁻¹, hk _ (k₂.inv_mem hd)⟩
        (Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.2 hne)))
    exact hx₂.ne_top (Ideal.eq_top_of_isUnit_mem _ h hunit)
  · exact hs h

/-- **Lemma 14.13.4, part 4, in the form "a stable center gives the decomposition group".** Let `O ⊇ A₂ ⊇ k₂`, and let `x₂` be a prime ideal of `A₂`. Assume condition (C) for each element of `k_dec`, and assume the inclusion `Gal(k₂/k_dec) ⊆ H_{ν₂}` of Proposition 14.13.3, part 1, as the hypothesis `hdec`. If `σ ∈ H` maps `A₂` into `A₂` and `x₂` into `x₂`, then `σ(O) = O`. -/
theorem mem_decomposition_of_center_stable (F k₂ : Subfield F₂) (O : ValuationSubring F₂)
    (A₂ : Subring F₂) (hkA : ∀ c ∈ k₂, c ∈ A₂) (hAO : ∀ b ∈ A₂, b ∈ O) (x₂ : Ideal A₂)
    (hx₂ : x₂.IsPrime)
    (hdec : ∀ τ : F₂ ≃+* F₂, (∀ c ∈ F, τ c = c) → (∀ c ∈ k₂, τ c ∈ k₂) →
      (∀ c ∈ decField F k₂ O (fun c hc => hAO c (hkA c hc)), τ c = c) → ∀ b, τ b ∈ O ↔ b ∈ O)
    (hC : ∀ c ∈ decField F k₂ O (fun c hc => hAO c (hkA c hc)), ResidueInBase F A₂ x₂ c)
    (σ : F₂ ≃+* F₂) (hσF : ∀ c ∈ F, σ c = c) (hσk : ∀ c ∈ k₂, σ c ∈ k₂)
    (hσA : ∀ b ∈ A₂, σ b ∈ A₂)
    (hσx : ∀ b (hb : b ∈ A₂), (⟨b, hb⟩ : A₂) ∈ x₂ → (⟨σ b, hσA b hb⟩ : A₂) ∈ x₂) :
    ∀ b, σ b ∈ O ↔ b ∈ O :=
  hdec σ hσF hσk fun c hc =>
    fix_of_residueInBase F k₂ A₂ hkA x₂ hx₂ σ hσF hσk hσA hσx (decField_le _ _ _ _ hc) (hC c hc)

/-- **Lemma 14.13.4, part 4.** With the hypotheses of `mem_decomposition_of_center_stable`, if `σ ∉ H_{ν₂}`, then `σ` does not map `x₂` into `x₂`. So `σ(x₂) ≠ x₂`. -/
theorem center_ne_of_not_mem_decomposition (F k₂ : Subfield F₂) (O : ValuationSubring F₂)
    (A₂ : Subring F₂) (hkA : ∀ c ∈ k₂, c ∈ A₂) (hAO : ∀ b ∈ A₂, b ∈ O) (x₂ : Ideal A₂)
    (hx₂ : x₂.IsPrime)
    (hdec : ∀ τ : F₂ ≃+* F₂, (∀ c ∈ F, τ c = c) → (∀ c ∈ k₂, τ c ∈ k₂) →
      (∀ c ∈ decField F k₂ O (fun c hc => hAO c (hkA c hc)), τ c = c) → ∀ b, τ b ∈ O ↔ b ∈ O)
    (hC : ∀ c ∈ decField F k₂ O (fun c hc => hAO c (hkA c hc)), ResidueInBase F A₂ x₂ c)
    (σ : F₂ ≃+* F₂) (hσF : ∀ c ∈ F, σ c = c) (hσk : ∀ c ∈ k₂, σ c ∈ k₂)
    (hσA : ∀ b ∈ A₂, σ b ∈ A₂) (hσO : ¬ ∀ b, σ b ∈ O ↔ b ∈ O) :
    ¬ ∀ b (hb : b ∈ A₂), (⟨b, hb⟩ : A₂) ∈ x₂ → (⟨σ b, hσA b hb⟩ : A₂) ∈ x₂ := fun hσx =>
  hσO (mem_decomposition_of_center_stable F k₂ O A₂ hkA hAO x₂ hx₂ hdec hC σ hσF hσk hσA hσx)

end Centers

/-! ### Lemma 14.5.15 for ideals (the lemma of Speiser) -/

section Speiser

open TensorProduct

variable {k K A : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  [CommRing A] [Algebra k A]

/-- The action of `σ ∈ Gal(K/k)` on `A ⊗[k] K` through the second factor. -/
noncomputable def galAct (σ : K ≃ₐ[k] K) : A ⊗[k] K →ₐ[k] A ⊗[k] K :=
  Algebra.TensorProduct.map (AlgHom.id k A) (σ : K →ₐ[k] K)

omit [FiniteDimensional k K] [IsGalois k K] in
theorem galAct_tmul (σ : K ≃ₐ[k] K) (a : A) (x : K) :
    galAct σ (a ⊗ₜ[k] x) = a ⊗ₜ[k] σ x := by
  simp [galAct]

/-- The sum over `σ ∈ Gal(K/k)` of `σ((1 ⊗ c) (a ⊗ x))` is `(Tr(c x) a) ⊗ 1`. -/
theorem sum_galAct_tmul (c : K) (a : A) (x : K) :
    ∑ σ : K ≃ₐ[k] K, galAct σ ((1 ⊗ₜ[k] c) * (a ⊗ₜ[k] x)) =
      (Algebra.trace k K (c * x) • a) ⊗ₜ[k] (1 : K) := by
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, galAct_tmul]
  rw [← TensorProduct.tmul_sum, ← trace_eq_sum_automorphisms,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- The sum of the conjugates of `(1 ⊗ c) w` is in the image of `A`. -/
theorem exists_sum_galAct_eq (c : K) (w : A ⊗[k] K) :
    ∃ a : A, ∑ σ : K ≃ₐ[k] K, galAct σ ((1 ⊗ₜ[k] c) * w) = a ⊗ₜ[k] (1 : K) := by
  induction w using TensorProduct.inductionOn with
  | tmul a x => exact ⟨_, sum_galAct_tmul c a x⟩
  | add u w hu hw =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hw
    refine ⟨a + b, ?_⟩
    simp only [mul_add, map_add, Finset.sum_add_distrib, ha, hb, TensorProduct.add_tmul]

/-- The reconstruction of `w` from the sums of the conjugates, by the trace dual basis. -/
theorem sum_dualBasis_galAct (w : A ⊗[k] K) :
    ∑ i, (1 ⊗ₜ[k] (Algebra.traceForm k K).dualBasis (traceForm_nondegenerate k K)
        (Module.finBasis k K) i) *
      ∑ σ : K ≃ₐ[k] K, galAct σ ((1 ⊗ₜ[k] Module.finBasis k K i) * w) = w := by
  set b := Module.finBasis k K
  set bd := (Algebra.traceForm k K).dualBasis (traceForm_nondegenerate k K) b
  induction w using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [sum_galAct_tmul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum]
    congr 1
    conv_rhs => rw [← bd.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply,
      mul_comm (b i) x, Algebra.smul_def, Algebra.smul_def]
    ring
  | add u w hu hw =>
    simp only [mul_add, map_add, Finset.sum_add_distrib]
    rw [hu, hw]

/-- **Lemma 14.5.15 for ideals (the lemma of Speiser for ideals).** Let `K/k` be a finite Galois extension, and let `A` be a commutative `k`-algebra. Let `J` be an ideal of `A ⊗[k] K` that is stable under the action of `Gal(K/k)` through the second factor. Then `J` is the extension of the ideal `J ∩ A` of `A`. -/
theorem ideal_eq_map_comap (J : Ideal (A ⊗[k] K))
    (hJ : ∀ σ : K ≃ₐ[k] K, ∀ w ∈ J, galAct σ w ∈ J) :
    J = Ideal.map (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] K)
      (Ideal.comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] K) J) := by
  refine le_antisymm (fun w hw => ?_) Ideal.map_comap_le
  rw [← sum_dualBasis_galAct w]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
  obtain ⟨a, ha⟩ := exists_sum_galAct_eq (Module.finBasis k K i) w
  have hT : ∑ σ : K ≃ₐ[k] K, galAct σ ((1 ⊗ₜ[k] Module.finBasis k K i) * w) ∈ J :=
    J.sum_mem fun σ _ => hJ σ _ (J.mul_mem_left _ hw)
  rw [ha] at hT ⊢
  have h : (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] K) a = a ⊗ₜ[k] (1 : K) :=
    rfl
  rw [← h] at hT ⊢
  exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 hT)

end Speiser

/-! ### Lemma 14.13.5, parts 1, 2 and 4 -/

section Charts

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀)

/-- The local ring of a subring `C` of `K` at the center of `v`, as a subring of `K`: the fractions `a / s` with `a, s ∈ C` and `v s = 1`. If `C ⊆ 𝒪_v`, the elements `s ∈ C` with `v s = 1` are the elements of `C` outside the center `C ∩ 𝔪_v`, so this is the localization of `C` at its center. -/
def centerLocalization (C : Subring K) : Subring K where
  carrier := {x | ∃ a ∈ C, ∃ s ∈ C, v s = 1 ∧ x * s = a}
  zero_mem' := ⟨0, C.zero_mem, 1, C.one_mem, map_one v, by simp⟩
  one_mem' := ⟨1, C.one_mem, 1, C.one_mem, map_one v, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, s, hs, hvs, hx⟩ ⟨b, hb, t, ht, hvt, hy⟩
    refine ⟨a * t + b * s, C.add_mem (C.mul_mem ha ht) (C.mul_mem hb hs), s * t,
      C.mul_mem hs ht, by rw [map_mul, hvs, hvt, one_mul], ?_⟩
    rw [← hx, ← hy]
    ring
  mul_mem' := by
    rintro x y ⟨a, ha, s, hs, hvs, hx⟩ ⟨b, hb, t, ht, hvt, hy⟩
    refine ⟨a * b, C.mul_mem ha hb, s * t, C.mul_mem hs ht, by rw [map_mul, hvs, hvt, one_mul],
      ?_⟩
    rw [← hx, ← hy]
    ring
  neg_mem' := by
    rintro x ⟨a, ha, s, hs, hvs, hx⟩
    exact ⟨-a, C.neg_mem ha, s, hs, hvs, by rw [← hx]; ring⟩

theorem mem_centerLocalization {C : Subring K} {x : K} :
    x ∈ centerLocalization v C ↔ ∃ a ∈ C, ∃ s ∈ C, v s = 1 ∧ x * s = a :=
  Iff.rfl

theorem le_centerLocalization (C : Subring K) : C ≤ centerLocalization v C := fun x hx =>
  ⟨x, hx, 1, C.one_mem, map_one v, mul_one x⟩

theorem centerLocalization_mono {C₁ C₂ : Subring K} (h : C₁ ≤ C₂) :
    centerLocalization v C₁ ≤ centerLocalization v C₂ := by
  rintro x ⟨a, ha, s, hs, hvs, hx⟩
  exact ⟨a, h ha, s, h hs, hvs, hx⟩

/-- **Lemma 14.13.5, part 2.** Let `C₁ ⊆ C₂` be subrings of `K` with `C₂ ⊆ (C₁)_{c₁}`. Then `(C₂)_{c₂} = (C₁)_{c₁}`. The hypothesis `C₂ ⊆ 𝒪_v` of the handbook is not needed for this equality. -/
theorem centerLocalization_eq_of_le {C₁ C₂ : Subring K} (h12 : C₁ ≤ C₂)
    (h21 : C₂ ≤ centerLocalization v C₁) : centerLocalization v C₂ = centerLocalization v C₁ := by
  refine le_antisymm ?_ (centerLocalization_mono v h12)
  rintro x ⟨a, ha, s, hs, hvs, hx⟩
  obtain ⟨a₁, ha₁, s₁, hs₁, hvs₁, hax⟩ := h21 ha
  obtain ⟨b, hb, t, ht, hvt, hsx⟩ := h21 hs
  have hvb : v b = 1 := by rw [← hsx, map_mul, hvs, hvt, one_mul]
  refine ⟨a₁ * t, C₁.mul_mem ha₁ ht, s₁ * b, C₁.mul_mem hs₁ hb,
    by rw [map_mul, hvs₁, hvb, one_mul], ?_⟩
  rw [← hax, ← hsx, ← hx]
  ring

variable {R : Subring K}

/-- The chart `R[I/f]`: the subring of `K` that `R` and the elements `g / f` with `g ∈ I` generate. -/
def chart (R : Subring K) (I : Ideal R) (f : R) : Subring K :=
  Subring.closure ((R : Set K) ∪ {y | ∃ g ∈ I, y = (g : K) / f})

/-- `f` is `v`-minimal in `I`: `f ∈ I` and `v g ≤ v f` for each `g ∈ I`. In the additive notation of the handbook this is `μ(f) ≤ μ(g)`. -/
def IsMinimal (I : Ideal R) (f : R) : Prop :=
  f ∈ I ∧ ∀ g ∈ I, v (g : K) ≤ v (f : K)

theorem le_chart (I : Ideal R) (f : R) : R ≤ chart R I f := fun _ hx =>
  Subring.subset_closure (Or.inl hx)

theorem div_mem_chart {I : Ideal R} {g : R} (hg : g ∈ I) (f : R) :
    (g : K) / f ∈ chart R I f :=
  Subring.subset_closure (Or.inr ⟨g, hg, rfl⟩)

/-- **Lemma 14.13.5, part 1, first claim.** A nonzero finitely generated ideal `I` of a subring `R ⊆ 𝒪_v` has a `v`-minimal element, and it is nonzero. -/
theorem exists_isMinimal (hR : ∀ r ∈ R, v r ≤ 1) {I : Ideal R} (hI : I.FG) (hI0 : I ≠ ⊥) :
    ∃ f, IsMinimal v I f ∧ f ≠ 0 := by
  classical
  obtain ⟨s, rfl⟩ := hI
  have hs : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hI0 (by simp)
  obtain ⟨f, hfs, hmax⟩ := s.exists_max_image (fun g : R => v (g : K)) hs
  have hle : ∀ g ∈ Ideal.span (s : Set R), v (g : K) ≤ v (f : K) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hmax x hx
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Subring.coe_add]
      exact le_trans (v.map_add _ _) (max_le hx hy)
    | smul r x _ hx =>
      rw [smul_eq_mul, Subring.coe_mul, map_mul]
      exact le_trans (mul_le_of_le_one_left' (hR r r.2)) hx
  refine ⟨f, ⟨Ideal.subset_span hfs, hle⟩, fun hf0 => hI0 ?_⟩
  rw [eq_bot_iff]
  intro g hg
  have h := hle g hg
  rw [hf0, Subring.coe_zero, map_zero, le_zero_iff, map_eq_zero, ZeroMemClass.coe_eq_zero] at h
  rw [h]
  exact Submodule.zero_mem _

/-- **Lemma 14.13.5, part 1, second claim.** If `R ⊆ 𝒪_v` and `f ≠ 0` is `v`-minimal in `I`, then the chart `R[I/f]` lies in `𝒪_v`. -/
theorem chart_le_integer (hR : ∀ r ∈ R, v r ≤ 1) {I : Ideal R} {f : R} (hf : IsMinimal v I f)
    (hf0 : f ≠ 0) : chart R I f ≤ v.integer := by
  have hfK : (f : K) ≠ 0 := fun h => hf0 (Subtype.ext h)
  have hvf : v (f : K) ≠ 0 := by rwa [Ne, map_eq_zero]
  refine Subring.closure_le.2 ?_
  rintro y (hy | ⟨g, hg, rfl⟩)
  · exact hR y hy
  · show v ((g : K) / f) ≤ 1
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hvf)]
    exact hf.2 g hg

/-- **Lemma 14.13.5, part 4, minimality, for two ideals.** If `f` is `v`-minimal in `I` and `g` is `v`-minimal in `J`, then `f g` is `v`-minimal in `I J`. -/
theorem isMinimal_mul {I J : Ideal R} {f g : R} (hf : IsMinimal v I f) (hg : IsMinimal v J g) :
    IsMinimal v (I * J) (f * g) := by
  refine ⟨Ideal.mul_mem_mul hf.1 hg.1, fun h hh => ?_⟩
  refine Submodule.mul_induction_on (C := fun h : R => v (h : K) ≤ v ((f * g : R) : K)) hh
    (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [Subring.coe_mul, Subring.coe_mul, map_mul, map_mul]
    exact mul_le_mul' (hf.2 x hx) (hg.2 y hy)
  · show v ((x + y : R) : K) ≤ _
    rw [Subring.coe_add]
    exact le_trans (v.map_add _ _) (max_le hx hy)

/-- **Lemma 14.13.5, part 4, minimality.** If `R ⊆ 𝒪_v` and `f i` is `v`-minimal in `I i` for each `i ∈ s`, then `∏ f i` is `v`-minimal in `∏ I i`. -/
theorem isMinimal_prod (hR : ∀ r ∈ R, v r ≤ 1) {ι : Type*} (s : Finset ι) (I : ι → Ideal R)
    (f : ι → R) (hf : ∀ i ∈ s, IsMinimal v (I i) (f i)) :
    IsMinimal v (∏ i ∈ s, I i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun g _ => ?_⟩
    rw [Finset.prod_empty, Subring.coe_one, map_one]
    exact hR g g.2
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact isMinimal_mul v (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Lemma 14.13.5, part 4, the chart, for two ideals.** If `f ∈ I` and `g ∈ J` are nonzero, then `R[I J/(f g)]` is the ring that `R[I/f]` and `R[J/g]` generate. -/
theorem chart_mul {I J : Ideal R} {f g : R} (hfI : f ∈ I) (hgJ : g ∈ J) (hf0 : (f : K) ≠ 0)
    (hg0 : (g : K) ≠ 0) : chart R (I * J) (f * g) = chart R I f ⊔ chart R J g := by
  refine le_antisymm (Subring.closure_le.2 ?_) (sup_le (Subring.closure_le.2 ?_)
    (Subring.closure_le.2 ?_))
  · rintro y (hy | ⟨h, hh, rfl⟩)
    · exact le_sup_left (a := chart R I f) (le_chart I f hy)
    · refine Submodule.mul_induction_on
        (C := fun h : R => (h : K) / ((f * g : R) : K) ∈ chart R I f ⊔ chart R J g) hh
        (fun x hx y hy => ?_) (fun x y hx hy => ?_)
      · have h : ((x * y : R) : K) / ((f * g : R) : K) = ((x : K) / f) * ((y : K) / g) := by
          rw [Subring.coe_mul, Subring.coe_mul, mul_div_mul_comm]
        rw [h]
        exact Subring.mul_mem _ (le_sup_left (a := chart R I f) (div_mem_chart hx f))
          (le_sup_right (b := chart R J g) (div_mem_chart hy g))
      · show ((x + y : R) : K) / _ ∈ _
        rw [Subring.coe_add, add_div]
        exact Subring.add_mem _ hx hy
  · rintro y (hy | ⟨x, hx, rfl⟩)
    · exact le_chart (I * J) (f * g) hy
    · have h : (x : K) / f = ((x * g : R) : K) / ((f * g : R) : K) := by
        rw [Subring.coe_mul, Subring.coe_mul, mul_div_mul_right _ _ hg0]
      rw [h]
      exact div_mem_chart (Ideal.mul_mem_mul hx hgJ) _
  · rintro y (hy | ⟨x, hx, rfl⟩)
    · exact le_chart (I * J) (f * g) hy
    · have h : (x : K) / g = ((f * x : R) : K) / ((f * g : R) : K) := by
        rw [Subring.coe_mul, Subring.coe_mul, mul_div_mul_left _ _ hf0]
      rw [h]
      exact div_mem_chart (Ideal.mul_mem_mul hfI hx) _

/-- The chart of the unit ideal at `1` is `R`. -/
theorem chart_top_one : chart R ⊤ 1 = R := by
  refine le_antisymm (Subring.closure_le.2 ?_) (le_chart ⊤ 1)
  rintro y (hy | ⟨g, -, rfl⟩)
  · exact hy
  · rw [Subring.coe_one, div_one]
    exact g.2

/-- **Lemma 14.13.5, part 4, the chart.** Let `f i ∈ I i` be nonzero for each `i ∈ s`. Then `R[∏ I i/∏ f i]` is the ring that `R` and the charts `R[I i/f i]` generate. If `s` is nonempty, `R` is not needed, since each chart contains `R`. -/
theorem chart_prod {ι : Type*} (s : Finset ι) (I : ι → Ideal R) (f : ι → R)
    (hf : ∀ i ∈ s, f i ∈ I i) (hf0 : ∀ i ∈ s, (f i : K) ≠ 0) :
    chart R (∏ i ∈ s, I i) (∏ i ∈ s, f i) = R ⊔ ⨆ i ∈ s, chart R (I i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, chart_top_one]
    simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ I i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs0 : ∀ i ∈ s, (f i : K) ≠ 0 := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hprod0 : ((∏ i ∈ s, f i : R) : K) ≠ 0 := by
      rw [show ((∏ i ∈ s, f i : R) : K) = ∏ i ∈ s, (f i : K) from map_prod R.subtype f s]
      exact Finset.prod_ne_zero_iff.2 hs0
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      chart_mul (hf a (Finset.mem_insert_self a s)) (Ideal.prod_mem_prod hs)
        (hf0 a (Finset.mem_insert_self a s)) hprod0, ih hs hs0, Finset.iSup_insert,
      sup_left_comm]

end Charts

end Singularity.T0GaloisDescent
