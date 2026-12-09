/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Singularity.Algebra.RegularSmooth
import Singularity.Algebra.RegularSystem

/-!
# The image of an ideal in the cotangent space and its height

Let `(R, 𝔪, κ)` be a regular local ring and let `I ⊆ 𝔪` be an ideal. Let `t` be the dimension over `κ` of the image `(I + 𝔪²)/𝔪²` of `I` in the cotangent space `𝔪/𝔪²`. Then `t ≤ ht I`, and `R/I` is regular if and only if `t = ht I`. This is the commutative algebra in Step 4 of the proof of Theorem 3.3.6 of Volume 10 of the handbook, the absolute Jacobian criterion.

## Main results

* `Singularity.Algebra.cotangentImage`: the image of `I` in `𝔪/𝔪²`, a subspace over `κ`.
* `Singularity.Algebra.exists_regularSystem_cotangentImage`: there are `x_1, ..., x_t ∈ I` whose classes are a basis of the image of `I`, and `s_1, ..., s_m` with `x, s` a regular system of parameters.
* `Singularity.Algebra.le_height_span_range`: the first `i` members of a regular system of parameters generate an ideal of height at least `i`.
* `Singularity.Algebra.isPrime_and_height_span_image`: the members of a regular system of parameters indexed by `s` generate a prime of height `#s`.
* `Singularity.Algebra.ringKrullDim_localization_span_image`: the localization at that prime has dimension `#s`.
* `Singularity.Algebra.finrank_cotangentImage_le_height`: `t ≤ ht I`.
* `Singularity.Algebra.isRegularLocalRing_quotient_iff_finrank_cotangentImage_eq_height`: `R/I` is regular if and only if `t = ht I`.

## The proof

Choose `x_1, ..., x_t ∈ I` whose classes are a basis of the image of `I`, and complete them by `s_1, ..., s_m` to a basis of `𝔪/𝔪²`. By Nakayama's lemma `x, s` generate `𝔪`, and `t + m = dim R`. Let `P = (x_1, ..., x_t)`. For `i ≤ t` the ring `R/(x_1, ..., x_i)` is regular of dimension `dim R - i` (`Singularity.Algebra.isRegularLocalRing_quotient_span_range`), so `(x_1, ..., x_i)` is prime, and these primes form a strictly increasing chain. So `ht P ≥ t`, and `ht P ≤ t` by Krull's height theorem. Since `P ⊆ I`, `t ≤ ht I`.

If `R/I` is regular, then `I ⊆ P + 𝔪²`, so the image of `I` in the regular ring `R/P` lies in the square of its maximal ideal, with a regular quotient `R/I`. So it is zero (`Singularity.Algebra.eq_bot_of_le_maximalIdeal_sq`), `I = P` and `ht I = t`. Conversely if `ht I = t`, a prime `Q ⊇ I` of height `t` contains `P`, which has height at least `t`, so `P = Q` and `I = P`, and `R/I = R/P` is regular. The book uses instead that a regular local ring is Cohen-Macaulay, which is not in Mathlib.
-/

open IsLocalRing Ideal Module

universe u

namespace Singularity.Algebra

variable {R : Type u} [CommRing R]

section Cotangent

variable [IsLocalRing R]

/-- The image `(I + 𝔪²)/𝔪²` of an ideal `I` in the cotangent space `𝔪/𝔪²`, a subspace over the residue field. Its elements are the classes of the elements of `I ∩ 𝔪`. -/
def cotangentImage (I : Ideal R) : Submodule (ResidueField R) (CotangentSpace R) where
  carrier := {v | ∃ z : maximalIdeal R, (z : R) ∈ I ∧ (maximalIdeal R).toCotangent z = v}
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨z + z', I.add_mem hz hz', map_add _ _ _⟩
  zero_mem' := ⟨0, I.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := residue_surjective c
    refine ⟨a • z, I.mul_mem_left a hz, ?_⟩
    rw [map_smul, ← ResidueField.algebraMap_eq, algebraMap_smul]

theorem mem_cotangentImage {I : Ideal R} {v : CotangentSpace R} :
    v ∈ cotangentImage I ↔ ∃ z : maximalIdeal R, (z : R) ∈ I ∧ (maximalIdeal R).toCotangent z = v :=
  Iff.rfl

/-- If the image of `I` in `𝔪/𝔪²` lies in the image of `J`, then `I ⊆ J + 𝔪²`. -/
theorem le_sup_sq_of_cotangentImage_le {I J : Ideal R} (hI : I ≤ maximalIdeal R)
    (h : cotangentImage I ≤ cotangentImage J) : I ≤ J ⊔ maximalIdeal R ^ 2 := by
  intro z hz
  obtain ⟨z', hz'J, hz'⟩ := h ⟨⟨z, hI hz⟩, hz, rfl⟩
  rw [Ideal.toCotangent_eq] at hz'
  have e : z = (z' : R) - ((z' : R) - z) := by ring
  rw [e]
  exact sub_mem (mem_sup_left hz'J) (mem_sup_right hz')

end Cotangent

/-- The range of `Fin.append u v` is the union of the ranges of `u` and `v`. -/
theorem range_finAppend {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    Set.range (Fin.append u v) = Set.range u ∪ Set.range v := by
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    induction j using Fin.addCases with
    | left j => exact Or.inl ⟨j, (Fin.append_left u v j).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right u v j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd n j, Fin.append_left u v j⟩
    · exact ⟨Fin.natAdd m j, Fin.append_right u v j⟩

variable [IsRegularLocalRing R]

/-- Let `R` be a regular local ring and `I` an ideal whose image in `𝔪/𝔪²` has dimension `t`. There are `x_1, ..., x_t ∈ I` and `s_1, ..., s_m` such that `x, s` generate `𝔪`, `dim R = t + m`, and the image of `I` in `𝔪/𝔪²` lies in the image of `(x_1, ..., x_t)`. -/
theorem exists_regularSystem_cotangentImage (I : Ideal R) :
    ∃ (m : ℕ) (x : Fin (finrank (ResidueField R) (cotangentImage I)) → R) (s : Fin m → R),
      (∀ j, x j ∈ I) ∧ cotangentImage I ≤ cotangentImage (span (Set.range x)) ∧
      span (Set.range (Fin.append x s)) = maximalIdeal R ∧
      ringKrullDim R = (finrank (ResidueField R) (cotangentImage I) + m : ℕ) := by
  set V := cotangentImage I
  set t := finrank (ResidueField R) V
  let bV := Module.finBasisOfFinrankEq (ResidueField R) V (rfl : finrank _ V = t)
  have hz : ∀ j, ∃ z : maximalIdeal R, (z : R) ∈ I ∧
      (maximalIdeal R).toCotangent z = (bV j : CotangentSpace R) := fun j => (bV j).2
  choose z hzI hzc using hz
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
  set m := finrank (ResidueField R) W
  let bW := Module.finBasisOfFinrankEq (ResidueField R) W (rfl : finrank _ W = m)
  choose w hw using fun j => (maximalIdeal R).toCotangent_surjective (bW j : CotangentSpace R)
  have hspanV : Submodule.span (ResidueField R) (Set.range fun j => (bV j : CotangentSpace R)) =
      V := by
    rw [show (Set.range fun j => (bV j : CotangentSpace R)) = V.subtype '' Set.range bV by
      rw [← Set.range_comp]; rfl, ← Submodule.map_span, bV.span_eq, Submodule.map_subtype_top]
  have hspanW : Submodule.span (ResidueField R) (Set.range fun j => (bW j : CotangentSpace R)) =
      W := by
    rw [show (Set.range fun j => (bW j : CotangentSpace R)) = W.subtype '' Set.range bW by
      rw [← Set.range_comp]; rfl, ← Submodule.map_span, bW.span_eq, Submodule.map_subtype_top]
  refine ⟨m, fun j => z j, fun j => w j, hzI, ?_, ?_, ?_⟩
  · rw [← hspanV, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨z j, subset_span ⟨j, rfl⟩, hzc j⟩
  · -- Nakayama's lemma: the classes of `x, s` span `𝔪/𝔪²`.
    have htop : Submodule.span (ResidueField R)
        ((maximalIdeal R).toCotangent '' (Set.range z ∪ Set.range w)) = ⊤ := by
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp, Submodule.span_union]
      have e1 : (⇑(maximalIdeal R).toCotangent ∘ z) = fun j => (bV j : CotangentSpace R) :=
        funext hzc
      have e2 : (⇑(maximalIdeal R).toCotangent ∘ w) = fun j => (bW j : CotangentSpace R) :=
        funext hw
      rw [e1, e2, hspanV, hspanW, hW.sup_eq_top]
    have h := congrArg (Submodule.map (maximalIdeal R).subtype)
      ((CotangentSpace.span_image_eq_top_iff (R := R)).mp htop)
    rw [Submodule.map_span, Submodule.map_subtype_top, Submodule.coe_subtype, Set.image_union,
      ← Set.range_comp, ← Set.range_comp] at h
    rw [range_finAppend]
    exact h
  · have hN := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    rw [← hN, ← Submodule.finrank_add_eq_of_isCompl hW]

/-- In a regular local ring, the first `i` members of a regular system of parameters generate an ideal of height at least `i`: the ideals `(y_1, ..., y_j)` for `j ≤ i` are prime, and they increase strictly. -/
theorem le_height_span_range {N : ℕ} (y : Fin N → R) (hy : span (Set.range y) = maximalIdeal R)
    (hN : ringKrullDim R = N) {i : ℕ} (hi : i ≤ N) :
    (i : ℕ∞) ≤ (span (Set.range fun j : Fin i => y ⟨j, by omega⟩)).height := by
  induction i with
  | zero => simp
  | succ i ih =>
    set A := span (Set.range fun j : Fin i => y ⟨j, by omega⟩)
    set B := span (Set.range fun j : Fin (i + 1) => y ⟨j, by omega⟩)
    obtain ⟨hA, hAd⟩ := isRegularLocalRing_quotient_span_range y hy hN (i := i) (by omega)
    obtain ⟨hB, hBd⟩ := isRegularLocalRing_quotient_span_range y hy hN (i := i + 1) hi
    have := isDomain_of_isRegularLocalRing (R ⧸ A)
    have := isDomain_of_isRegularLocalRing (R ⧸ B)
    have : A.IsPrime := (Ideal.Quotient.isDomain_iff_prime A).mp inferInstance
    have : B.IsPrime := (Ideal.Quotient.isDomain_iff_prime B).mp inferInstance
    have hle : A ≤ B := span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Fin.castSucc j, rfl⟩)
    have hne : A ≠ B := by
      intro h
      change ringKrullDim (R ⧸ A) = _ at hAd
      rw [h, hBd] at hAd
      have : N - (i + 1) = N - i := by exact_mod_cast hAd
      omega
    have hlt := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne)
    push_cast
    calc (i : ℕ∞) + 1 ≤ A.height + 1 := by gcongr; exact ih (by omega)
      _ ≤ B.height := hlt

/-- Krull's height theorem for an ideal generated by a finite family. -/
theorem height_span_range_le_card {ι : Type*} [Fintype ι] (f : ι → R)
    (h : span (Set.range f) ≠ ⊤) : (span (Set.range f)).height ≤ Fintype.card ι :=
  (height_le_spanFinrank _ h).trans (by exact_mod_cast spanFinrank_span_range_le f)

/-- Under the hypotheses of `exists_regularSystem_cotangentImage`, the ideal `P = (x_1, ..., x_t)` is prime of height `t`, and `R/P` is regular. -/
private theorem span_range_facts {t m : ℕ} (x : Fin t → R) (s : Fin m → R)
    (hxs : span (Set.range (Fin.append x s)) = maximalIdeal R) (hN : ringKrullDim R = (t + m : ℕ)) :
    (span (Set.range x)).IsPrime ∧ IsRegularLocalRing (R ⧸ span (Set.range x)) ∧
      (span (Set.range x)).height = t := by
  have hrange : (Set.range fun j : Fin t => Fin.append x s ⟨j, by omega⟩) = Set.range x := by
    congr 1
    funext j
    exact Fin.append_left x s j
  have hreg := (isRegularLocalRing_quotient_span_range (Fin.append x s) hxs hN (i := t)
    (by omega)).1
  have hge := le_height_span_range (Fin.append x s) hxs hN (i := t) (by omega)
  rw [hrange] at hreg hge
  have := isDomain_of_isRegularLocalRing (R ⧸ span (Set.range x))
  have hP : (span (Set.range x)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  refine ⟨hP, hreg, le_antisymm ?_ hge⟩
  simpa using height_span_range_le_card x hP.ne_top

/-- Let `y` be a regular system of parameters of a regular local ring `R`, indexed by a finite type `ι`, and let `s ⊆ ι`. The ideal generated by the `y_i` with `i ∈ s` is prime of height `#s`. Reorder `y` so that the members indexed by `s` come first, and use `span_range_facts`. -/
theorem isPrime_and_height_span_image {ι : Type*} [Fintype ι] (y : ι → R)
    (hy : span (Set.range y) = maximalIdeal R) (hN : ringKrullDim R = Fintype.card ι)
    (s : Set ι) : (span (y '' s)).IsPrime ∧ (span (y '' s)).height = Nat.card s := by
  classical
  let e₁ := Fintype.equivFin s
  let e₂ := Fintype.equivFin (sᶜ : Set ι)
  let x : Fin (Fintype.card s) → R := fun j => y (e₁.symm j)
  let u : Fin (Fintype.card (sᶜ : Set ι)) → R := fun j => y (e₂.symm j)
  have hrange {t : Set ι} [Fintype t] (e : t ≃ Fin (Fintype.card t)) :
      Set.range (fun j => y (e.symm j)) = y '' t := by
    ext a
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, (e.symm j).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e ⟨i, hi⟩, by simp⟩
  have hx : Set.range x = y '' s := hrange e₁
  have hu : Set.range u = y '' sᶜ := hrange e₂
  have hxu : span (Set.range (Fin.append x u)) = maximalIdeal R := by
    rw [range_finAppend, hx, hu, ← Set.image_union, Set.union_compl_self, Set.image_univ, hy]
  have hcard : Fintype.card s + Fintype.card (sᶜ : Set ι) = Fintype.card ι := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.Set.sumCompl s)]
  obtain ⟨hP, -, hh⟩ := span_range_facts x u hxu (by rw [hN, hcard])
  rw [hx] at hP hh
  exact ⟨hP, by rw [hh, Nat.card_eq_fintype_card]⟩

/-- Let `y` be a regular system of parameters of a regular local ring `R`, indexed by a finite type `ι`, and let `s ⊆ ι`. The localization of `R` at the prime `𝔭` generated by the `y_i` with `i ∈ s` has dimension `#s`, since `dim R_𝔭 = ht 𝔭`. -/
theorem ringKrullDim_localization_span_image {ι : Type*} [Fintype ι] (y : ι → R)
    (hy : span (Set.range y) = maximalIdeal R) (hN : ringKrullDim R = Fintype.card ι)
    (s : Set ι) [(span (y '' s)).IsPrime] :
    ringKrullDim (Localization.AtPrime (span (y '' s))) = Nat.card s := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (span (y '' s)),
    (isPrime_and_height_span_image y hy hN s).2]
  rfl

/-- **Step 4 of the proof of Theorem 3.3.6, the bound.** Let `R` be a regular local ring and `I` an ideal. The dimension `t` of the image `(I + 𝔪²)/𝔪²` of `I` in `𝔪/𝔪²` is at most the height of `I`. -/
theorem finrank_cotangentImage_le_height (I : Ideal R) :
    (finrank (ResidueField R) (cotangentImage I) : ℕ∞) ≤ I.height := by
  obtain ⟨m, x, s, hxI, -, hxs, hN⟩ := exists_regularSystem_cotangentImage I
  obtain ⟨-, -, hh⟩ := span_range_facts x s hxs hN
  rw [← hh]
  exact Ideal.height_mono (span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hxI j))

/-- **Step 4 of the proof of Theorem 3.3.6, regularity.** Let `R` be a regular local ring and `I ⊆ 𝔪` an ideal, and let `t` be the dimension of the image `(I + 𝔪²)/𝔪²` of `I` in `𝔪/𝔪²`. Then `R/I` is regular if and only if `t = ht I`. -/
theorem isRegularLocalRing_quotient_iff_finrank_cotangentImage_eq_height {I : Ideal R}
    (hI : I ≤ maximalIdeal R) :
    IsRegularLocalRing (R ⧸ I) ↔ (finrank (ResidueField R) (cotangentImage I) : ℕ∞) = I.height := by
  obtain ⟨m, x, s, hxI, hcot, hxs, hN⟩ := exists_regularSystem_cotangentImage I
  set P := span (Set.range x)
  obtain ⟨hP, hreg, hh⟩ := span_range_facts x s hxs hN
  have hPI : P ≤ I := span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hxI j)
  constructor
  · intro hI'
    -- The image of `I` in `R/P` lies in the square of the maximal ideal and has a regular quotient.
    have hsq : I.map (Ideal.Quotient.mk P) ≤ maximalIdeal (R ⧸ P) ^ 2 := by
      rw [maximalIdeal_quotient_eq_map, ← Ideal.map_pow]
      refine (Ideal.map_mono (le_sup_sq_of_cotangentImage_le hI hcot)).trans (le_of_eq ?_)
      rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).mpr Ideal.mk_ker.ge, bot_sup_eq]
    have hq : IsRegularLocalRing ((R ⧸ P) ⧸ I.map (Ideal.Quotient.mk P)) :=
      IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPI).symm
    have h0 := eq_bot_of_le_maximalIdeal_sq hsq hq
    have hIP : I ≤ P := by simpa [Ideal.mk_ker] using (Ideal.map_eq_bot_iff_le_ker _).mp h0
    exact hh.symm.trans (congrArg Ideal.height (le_antisymm hIP hPI).symm)
  · intro heq
    obtain ⟨Q, hQ, hIQ, hQh⟩ := Ideal.exists_isPrime_height_eq heq.symm
    have : P.FiniteHeight := ⟨Or.inr (by rw [show P.height = _ from hh]; exact ENat.natCast_ne_top _)⟩
    have hPQ : P = Q := Ideal.eq_of_le_of_height_le P (hPI.trans hIQ) (by rw [hQh, hh])
    rw [show I = P from le_antisymm (hIQ.trans hPQ.ge) hPI]
    exact hreg

end Singularity.Algebra
