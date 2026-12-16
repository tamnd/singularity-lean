/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Singularity.Charts.Letter.Additive.Character

/-!
# Translating polynomials, and characters vanishing where a polynomial does

Statement C, issue #1435 (R1 block B3.3). The translation by a vector `c` sends a polynomial `P`
in the coordinates to the polynomial `z ↦ P (z + c)`. It is an automorphism of the polynomial
algebra, and it lowers the total degree of `translatePoly c P - P`.

From this, over an infinite field of characteristic `p`: let `φ` be an additive map into the
vectors and `F` a filter that translations preserve. If a nonzero polynomial vanishes at `φ x`
for `x` near `F`, then a nonzero character vanishes on the whole range of `φ`. The proof takes such
a polynomial `P` of least total degree. For each `c`, the polynomial `translatePoly (φ c) P - P`
also vanishes near `F` and has smaller degree, so it is zero; hence `P` vanishes on the range of
`φ`. Then for each vector `w`, the polynomial `translatePoly w P - P - P (w)` vanishes on that range
and has smaller degree, so `P` is additive, and an additive polynomial is a character.

* `translatePoly`, `eval_translatePoly`, `translatePoly_comp` and `translateAlgEquiv`: the
  translation and the automorphism.
* `totalDegree_translatePoly_sub_lt`: translating lowers the degree of the difference.
* `exists_characterEval_eq_zero_of_eventually` and
  `exists_characterEval_eq_zero_of_forall_eval_eq_zero`: a nonzero character vanishing on the
  range, or on a subgroup.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set MvPolynomial

universe v w w'

section Translate

variable {κ : Type v} [Field κ] {σ : Type w}

/-- The translation of polynomials in the coordinates by the vector `c`: each `X i` goes to
`X i + c i`. -/
noncomputable def translatePoly (c : σ → κ) : MvPolynomial σ κ →ₐ[κ] MvPolynomial σ κ :=
  aeval fun i => X i + C (c i)

theorem translatePoly_X (c : σ → κ) (i : σ) : translatePoly c (X i) = X i + C (c i) :=
  aeval_X _ i

theorem translatePoly_C (c : σ → κ) (a : κ) : translatePoly c (C a) = C a := by
  simp [translatePoly]

/-- The translate of `P` by `c` at `z` is `P` at `z + c`. -/
theorem eval_translatePoly (c z : σ → κ) (P : MvPolynomial σ κ) :
    eval z (translatePoly c P) = eval (z + c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [translatePoly_C, eval_C, eval_C]
  | add P Q hP hQ => rw [map_add, eval_add, eval_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, eval_mul, eval_mul, hP, translatePoly_X, eval_add, eval_X, eval_C, eval_X,
      Pi.add_apply]

theorem translatePoly_comp (a b : σ → κ) :
    (translatePoly a).comp (translatePoly b) = translatePoly (a + b) := by
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, translatePoly_X, map_add, translatePoly_X, translatePoly_C,
    translatePoly_X, Pi.add_apply, map_add, add_assoc]

theorem translatePoly_zero : translatePoly (0 : σ → κ) = AlgHom.id κ (MvPolynomial σ κ) := by
  refine algHom_ext fun i => ?_
  rw [translatePoly_X, Pi.zero_apply, map_zero, add_zero, AlgHom.id_apply]

/-- The translation by `c` as an automorphism, with inverse the translation by `-c`. -/
noncomputable def translateAlgEquiv (c : σ → κ) : MvPolynomial σ κ ≃ₐ[κ] MvPolynomial σ κ :=
  AlgEquiv.ofAlgHom (translatePoly c) (translatePoly (-c))
    (by rw [translatePoly_comp, add_neg_cancel, translatePoly_zero])
    (by rw [translatePoly_comp, neg_add_cancel, translatePoly_zero])

@[simp] theorem translateAlgEquiv_apply (c : σ → κ) (P : MvPolynomial σ κ) :
    translateAlgEquiv c P = translatePoly c P :=
  rfl

theorem finsuppSum_add_single_one (m : σ →₀ ℕ) (n : σ) :
    ((m + Finsupp.single n 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

/-- Every exponent of `translatePoly c (monomial s a) - monomial s a` has smaller degree than
`s`. -/
theorem exists_lt_of_mem_support_translatePoly_sub (c : σ → κ) (s : σ →₀ ℕ) (a : κ) :
    ∀ m ∈ (translatePoly c (monomial s a) - monomial s a).support,
      ∃ m' ∈ (monomial s a).support, (m.sum fun _ e => e) < m'.sum fun _ e => e := by
  classical
  refine MvPolynomial.induction_on_monomial
    (motive := fun Q => ∀ m ∈ (translatePoly c Q - Q).support,
      ∃ m' ∈ Q.support, (m.sum fun _ e => e) < m'.sum fun _ e => e)
    (fun b m hm => by simp at hm) (fun Q n ih => ?_) s a
  have e : translatePoly c (Q * X n) - Q * X n =
      (translatePoly c Q - Q) * X n + C (c n) * translatePoly c Q := by
    rw [map_mul, translatePoly_X]
    ring
  have hX : ∀ m ∈ Q.support, m + Finsupp.single n 1 ∈ (Q * X n).support := fun m hm => by
    rw [support_mul_X]
    exact Finset.mem_map_of_mem _ hm
  intro m hm
  rw [e] at hm
  rcases Finset.mem_union.1 (support_add hm) with h | h
  · rw [support_mul_X] at h
    obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_map.1 h
    obtain ⟨m', hm', hlt⟩ := ih m₀ hm₀
    refine ⟨m' + Finsupp.single n 1, hX m' hm', ?_⟩
    rw [addRightEmbedding_apply, finsuppSum_add_single_one, finsuppSum_add_single_one]
    omega
  · rw [C_mul'] at h
    have h' : m ∈ ((translatePoly c Q - Q) + Q).support := by
      rw [sub_add_cancel]
      exact support_smul h
    rcases Finset.mem_union.1 (support_add h') with h2 | h2
    · obtain ⟨m', hm', hlt⟩ := ih m h2
      refine ⟨m' + Finsupp.single n 1, hX m' hm', ?_⟩
      rw [finsuppSum_add_single_one]
      omega
    · refine ⟨m + Finsupp.single n 1, hX m h2, ?_⟩
      rw [finsuppSum_add_single_one]
      omega

/-- Translating lowers the total degree of the difference. -/
theorem totalDegree_translatePoly_sub_lt (c : σ → κ) (P : MvPolynomial σ κ)
    (h : translatePoly c P - P ≠ 0) : (translatePoly c P - P).totalDegree < P.totalDegree := by
  classical
  have key : ∀ m ∈ (translatePoly c P - P).support, (m.sum fun _ e => e) < P.totalDegree := by
    intro m hm
    have e : translatePoly c P - P =
        ∑ s ∈ P.support, (translatePoly c (monomial s (P.coeff s)) - monomial s (P.coeff s)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum, ← Finset.sum_sub_distrib]
    rw [e] at hm
    obtain ⟨s, hs, hm⟩ := Finset.mem_biUnion.1 (support_sum hm)
    obtain ⟨m', hm', hlt⟩ := exists_lt_of_mem_support_translatePoly_sub c s (P.coeff s) m hm
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hm')
    exact hlt.trans_le (le_totalDegree hs)
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)
  have hpos : 0 < P.totalDegree := (Nat.zero_le _).trans_lt (key m hm)
  exact (Finset.sup_lt_iff (show ⊥ < P.totalDegree from hpos)).2 key

end Translate

section ZeroLocus

variable (p : ℕ) {κ : Type v} [Field κ] [Infinite κ] [Fact p.Prime] [CharP κ p] {σ : Type w}
  [Fintype σ]

/-- Let `φ` be an additive map into the vectors and `F` a filter that translations preserve. If a
nonzero polynomial vanishes at `φ x` for `x` near `F`, then a nonzero character vanishes on the
range of `φ`. -/
theorem exists_characterEval_eq_zero_of_eventually {A : Type w'} [AddGroup A] (φ : A →+ (σ → κ))
    (F : Filter A) [F.NeBot] (hF : ∀ c, Filter.Tendsto (· + c) F F) {P₀ : MvPolynomial σ κ}
    (h0 : P₀ ≠ 0) (hP₀ : ∀ᶠ x in F, eval (φ x) P₀ = 0) :
    ∃ χ : σ → Polynomial κ, χ ≠ 0 ∧ ∀ a, characterEval p χ (φ a) = 0 := by
  classical
  have hex : ∃ d, ∃ P : MvPolynomial σ κ,
      P ≠ 0 ∧ (∀ᶠ x in F, eval (φ x) P = 0) ∧ P.totalDegree = d :=
    ⟨_, P₀, h0, hP₀, rfl⟩
  obtain ⟨P, hP0, hP, hd⟩ := Nat.find_spec hex
  have hmin : ∀ Q : MvPolynomial σ κ, (∀ᶠ x in F, eval (φ x) Q = 0) →
      Q.totalDegree < P.totalDegree → Q = 0 := by
    intro Q hQ hlt
    by_contra hQ0
    exact Nat.find_min hex (by rw [← hd]; exact hlt) ⟨Q, hQ0, hQ, rfl⟩
  have hpos : 0 < P.totalDegree := by
    by_contra hle
    have hc := totalDegree_eq_zero_iff_eq_C.1 (by omega : P.totalDegree = 0)
    obtain ⟨x, hx⟩ := hP.exists
    rw [hc, eval_C] at hx
    exact hP0 (by rw [hc, hx, map_zero])
  have hinv : ∀ c, translatePoly (φ c) P = P := by
    intro c
    by_contra hne
    have hne' : translatePoly (φ c) P - P ≠ 0 := sub_ne_zero.2 hne
    refine hne' (hmin _ ?_ (totalDegree_translatePoly_sub_lt _ _ hne'))
    have h2 : ∀ᶠ x in F, eval (φ (x + c)) P = 0 := (hF c).eventually hP
    filter_upwards [hP, h2] with x hx hxc
    rw [eval_sub, eval_translatePoly, ← map_add φ x c, hxc, hx, sub_zero]
  have hzero : ∀ a, eval (φ a) P = 0 := by
    obtain ⟨x, hx⟩ := hP.exists
    intro a
    have h := congrArg (eval (φ x)) (hinv (-x + a))
    rw [eval_translatePoly, ← map_add φ x (-x + a), add_neg_cancel_left] at h
    rw [h, hx]
  have hadd : ∀ z w, eval (z + w) P = eval z P + eval w P := by
    intro z w
    have key : translatePoly w P - P - C (eval w P) = 0 := by
      refine hmin _ (Filter.Eventually.of_forall fun x => ?_) ?_
      · have h := congrArg (eval w) (hinv x)
        rw [eval_translatePoly] at h
        rw [eval_sub, eval_sub, eval_translatePoly, eval_C, hzero, sub_zero, add_comm (φ x) w, h, sub_self]
      · by_cases h : translatePoly w P - P = 0
        · rw [h, zero_sub, totalDegree_neg, totalDegree_C]
          exact hpos
        · exact (totalDegree_sub_C_le _ _).trans_lt (totalDegree_translatePoly_sub_lt _ _ h)
    have h := congrArg (eval z) key
    rw [eval_sub, eval_sub, eval_translatePoly, eval_C, map_zero, sub_sub, sub_eq_zero] at h
    exact h
  obtain ⟨χ, hχ⟩ := exists_characterEval_of_eval_add p hadd
  refine ⟨χ, fun h => hP0 (MvPolynomial.funext fun z => ?_), fun a => by rw [← hχ, hzero]⟩
  rw [hχ, h, characterEval_zero_left, map_zero]

/-- If a nonzero polynomial vanishes on a subgroup of the vectors, so does a nonzero character. -/
theorem exists_characterEval_eq_zero_of_forall_eval_eq_zero (H : AddSubgroup (σ → κ))
    {P : MvPolynomial σ κ} (h0 : P ≠ 0) (hP : ∀ z ∈ H, eval z P = 0) :
    ∃ χ : σ → Polynomial κ, χ ≠ 0 ∧ ∀ z ∈ H, characterEval p χ z = 0 := by
  obtain ⟨χ, hχ, h⟩ := exists_characterEval_eq_zero_of_eventually p H.subtype ⊤
    (fun _ => Filter.tendsto_top) h0 (Filter.Eventually.of_forall fun x => hP x x.2)
  exact ⟨χ, hχ, fun z hz => h ⟨z, hz⟩⟩

end ZeroLocus

end Singularity.Charts.Letter
