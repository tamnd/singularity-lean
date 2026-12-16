/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussTuple
import Singularity.Monomialization.Abhyankar.Inequality
import Singularity.Monomialization.Chart.GaussInvariants

/-!
# Gauss extensions

Lemma 20.2.9(a) and (c) of Volume 10. Let `L` be a subfield of `Ω` and `b` a Gauss element of radius `c > 0` over `L`. Then `trdeg_k L(b) = trdeg_k L + 1`. If no positive power of `c` lies in `|L^×|`, then `rr(L(b)) = rr(L) + 1` and `s(L(b)) = s(L)`; otherwise `rr(L(b)) = rr(L)` and `s(L(b)) = s(L) + 1`. So `cork(L(b)) = cork(L)` when `L` is finitely generated over `k`.

The book proves this from the Gauss property of `b` and Abhyankar's inequality. The same computations are Steps 1 to 3 of Proposition 13.2.4, in `Singularity/Monomialization/Chart/GaussInvariants.lean`, for a Gauss element of radius `|b|`; this file reads them for the radius `c`, which is `|b|` by `Charts.IsGaussTuple.absVal_eq`, and in the two cases of the book.

## Main results

* `Charts.IsGaussTuple.trdeg_adjoinOne`: `trdeg_k L(b) = trdeg_k L + 1`.
* `Charts.IsGaussTuple.ratRank_residueTrdeg_adjoinOne_of_forall`: the case where no positive power of `c` is an absolute value of `L`.
* `Charts.IsGaussTuple.ratRank_residueTrdeg_adjoinOne_of_exists`: the case where some positive power of `c` is an absolute value of `L`.
* `Charts.IsGaussTuple.corank_adjoinOne`: `cork(L(b)) = cork(L)` for `L` finitely generated over `k`.
* `Charts.isGaussTuple_of_isGenericFlow`: Lemma 20.2.9(c), torus flows make `T` a Gauss tuple over `K₀`.
* `Charts.isGaussTuple_of_isTorusFlow`: the same for isometric torus flows and any subfield `K ⊇ K₀(T)` over which `a` is a Gauss tuple of radius `1`.

## Lemma 20.2.9(c)

Let `K = K₀(T_1, ..., T_j)` and `a` a Gauss tuple of radius `1` over `K`, and suppose that for every `i` some generic flow over `(K, a)` is a torus flow for `T_i` over `K₀`. Then `T` is a Gauss tuple of radii `(|T_1|, ..., |T_j|)` over `K₀`. The book argues by induction on a set of variables; this file inducts on the number of variables and splits off `T_0` with `MvPolynomial.finSuccEquiv`. The value `|P(T)| ≤ ‖P‖` is the ultrametric inequality (`Charts.absVal_aeval_le_gaussNorm`), and the induction gives `|P_d| |T|^d ≤ |P(T)|` for every `d` (`Charts.le_absVal_aeval_of_isTorusFlow`). The class of allowed automorphisms only needs to consist of isometric ones, and the hypothesis `trdeg_k K₀ ≤ ℵ₀` of the book is not used.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {b : HahnSeries ℝ κ} {c : ℝ≥0}

namespace IsGaussTuple

variable (h : IsGaussTuple L (fun _ : Unit => b) fun _ => c) (hc : 0 < c)
include h hc

omit hc in
/-- A Gauss element of radius `c` over `L` is a Gauss element of radius `|b|`. -/
theorem absVal_self : IsGaussTuple L (fun _ : Unit => b) fun _ => absVal b := by
  have hbc : absVal b = c := h.absVal_eq ()
  rw [hbc]
  exact h

/-- A Gauss element of positive radius is not `0`. -/
theorem ne_zero : b ≠ 0 := by
  rintro rfl
  have hbc : absVal (0 : HahnSeries ℝ κ) = c := h.absVal_eq ()
  rw [map_zero] at hbc
  exact hc.ne hbc

/-- **Lemma 20.2.9(a), the transcendence degree.** If `b` is a Gauss element of radius `c > 0` over `L`, then `trdeg_k L(b) = trdeg_k L + 1`. -/
theorem trdeg_adjoinOne : Algebra.trdeg k (adjoinOne L b) = Algebra.trdeg k L + 1 :=
  trdeg_adjoinOne_of_transcendental (transcendental_of_isGaussTuple h.absVal_self (h.ne_zero hc))

/-- **Lemma 20.2.9(a), the first case.** If `b` is a Gauss element of radius `c > 0` over `L` and no positive power of `c` is the absolute value of an element of `L`, then `rr(L(b)) = rr(L) + 1` and `s(L(b)) = s(L)`. -/
theorem ratRank_residueTrdeg_adjoinOne_of_forall
    (hno : ∀ m : ℕ, 0 < m → ∀ z ∈ L, absVal z ≠ c ^ m) :
    ratRank (adjoinOne L b) = ratRank L + 1 ∧ residueTrdeg (adjoinOne L b) = residueTrdeg L := by
  have hb := h.ne_zero hc
  have hbc : absVal b = c := h.absVal_eq ()
  have h1 : ∀ g ∈ L, ∀ n : ℤ, absVal (g * b ^ n) = 1 → n = 0 := by
    intro g hg n hgn
    by_contra hn
    rw [map_mul, map_zpow₀, hbc] at hgn
    rcases Int.natAbs_eq n with hn' | hn'
    · rw [hn', zpow_natCast] at hgn
      refine hno n.natAbs (Int.natAbs_pos.2 hn) g⁻¹ (L.inv_mem hg) ?_
      rw [map_inv₀]
      exact inv_eq_of_mul_eq_one_right hgn
    · rw [hn', zpow_neg, zpow_natCast] at hgn
      exact hno n.natAbs (Int.natAbs_pos.2 hn) g hg
        ((mul_inv_eq_one₀ (pow_ne_zero _ hc.ne')).1 hgn)
  exact ⟨ratRank_adjoinOne_of_isGaussTuple h.absVal_self hb h1,
    residueTrdeg_adjoinOne_of_isGaussTuple h.absVal_self hb h1⟩

/-- **Lemma 20.2.9(a), the second case.** If `b` is a Gauss element of radius `c > 0` over `L` and `c^m = |z|` for some `m ≥ 1` and `z ∈ L`, then `rr(L(b)) = rr(L)` and `s(L(b)) = s(L) + 1`. -/
theorem ratRank_residueTrdeg_adjoinOne_of_exists
    (hyes : ∃ m : ℕ, 0 < m ∧ ∃ z ∈ L, absVal z = c ^ m) :
    ratRank (adjoinOne L b) = ratRank L ∧ residueTrdeg (adjoinOne L b) = residueTrdeg L + 1 := by
  have hb := h.ne_zero hc
  have hbc : absVal b = c := h.absVal_eq ()
  rcases case_one_or_case_two (F := L) hb with h1 | ⟨g₀, hg₀, N, hN, hζ, hdvd⟩
  · obtain ⟨m, hm, z, hz, hzc⟩ := hyes
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [map_zero] at hzc
      exact (pow_ne_zero m hc.ne') hzc.symm
    have := h1 z⁻¹ (L.inv_mem hz) m (by
      rw [map_mul, map_zpow₀, zpow_natCast, map_inv₀, hzc, hbc]
      exact inv_mul_cancel₀ (pow_ne_zero m hc.ne'))
    omega
  · exact ⟨ratRank_adjoinOne_of_isGaussTuple_of_absVal_eq_one h.absVal_self hb hg₀ hN hζ,
      residueTrdeg_adjoinOne_of_isGaussTuple_of_dvd h.absVal_self hb hg₀ hN hζ hdvd⟩

/-- **Lemma 20.2.9(a), the corank.** If `L` is finitely generated over `k` and `b` is a Gauss element of radius `c > 0` over `L`, then `cork(L(b)) = cork(L)`. -/
theorem corank_adjoinOne (hL : L.FG) : corank (adjoinOne L b) = corank L := by
  obtain ⟨hr, hs, -⟩ := ratRank_add_residueTrdeg_le hL
  unfold corank
  rw [h.trdeg_adjoinOne hc, toNat_add (trdeg_lt_aleph0_of_fg hL) one_lt_aleph0, one_toNat]
  by_cases hno : ∀ m : ℕ, 0 < m → ∀ z ∈ L, absVal z ≠ c ^ m
  · obtain ⟨h1, h2⟩ := h.ratRank_residueTrdeg_adjoinOne_of_forall hc hno
    rw [h1, h2, toNat_add hr one_lt_aleph0, one_toNat]
    omega
  · push Not at hno
    obtain ⟨h1, h2⟩ := h.ratRank_residueTrdeg_adjoinOne_of_exists hc hno
    rw [h1, h2, toNat_add hs one_lt_aleph0, one_toNat]
    omega

end IsGaussTuple

section TorusFlow

/-- `finSuccEquiv` sends a polynomial in the last `n` of `n + 1` variables to a constant polynomial in the first one. -/
theorem finSuccEquiv_rename_succ {R : Type*} [CommSemiring R] {n : ℕ} (F : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ F) = Polynomial.C F := by
  have h : (MvPolynomial.finSuccEquiv R n).toAlgHom.comp (MvPolynomial.rename Fin.succ) =
      Polynomial.CAlgHom :=
    MvPolynomial.algHom_ext fun j => by simp [MvPolynomial.finSuccEquiv_X_succ]
  exact DFunLike.congr_fun h F

/-- The value of `P` at `T`, sorted by the powers of `T_0`: `P(T) = ∑_m F_m(T_1, ..., T_n) T_0^m`, where the `F_m` are the coefficients of `P` as a polynomial in `Y_0`. -/
theorem aeval_eq_sum_finSuccEquiv {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {n : ℕ} (T : Fin (n + 1) → S) (P : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.aeval T P =
      ∑ m ∈ Finset.range ((MvPolynomial.finSuccEquiv R n P).natDegree + 1),
        MvPolynomial.aeval (Fin.tail T) ((MvPolynomial.finSuccEquiv R n P).coeff m) * T 0 ^ m := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = MvPolynomial.finSuccEquiv R n P := ⟨_, rfl⟩
  have hP : P = (MvPolynomial.finSuccEquiv R n).symm Q := by
    rw [hQ, AlgEquiv.symm_apply_apply]
  have h1 : ∀ F, (MvPolynomial.finSuccEquiv R n).symm (Polynomial.C F) = MvPolynomial.rename Fin.succ F :=
    fun F => by rw [← finSuccEquiv_rename_succ, AlgEquiv.symm_apply_apply]
  have h2 : (MvPolynomial.finSuccEquiv R n).symm Polynomial.X = MvPolynomial.X 0 := by
    rw [← MvPolynomial.finSuccEquiv_X_zero, AlgEquiv.symm_apply_apply]
  rw [← hQ]
  conv_lhs => rw [hP, Q.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, h1, h2, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
  rfl

variable {K₀ K : IntermediateField k (HahnSeries ℝ κ)}

/-- If `K₀ ⊆ K` and `T_i ∈ K` for every `i`, then `F(T) ∈ K` for every polynomial `F` over `K₀`. -/
theorem aeval_mem_of_le (hK : K₀ ≤ K) {ι : Type*} {T : ι → HahnSeries ℝ κ} (hT : ∀ i, T i ∈ K)
    (F : MvPolynomial ι K₀) : MvPolynomial.aeval T F ∈ K := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact hK a.2
  | add p q hp hq =>
    rw [map_add]
    exact K.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact K.mul_mem hp (hT i)

/-- A ring automorphism `g` of `Ω` that fixes `K₀` and each `T_i` fixes `F(T)` for every polynomial `F` over `K₀`. -/
theorem aeval_eq_of_fixes {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : ∀ f ∈ K₀, g f = f)
    {ι : Type*} {T : ι → HahnSeries ℝ κ} (hT : ∀ i, g (T i) = T i) (F : MvPolynomial ι K₀) :
    g (MvPolynomial.aeval T F) = MvPolynomial.aeval T F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact hg _ a.2
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, hT]

/-- If `α` is a Gauss element of radius `1` over `K` and `β_0, ..., β_{M-1} ∈ K`, then `|β_m| ≤ |∑_i β_i (1 + α)^i|` for every `m < M`. This is the step of the proof of Lemma 20.2.9(c) that uses Lemma 20.2.9(b): with `Ψ = ∑_i β_i Z^i`, the value is `Ψ(Z + 1)` at `α`, of absolute value `‖Ψ(Z + 1)‖ = ‖Ψ‖`. -/
theorem absVal_le_absVal_sum_mul_one_add_pow {α : HahnSeries ℝ κ}
    (hα : IsGaussTuple K (fun _ : Unit => α) fun _ => 1) {β : ℕ → HahnSeries ℝ κ}
    (hβ : ∀ i, β i ∈ K) {M m : ℕ} (hm : m < M) :
    absVal (β m) ≤ absVal (∑ i ∈ Finset.range M, β i * (1 + α) ^ i) := by
  classical
  let Ψ : MvPolynomial Unit K :=
    ∑ i ∈ Finset.range M, MvPolynomial.monomial (Finsupp.single () i) ⟨β i, hβ i⟩
  let Ψ' := MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C ((fun _ : Unit => (1 : K)) i)) Ψ
  have hval : MvPolynomial.aeval (fun _ : Unit => α) Ψ' = ∑ i ∈ Finset.range M, β i * (1 + α) ^ i := by
    simp only [Ψ', Ψ, MvPolynomial.aeval_bind₁, map_add, MvPolynomial.aeval_X, map_one, map_sum,
      MvPolynomial.aeval_monomial, Finsupp.prod_single_index, pow_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm α 1]
    rfl
  have hcoeff : Ψ.coeff (Finsupp.single () m) = ⟨β m, hβ m⟩ := by
    simp [Ψ, MvPolynomial.coeff_monomial, (Finsupp.single_injective ()).eq_iff,
      hm]
  have hG : absVal (MvPolynomial.aeval (fun _ : Unit => α) Ψ') = gaussNorm Ψ' fun _ => 1 := hα Ψ'
  have h := coeff_mul_le_gaussNorm Ψ (fun _ => 1) (Finsupp.single () m)
  rw [hcoeff, Finsupp.prod_single_index (h := fun _ e => (1 : ℝ≥0) ^ e) (pow_zero _), one_pow, mul_one,
    ← gaussNorm_bind₁_add (c := fun _ => 1) (e := fun _ => (1 : K)) (fun _ => by simp) Ψ] at h
  rw [← hval, hG]
  exact h

/-- The induction of the proof of Lemma 20.2.9(c): under its hypotheses, every term `P_d T^d` of a polynomial `P` over `K₀` has `|P_d| |T|^d ≤ |P(T)|`. The induction is on the number of variables, splitting off `T_0` with `MvPolynomial.finSuccEquiv`; the torus flow for `T_0` gives `|F_m(T_1, ..., T_n)| |T_0|^m ≤ |P(T)|` for the coefficients `F_m` of `P` in `Y_0`. -/
theorem le_absVal_aeval_of_isTorusFlow (hK : K₀ ≤ K) {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    (ha : IsGaussTuple K a fun _ => 1) :
    ∀ {n : ℕ} (T : Fin n → HahnSeries ℝ κ), (∀ i, T i ∈ K) →
      (∀ i, ∃ g, IsIsometric g ∧ IsTorusFlow K₀ T i a g) →
      ∀ (P : MvPolynomial (Fin n) K₀) (d : Fin n →₀ ℕ),
        absVal (P.coeff d : HahnSeries ℝ κ) * (d.prod fun i e => absVal (T i) ^ e) ≤
          absVal (MvPolynomial.aeval T P) := by
  intro n
  induction n with
  | zero =>
    intro T _ _ P d
    rw [Subsingleton.elim d 0, Finsupp.prod_zero_index, mul_one]
    conv_rhs => rw [P.eq_C_of_isEmpty, MvPolynomial.aeval_C]
    exact le_rfl
  | succ n ih =>
    intro T hT hg P d
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = MvPolynomial.finSuccEquiv K₀ n P := ⟨_, rfl⟩
    have hsum := aeval_eq_sum_finSuccEquiv T P
    rw [← hQ] at hsum
    have hT' : ∀ i, Fin.tail T i ∈ K := fun i => hT i.succ
    have hg' : ∀ i, ∃ g, IsIsometric g ∧ IsTorusFlow K₀ (Fin.tail T) i a g := fun i => by
      obtain ⟨g, hgi, h1, h2, h3⟩ := hg i.succ
      exact ⟨g, hgi, h1, h2, fun i' hi' => h3 i'.succ fun h => hi' (Fin.succ_injective _ h)⟩
    have hcoeff : P.coeff d = (Q.coeff (d 0)).coeff (Finsupp.tail d) := by
      rw [hQ, MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    have hprod : (d.prod fun i e => absVal (T i) ^ e) =
        absVal (T 0) ^ d 0 * (Finsupp.tail d).prod fun i e => absVal (Fin.tail T i) ^ e := by
      rw [Finsupp.prod_fintype d (fun i e => absVal (T i) ^ e) fun _ => pow_zero _,
        Finsupp.prod_fintype (Finsupp.tail d) (fun i e => absVal (Fin.tail T i) ^ e)
          fun _ => pow_zero _, Fin.prod_univ_succ]
      rfl
    obtain ⟨g, hgi, hfix, ⟨l, hl⟩, hothers⟩ := hg 0
    have hα : IsGaussTuple K (fun _ : Unit => a l) fun _ => 1 :=
      ha.comp (f := fun _ : Unit => l) fun x y _ => Subsingleton.elim x y
    have hgP : g (MvPolynomial.aeval T P) = ∑ m ∈ Finset.range (Q.natDegree + 1),
        MvPolynomial.aeval (Fin.tail T) (Q.coeff m) * T 0 ^ m * (1 + a l) ^ m := by
      rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_pow,
        aeval_eq_of_fixes (T := Fin.tail T) hfix (fun i => hothers i.succ (Fin.succ_ne_zero i)),
        hl, mul_pow, mul_assoc]
    by_cases hd : d 0 < Q.natDegree + 1
    · have hb := absVal_le_absVal_sum_mul_one_add_pow hα
        (β := fun m => MvPolynomial.aeval (Fin.tail T) (Q.coeff m) * T 0 ^ m)
        (fun m => K.mul_mem (aeval_mem_of_le hK hT' _) (K.pow_mem (hT 0) m)) hd
      simp only [map_mul, map_pow] at hb
      rw [← hgP, hgi] at hb
      rw [hcoeff, hprod, mul_left_comm]
      refine le_trans (mul_le_mul_right (ih _ hT' hg' _ _) _) ?_
      rw [mul_comm]
      exact hb
    · have h0 : Q.coeff (d 0) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hcoeff, h0]
      simp

/-- **Lemma 20.2.9(c)**, for isometric torus flows. Let `K₀ ⊆ K` be subfields with `T_1, ..., T_j ∈ K`, and `a` a Gauss tuple of radius `1` over `K`. If for every `i` some isometric automorphism of `Ω` is a torus flow for `T_i` over `K₀`, then `T` is a Gauss tuple of radii `(|T_1|, ..., |T_j|)` over `K₀`. -/
theorem isGaussTuple_of_isTorusFlow (hK : K₀ ≤ K) {j N : ℕ} {T : Fin j → HahnSeries ℝ κ}
    (hT : ∀ i, T i ∈ K) {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple K a fun _ => 1)
    (hg : ∀ i, ∃ g, IsIsometric g ∧ IsTorusFlow K₀ T i a g) :
    IsGaussTuple K₀ T fun i => absVal (T i) := fun P =>
  le_antisymm (absVal_aeval_le_gaussNorm (fun _ => le_rfl) P)
    (Finset.sup_le fun d _ => le_absVal_aeval_of_isTorusFlow hK ha T hT hg P d)

/-- **Lemma 20.2.9(c).** Let `K = K₀(T_1, ..., T_j)` and `a` a Gauss tuple of radius `1` over `K`. If for every `i` some generic flow over `(K, a)`, for a class of isometric automorphisms, is a torus flow for `T_i` over `K₀`, then `T` is a Gauss tuple of radii `(|T_1|, ..., |T_j|)` over `K₀`. The hypothesis `trdeg_k K₀ ≤ ℵ₀` of the book is not used. -/
theorem isGaussTuple_of_isGenericFlow {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hG : ∀ g, G g → IsIsometric g) {j N : ℕ} {T : Fin j → HahnSeries ℝ κ}
    {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple (adjoinTuple K₀ T) a fun _ => 1)
    (hg : ∀ i, ∃ g, IsGenericFlow G (adjoinTuple K₀ T) a g ∧ IsTorusFlow K₀ T i a g) :
    IsGaussTuple K₀ T fun i => absVal (T i) :=
  isGaussTuple_of_isTorusFlow (fun _ hx => IntermediateField.subset_adjoin k _ (Or.inl hx))
    (fun i => IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)) ha
    fun i => (hg i).imp fun _ h => ⟨hG _ h.1.1, h.2⟩

end TorusFlow

end Singularity.Charts
