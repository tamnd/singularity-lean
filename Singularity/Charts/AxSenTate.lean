/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussEmbedding
import Singularity.Charts.GaussFlow
import Singularity.Charts.Henselization
import Singularity.Charts.LargeExtension
import Singularity.Monomialization.OneVariable.Barycentre
import Singularity.Monomialization.OneVariable.Henselian

/-!
# The theorem of Ax, Sen and Tate in characteristic `p`

Theorem 5.3.7 of Volume 10 of the handbook. Let `M` be a subfield of `Ω = κ((t^ℝ))` with
`trdeg_k M ≤ ℵ₀`, let `τ ∈ Ω` and `r ≥ 0`, and assume that `|g(τ) - τ| ≤ r` for every isometric
automorphism `g` of `Ω` that fixes `M` pointwise. Then `dist(τ, M^perf) ≤ r`, where `M^perf` is the
perfect closure of `M` in `Ω`. With the converse inequality this says that `dist(τ, M^perf)` is
the supremum of `|g(τ) - τ|` over these automorphisms.

The isometric automorphisms come from (I1), Theorem 5.2.5(b)
(`Charts.exists_isIsometric_of_trdeg_le`), so the theorem carries the two named inputs of (I1):
Kaplansky's uniqueness theorem and the conjugation theorem.

## Main results

* `Charts.mem_limitClosure_of_pow_mem`: Step 3, the closure of a field that is closed under `p`-th
  roots is closed under `p`-th roots.
* `Charts.not_isOpenDiscWitness_of_pow_mem`: Step 5, over a field closed under `p`-th roots no
  monic polynomial has all its roots in `D^-(U, dist(U, E))`. Example 5.3.8 uses this.
* `Charts.isConjRoot_of_isConjRoot_inf`: Step 4, the algebra. If `A` is algebraically closed in
  `Ω`, two elements conjugate over `A ∩ D` are conjugate over `D`.
* `Charts.exists_isIsometricEmbedding_adjoinOne_of_isConjRoot`: Step 4, a conjugate `α'` of `α`
  over a henselian field `D ⊇ H` gives an isometric `H`-embedding of `H(α)` with `α ↦ α'`.
* `Charts.distance_algebraicClosure_le`: Step 1, `dist(τ, M̄) ≤ r`.
* `Charts.distance_perfectClosure_le`: **Theorem 5.3.7**.
* `Charts.absVal_sub_le_distance_perfectClosure` and `Charts.isLUB_distance_perfectClosure`: the
  converse inequality, and `dist(τ, M^perf) = sup_g |g(τ) - τ|`.

## The proof

The proof follows the book. The algebraic closure `M̄` of `M` in `Ω` is
`(algebraicClosure M Ω).restrictScalars k`, the perfect closure is
`(perfectClosure M Ω).restrictScalars k`, and the closure `Ĉ` of `C = M^perf` is
`Charts.limitClosure C`.

Step 1 moves `τ` by an element `z` with `r < |z| < dist(τ, M̄)`. Every polynomial over `M̄` splits
over `M̄`, so `|P(τ + z)| = |P(τ)|`, and `τ ↦ τ + z` is an isometric `M̄`-embedding of `M̄(τ)`
(`Charts.exists_isIsometricEmbedding_adjoinTuple_of_algebraicIndependent`), which (I1) extends.

Step 4 works with the closure `Ĉ`, which is henselian (`isHenselianIn_of_isClosed`), and with
`H = M̄ ∩ Ĉ`. Conjugates of `α` over `H` are conjugates over `Ĉ`, because the minimal polynomial of
`α` over `Ĉ` has its roots in `M̄`, hence its coefficients in `M̄ ∩ Ĉ = H`. Over the henselian field
`Ĉ` every embedding of `Ĉ(α)` is isometric (`absVal_algHom_apply_of_isHenselianIn`); this replaces
the book's appeal to the unique extension of a complete absolute value.

Step 5 is the Frobenius barycentre (`exists_frobeniusBarycentre`) over the field `H`, which is
closed under `p`-th roots in `Ω`.

## The choices

The book takes `r > 0`. The proof works for every `r ≥ 0`, so `r` is any element of `ℝ≥0`.

The book says that `H` is perfect. Here this is the statement that every `y ∈ Ω` with `y^p ∈ H`
lies in `H`, which is what Step 5 uses.
-/

open NNReal Cardinal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Roots

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Theorem 5.3.7, Step 3.** Let `F` be a subfield of `Ω` that is closed under `p`-th roots in
`Ω`. Then its closure `F̄` is closed under `p`-th roots: if `y^p ∈ F̄`, then `y ∈ F̄`. For `c ∈ F`
with `|y^p - c| < ε^p` the `p`-th root `d` of `c` is in `F`, and `|y - d|^p = |y^p - c|`. -/
theorem mem_limitClosure_of_pow_mem {p : ℕ} [Fact p.Prime] [CharP (HahnSeries ℝ κ) p]
    {F : IntermediateField k (HahnSeries ℝ κ)}
    (hF : ∀ y : HahnSeries ℝ κ, y ^ p ∈ F → y ∈ F) {y : HahnSeries ℝ κ}
    (hy : y ^ p ∈ limitClosure F) : y ∈ limitClosure F := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  intro ε hε
  obtain ⟨c, hc, hyc⟩ := hy (ε ^ p) (pow_pos hε p)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hp
  refine ⟨d, hF d (by rw [hd]; exact hc), lt_of_pow_lt_pow_left₀ p zero_le ?_⟩
  rwa [← map_pow, sub_pow_char, hd]

/-- **Theorem 5.3.7, Step 5.** Let `p` be a prime, the characteristic exponent of `k`, and let `E`
be a subfield of `Ω` that is closed under `p`-th roots in `Ω`. Then there is no open disc witness
for `U` over `E`: no monic polynomial over `E` has all its roots in `D^-(U, dist(U, E))` with
`dist(U, E) > 0`. The Frobenius barycentre (Theorem 5.3.6(b)) gives `b ∈ E` with
`|U^q - b| < dist(U, E)^q`, `q = p^j`; the `q`-th root `b₁` of `b` is in `E`, and
`|U - b₁|^q = |U^q - b|`, which contradicts the definition of the distance. -/
theorem not_isOpenDiscWitness_of_pow_mem (p : ℕ) [ExpChar k p] (hp : p.Prime)
    {E : IntermediateField k (HahnSeries ℝ κ)} (hE : ∀ y : HahnSeries ℝ κ, y ^ p ∈ E → y ∈ E)
    {U : HahnSeries ℝ κ} {g : E[X]} : ¬ IsOpenDiscWitness E U g := by
  intro hw
  have : ExpChar (HahnSeries ℝ κ) p :=
    expChar_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  obtain ⟨j, m, hm, hdeg⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.one_le_iff_ne_zero.1 hw.2.2.1) p hp.ne_one
  obtain ⟨b, hb, hbU⟩ := exists_frobeniusBarycentre p hw hdeg hm
  have hE' : ∀ n : ℕ, ∀ y : HahnSeries ℝ κ, y ^ p ^ n ∈ E → y ∈ E := by
    intro n
    induction n with
    | zero => intro y hy; rwa [pow_zero, pow_one] at hy
    | succ n ih => intro y hy; exact ih y (hE _ (by rwa [← pow_mul, ← pow_succ]))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq b (pow_pos hp.pos j)
  have hyE : y ∈ E := hE' j y (by rw [hy]; exact hb)
  have hlt : absVal (U - y) ^ p ^ j < distance E U ^ p ^ j := by
    rwa [← map_pow, sub_pow_expChar_pow, hy]
  exact absurd (lt_of_pow_lt_pow_left₀ (p ^ j) zero_le hlt) (not_lt.2 (distance_le hyE))

/-- **Theorem 5.3.7, Step 4, the algebra.** Let `A` be a subfield of `Ω` that is algebraically
closed in `Ω`, let `D` be a subfield, and let `γ` be integral over `F = A ∩ D`. Then every
conjugate of `γ` over `F` is a conjugate of `γ` over `D`. The minimal polynomial `g` of `γ` over
`D` divides that over `F`, so its roots are algebraic over `F ⊆ A` and lie in `A`; its coefficients
are sums of products of the roots, so they lie in `A ∩ D = F`. So the minimal polynomial of `γ`
over `F` divides `g`. -/
theorem isConjRoot_of_isConjRoot_inf {A D : IntermediateField k (HahnSeries ℝ κ)}
    (hA : ∀ x : HahnSeries ℝ κ, IsAlgebraic A x → x ∈ A) {γ β : HahnSeries ℝ κ}
    (hγ : IsIntegral (A ⊓ D : IntermediateField k (HahnSeries ℝ κ)) γ)
    (h : IsConjRoot (A ⊓ D : IntermediateField k (HahnSeries ℝ κ)) γ β) : IsConjRoot D γ β := by
  classical
  set F : IntermediateField k (HahnSeries ℝ κ) := A ⊓ D with hF
  have hFD : F ≤ D := inf_le_right
  have hFA : F ≤ A := inf_le_left
  have hγD : IsIntegral D γ := (isAlgebraic_of_le hFD hγ.isAlgebraic).isIntegral
  let _ : Algebra F D := (IntermediateField.inclusion hFD).toAlgebra
  have : IsScalarTower F D (HahnSeries ℝ κ) := .of_algebraMap_eq fun _ => rfl
  -- The roots of the minimal polynomial over `D` lie in `A`.
  have hroots : ∀ r ∈ ((minpoly D γ).map (algebraMap D (HahnSeries ℝ κ))).roots, r ∈ A := by
    intro r hr
    have hr0 : aeval r (minpoly D γ) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (mem_roots'.1 hr).2
    obtain ⟨q, hq⟩ := minpoly.dvd_map_of_isScalarTower F D γ
    have h1 : aeval r (minpoly F γ) = 0 := by
      rw [← aeval_map_algebraMap D, hq, map_mul, hr0, zero_mul]
    exact hA r (isAlgebraic_of_le hFA ⟨minpoly F γ, minpoly.ne_zero hγ, h1⟩)
  -- So its coefficients lie in `A`.
  have hmon : ((minpoly D γ).map (algebraMap D (HahnSeries ℝ κ))).Monic :=
    (minpoly.monic hγD).map _
  have hGA : (minpoly D γ).map (algebraMap D (HahnSeries ℝ κ)) ∈
      lifts (algebraMap A (HahnSeries ℝ κ)) := by
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
      IsAlgClosed.card_roots_eq_natDegree, lifts_iff_liftsRing]
    refine Subring.multiset_prod_mem _ _ fun q hq => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    refine Subring.sub_mem _ ?_ ?_ <;> rw [← lifts_iff_liftsRing]
    · exact X_mem_lifts _
    · exact C_mem_lifts _ (⟨r, hroots r hr⟩ : A)
  -- And in `A ∩ D = F`.
  have hGF : (minpoly D γ).map (algebraMap D (HahnSeries ℝ κ)) ∈
      lifts (algebraMap F (HahnSeries ℝ κ)) := by
    rw [lifts_iff_coeff_lifts] at hGA ⊢
    intro i
    obtain ⟨x, hx⟩ := hGA i
    refine ⟨⟨((minpoly D γ).map (algebraMap D (HahnSeries ℝ κ))).coeff i,
      IntermediateField.mem_inf.2 ⟨?_, ?_⟩⟩, rfl⟩
    · rw [← hx]
      exact x.2
    · rw [coeff_map]
      exact ((minpoly D γ).coeff i).2
  obtain ⟨g', hg'⟩ := (mem_lifts _).1 hGF
  have hg'γ : aeval γ g' = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hg', ← eval₂_eq_eval_map, ← aeval_def]
    exact minpoly.aeval D γ
  obtain ⟨q, hq⟩ := minpoly.dvd F γ hg'γ
  have hβ : aeval β g' = 0 := by
    rw [hq, map_mul, h.aeval_eq_zero, zero_mul]
  refine isConjRoot_of_aeval_eq_zero hγD ?_
  rw [aeval_def, eval₂_eq_eval_map, ← hg', ← eval₂_eq_eval_map, ← aeval_def]
  exact hβ

/-- **Theorem 5.3.7, Step 4, the embedding.** Let `D` be a henselian subfield of `Ω`, `H ⊆ D` a
subfield, `α` integral over `D` and `α'` a conjugate of `α` over `D`. Then there is an isometric
embedding `σ` of `H(α)` into `Ω` that fixes `H` and sends `α` to `α'`. It is the restriction of the
`D`-embedding of `D(α)` with `α ↦ α'`, which is isometric because `D` is henselian. -/
theorem exists_isIsometricEmbedding_adjoinOne_of_isConjRoot
    {D H : IntermediateField k (HahnSeries ℝ κ)} (hD : IsHenselianIn absVal D) (hHD : H ≤ D)
    {α α' : HahnSeries ℝ κ} (hα : IsIntegral D α) (h : IsConjRoot D α α') :
    ∃ σ : adjoinOne H α →+* HahnSeries ℝ κ, IsIsometricEmbedding σ ∧
      (∀ x : H, σ ⟨x, le_adjoinOne H α x.2⟩ = x) ∧ σ ⟨α, mem_adjoinOne_self⟩ = α' := by
  set L := IntermediateField.adjoin D {α}
  have : Algebra.IsAlgebraic D L := IntermediateField.isAlgebraic_adjoin_simple hα
  let φ : L →ₐ[D] HahnSeries ℝ κ := (IntermediateField.algHomAdjoinIntegralEquiv D hα).symm
    ⟨α', mem_aroots'.2 ⟨Polynomial.map_ne_zero (minpoly.ne_zero hα), h.aeval_eq_zero⟩⟩
  have hle : adjoinOne H α ≤ L.restrictScalars k := by
    rw [adjoinOne, adjoinTuple, IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨_, rfl⟩)
    · exact (IntermediateField.mem_restrictScalars k).2 (L.algebraMap_mem ⟨x, hHD hx⟩)
    · exact (IntermediateField.mem_restrictScalars k).2
        (IntermediateField.mem_adjoin_simple_self D α)
  let e : adjoinOne H α →+* L :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨(φ : L →+* HahnSeries ℝ κ).comp e,
    fun x => absVal_algHom_apply_of_isHenselianIn hD φ (e x), fun x => ?_, ?_⟩
  · have h1 : e ⟨x, le_adjoinOne H α x.2⟩ = algebraMap D L ⟨x, hHD x.2⟩ := Subtype.ext rfl
    rw [RingHom.comp_apply, h1, RingHom.coe_coe, AlgHom.commutes]
    rfl
  · have h1 : e ⟨α, mem_adjoinOne_self⟩ = IntermediateField.AdjoinSimple.gen D α :=
      Subtype.ext rfl
    rw [RingHom.comp_apply, h1, RingHom.coe_coe]
    exact IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen D hα _

end Roots

/-- A polynomial over `A` evaluated at `x`, read as a polynomial in one variable. -/
private theorem aeval_const_eq {A : IntermediateField k (HahnSeries ℝ κ)}
    (x : HahnSeries ℝ κ) (P : MvPolynomial Unit A) :
    MvPolynomial.aeval (fun _ => x) P =
      Polynomial.aeval x (MvPolynomial.uniqueAlgEquiv A Unit P) := by
  rw [MvPolynomial.aeval_def, Polynomial.aeval_def, MvPolynomial.eval₂_const_uniqueAlgEquiv]

variable (hK : Monomialization.KaplanskyUniqueness.{u}) (hC : ConjugationTheorem.{u})
  [IsAlgClosed κ] (h0 : ℵ₀ < Algebra.trdeg k κ)
  (h1 : #k < Algebra.trdeg k κ) {M : IntermediateField k (HahnSeries ℝ κ)}
  (hM : Algebra.trdeg k M ≤ ℵ₀) {τ : HahnSeries ℝ κ} {r : ℝ≥0}

include hK hC h0 h1 hM

/-- **Theorem 5.3.7, Step 1.** Under the hypotheses of Theorem 5.3.7, `dist(τ, M̄) ≤ r` for the
algebraic closure `M̄` of `M` in `Ω`. If `dist(τ, M̄) > d' > r`, then `z = t^{-log d'}` has
`|z| = d'` by (I2), and `|P(τ + z)| = |P(τ)|` for every polynomial `P` over `M̄`, since `P` is a
product of linear factors over `M̄` and `|τ + z - c| = |τ - c|` for `c ∈ M̄`. So `τ ↦ τ + z` is an
isometric `M̄`-embedding of `M̄(τ)`, and (I1) extends it to an isometric automorphism `g` with
`|g(τ) - τ| = d' > r`. -/
theorem distance_algebraicClosure_le
    (p : ℕ) [Fact p.Prime] [CharP κ p]
    (h : ∀ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g → (∀ m ∈ M, g m = m) →
      absVal (g τ - τ) ≤ r) :
    distance ((algebraicClosure M (HahnSeries ℝ κ)).restrictScalars k) τ ≤ r := by
  set A := (algebraicClosure M (HahnSeries ℝ κ)).restrictScalars k with hA
  have hmemA : ∀ x, x ∈ A ↔ IsAlgebraic M x := fun x => by
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
  have hMA : M ≤ A := le_algebraicClosure_restrictScalars M
  have hAalg : ∀ y ∈ A, IsAlgebraic M y := fun y hy => (hmemA y).1 hy
  by_contra hlt
  push Not at hlt
  obtain ⟨d', hrd', hd'⟩ := exists_between hlt
  have hd'0 : 0 < d' := (zero_le).trans_lt hrd'
  set z : HahnSeries ℝ κ := HahnSeries.single (-Real.log d') 1
  have hz : absVal z = d' := absVal_single_neg_log hd'0
  have hfar : ∀ c ∈ A, d' < absVal (τ - c) := fun c hc => hd'.trans_le (distance_le hc)
  have hshift : ∀ c ∈ A, absVal (τ + z - c) = absVal (τ - c) := by
    intro c hc
    rw [show τ + z - c = (τ - c) + z by ring]
    exact Valuation.map_add_eq_of_lt_left _ (by rw [hz]; exact hfar c hc)
  have htr : Transcendental A τ := by
    intro halg
    have := hfar τ ((hmemA τ).2 (isAlgebraic_trans hMA hAalg halg))
    rw [sub_self, map_zero] at this
    exact absurd this (not_lt.2 zero_le)
  -- `|Q(τ + z)| = |Q(τ)|` for every polynomial `Q` over `A`.
  have huni : ∀ Q : A[X], absVal (Polynomial.aeval (τ + z) Q) = absVal (Polynomial.aeval τ Q) := by
    intro Q
    have hroots : ∀ c ∈ (Q.map (algebraMap A (HahnSeries ℝ κ))).roots, c ∈ A := by
      intro c hc
      have hQ : Q ≠ 0 := fun h0 => by
        rw [h0, Polynomial.map_zero, roots_zero] at hc
        exact Multiset.notMem_zero c hc
      have hc0 : aeval c Q = 0 := by
        rw [aeval_def, eval₂_eq_eval_map]
        exact (mem_roots'.1 hc).2
      exact (hmemA c).2 (isAlgebraic_trans hMA hAalg ⟨Q, hQ, hc0⟩)
    have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q.map (algebraMap A (HahnSeries ℝ κ))))
    have hx : ∀ x, Polynomial.aeval x Q = (Q.map (algebraMap A (HahnSeries ℝ κ))).leadingCoeff *
        ((Q.map (algebraMap A (HahnSeries ℝ κ))).roots.map fun c => x - c).prod := by
      intro x
      conv_lhs => rw [aeval_def, eval₂_eq_eval_map, ← hsplit]
      simp [eval_multiset_prod]
    rw [hx, hx, map_mul, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    exact congrArg _ (congrArg Multiset.prod
      (Multiset.map_congr rfl fun c hc => hshift c (hroots c hc)))
  obtain ⟨σ₁, hσ₁, hσ₁A, hσ₁τ⟩ := exists_isIsometricEmbedding_adjoinTuple_of_algebraicIndependent
    (F := A) (σ := algebraMap A (HahnSeries ℝ κ)) (a := fun _ : Unit => τ)
    (a' := fun _ => τ + z) (algebraicIndependent_unique_type_iff.2 htr) fun P => by
      change absVal (MvPolynomial.aeval (fun _ => τ + z) P) = _
      rw [aeval_const_eq, aeval_const_eq, huni]
  have hAtr : Algebra.trdeg k A ≤ ℵ₀ := (trdeg_eq_of_isAlgebraic hMA hAalg).trans_le hM
  obtain ⟨g, hg, hgσ⟩ := exists_isIsometric_of_trdeg_le (p := p) hK hC h0 h1
    (trdeg_adjoinTuple_le_aleph0 hAtr (fun _ : Unit => τ)) hσ₁
  have hgτ : g τ = τ + z := (hgσ _).trans (hσ₁τ ())
  have hgM : ∀ m ∈ M, g m = m := fun m hm =>
    (hgσ ⟨m, IntermediateField.subset_adjoin k _ (Or.inl (hMA hm))⟩).trans (hσ₁A ⟨m, hMA hm⟩)
  have := h g hg hgM
  rw [hgτ, add_sub_cancel_left, hz] at this
  exact absurd this (not_le.2 hrd')

/-- **Theorem 5.3.7 (Ax, Sen and Tate in characteristic `p`)** (Volume 10), under the named inputs
of (I1): Kaplansky's uniqueness theorem and the conjugation theorem. Let `κ` be algebraically
closed of characteristic `p` with `trdeg_k κ > ℵ₀` and `trdeg_k κ > #k`, let `M` be a subfield of
`Ω` with `trdeg_k M ≤ ℵ₀`, let `τ ∈ Ω` and `r ≥ 0`, and assume that `|g(τ) - τ| ≤ r` for every
isometric automorphism `g` of `Ω` that fixes `M` pointwise. Then `dist(τ, M^perf) ≤ r`.

Step 1 gives `α ∈ M̄` with `|τ - α| < r''` for any `r'' > r`. Every conjugate `α'` of `α` over
`H = M̄ ∩ Ĉ`, `Ĉ` the closure of `M^perf`, is a conjugate over the henselian field `Ĉ`, so it is
`g(α)` for an isometric automorphism `g` fixing `H ⊇ M`, and `|α' - α| < r''`. The field `H` is
closed under `p`-th roots, so the Frobenius barycentre gives `dist(α, H) < r''`, and since `H ⊆ Ĉ`,
`dist(τ, M^perf) < r''`. -/
theorem distance_perfectClosure_le
    (p : ℕ) [Fact p.Prime] [CharP κ p]
    (h : ∀ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g → (∀ m ∈ M, g m = m) →
      absVal (g τ - τ) ≤ r) :
    distance ((perfectClosure M (HahnSeries ℝ κ)).restrictScalars k) τ ≤ r := by
  have hp : p.Prime := Fact.out
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have : CharP k p := (RingHom.charP_iff (algebraMap k κ) (algebraMap k κ).injective p).mpr ‹_›
  have : ExpChar k p := ExpChar.prime hp
  have : ExpChar M p := expChar_of_injective_algebraMap (algebraMap k M).injective p
  set A := (algebraicClosure M (HahnSeries ℝ κ)).restrictScalars k with hA
  set C := (perfectClosure M (HahnSeries ℝ κ)).restrictScalars k with hC'
  set H : IntermediateField k (HahnSeries ℝ κ) := A ⊓ limitClosure C with hH
  have hmemA : ∀ x, x ∈ A ↔ IsAlgebraic M x := fun x => by
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
  have hMA : M ≤ A := le_algebraicClosure_restrictScalars M
  have hAalg : ∀ y ∈ A, IsAlgebraic M y := fun y hy => (hmemA y).1 hy
  have hAclosed : ∀ x, IsAlgebraic A x → x ∈ A := fun x hx =>
    (hmemA x).2 (isAlgebraic_trans hMA hAalg hx)
  have hmemC : ∀ x, x ∈ C ↔ ∃ n : ℕ, x ^ p ^ n ∈ M := fun x => by
    rw [IntermediateField.mem_restrictScalars, mem_perfectClosure_iff_pow_mem p]
    exact ⟨fun ⟨n, y, hy⟩ => ⟨n, hy ▸ y.2⟩, fun ⟨n, hn⟩ => ⟨n, ⟨_, hn⟩, rfl⟩⟩
  have hMC : M ≤ C := fun x hx => (hmemC x).2 ⟨0, by rwa [pow_zero, pow_one]⟩
  have hCroot : ∀ y : HahnSeries ℝ κ, y ^ p ∈ C → y ∈ C := fun y hy => by
    obtain ⟨n, hn⟩ := (hmemC _).1 hy
    exact (hmemC y).2 ⟨n + 1, by rwa [pow_succ', pow_mul]⟩
  have hHA : H ≤ A := inf_le_left
  have hHC : H ≤ limitClosure C := inf_le_right
  have hMH : M ≤ H := le_inf hMA ((hMC).trans (le_limitClosure C))
  have hHroot : ∀ y : HahnSeries ℝ κ, y ^ p ∈ H → y ∈ H := fun y hy =>
    IntermediateField.mem_inf.2
      ⟨(hmemA y).2 ((hmemA _).1 (hHA hy) |>.of_pow hp.pos),
        mem_limitClosure_of_pow_mem hCroot (hHC hy)⟩
  have hHtr : Algebra.trdeg k H ≤ ℵ₀ :=
    (trdeg_eq_of_isAlgebraic hMH fun y hy => hAalg y (hHA hy)).trans_le hM
  have hĈ : IsHenselianIn absVal (limitClosure C) :=
    isHenselianIn_of_isClosed fun z hz => limitClosure_le le_rfl hz
  have h1' := distance_algebraicClosure_le hK hC h0 h1 hM p h
  refine le_of_forall_gt_imp_ge_of_dense fun r'' hr'' => ?_
  have hr''0 : 0 < r'' := (zero_le).trans_lt hr''
  -- Step 2: an algebraic approximation `α` of `τ`, moved by less than `r''`.
  obtain ⟨α, hαA, hτα⟩ := exists_lt_of_distance_lt (h1'.trans_lt hr'')
  have hmove : ∀ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g →
      (∀ m ∈ M, g m = m) → absVal (g α - α) < r'' := by
    intro g hg hgM
    have e1 : absVal (g α - g τ) = absVal (τ - α) := by
      rw [← map_sub, hg, Valuation.map_sub_swap]
    rw [show g α - α = (g α - g τ) + (g τ - τ) + (τ - α) by ring]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ((Valuation.map_add _ _ _).trans_lt
      (max_lt ?_ ((h g hg hgM).trans_lt hr''))) hτα)
    rw [e1]
    exact hτα
  -- Step 4: the conjugates of `α` over `H` are near `α`.
  have hαH : IsIntegral H α := (isAlgebraic_of_le hMH ((hmemA α).1 hαA)).isIntegral
  have hroots : ∀ α' ∈ ((minpoly H α).map (algebraMap H (HahnSeries ℝ κ))).roots,
      absVal (α - α') < r'' := by
    intro α' hα'
    have hc : IsConjRoot H α α' := isConjRoot_of_aeval_eq_zero hαH (by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (mem_roots'.1 hα').2)
    have hc' : IsConjRoot (limitClosure C) α α' := isConjRoot_of_isConjRoot_inf hAclosed hαH hc
    obtain ⟨σ, hσ, hσH, hσα⟩ := exists_isIsometricEmbedding_adjoinOne_of_isConjRoot hĈ hHC
      (isAlgebraic_of_le hHC hαH.isAlgebraic).isIntegral hc'
    obtain ⟨g, hg, hgσ⟩ := exists_isIsometric_of_trdeg_le (p := p) hK hC h0 h1
      (trdeg_adjoinTuple_le_aleph0 hHtr (fun _ : Unit => α)) hσ
    have hgα : g α = α' := (hgσ _).trans hσα
    have hgM : ∀ m ∈ M, g m = m := fun m hm =>
      (hgσ ⟨m, le_adjoinOne H α (hMH hm)⟩).trans (hσH ⟨m, hMH hm⟩)
    have := hmove g hg hgM
    rwa [hgα, Valuation.map_sub_swap] at this
  -- Step 5: the barycentre.
  have hdist : distance H α < r'' := by
    by_contra hge
    push Not at hge
    exact not_isOpenDiscWitness_of_pow_mem p hp hHroot
      ⟨hr''0.trans_le hge, minpoly.monic hαH, minpoly.natDegree_pos hαH,
        fun α' hα' => (hroots α' hα').trans_le hge⟩
  -- Step 6: conclusion.
  obtain ⟨b, hbH, hαb⟩ := exists_lt_of_distance_lt hdist
  obtain ⟨c, hcC, hbc⟩ := hHC hbH r'' hr''0
  refine (distance_le hcC).trans ?_
  rw [show τ - c = (τ - α) + (α - b) + (b - c) by ring]
  exact ((Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
    (max_le hτα.le hαb.le)) hbc.le))

omit hK hC h0 h1 hM [IsAlgClosed κ] in
/-- **Theorem 5.3.7, the converse inequality.** An isometric automorphism `g` of `Ω` that fixes
`M` fixes the perfect closure `M^perf`, since `p`-th roots are unique in characteristic `p`, so
`|g(τ) - τ| ≤ |τ - c|` for every `c ∈ M^perf`, and `|g(τ) - τ| ≤ dist(τ, M^perf)`. -/
theorem absVal_sub_le_distance_perfectClosure (p : ℕ) [Fact p.Prime] [CharP κ p]
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hg : IsIsometric g) (hgM : ∀ m ∈ M, g m = m) :
    absVal (g τ - τ) ≤ distance ((perfectClosure M (HahnSeries ℝ κ)).restrictScalars k) τ := by
  have hp : p.Prime := Fact.out
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have : CharP k p := (RingHom.charP_iff (algebraMap k κ) (algebraMap k κ).injective p).mpr ‹_›
  have : ExpChar k p := ExpChar.prime hp
  have : ExpChar M p := expChar_of_injective_algebraMap (algebraMap k M).injective p
  refine le_distance_iff.2 fun c hc => ?_
  obtain ⟨n, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).1
    ((IntermediateField.mem_restrictScalars k).1 hc)
  have hgc : g c = c := by
    have h2 : (g c - c) ^ p ^ n = 0 := by
      rw [sub_pow_char_pow, ← map_pow, ← hy]
      exact sub_eq_zero.2 (hgM _ y.2)
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero n hp.ne_zero) |>.1 h2)
  rw [show g τ - τ = g (τ - c) + (c - τ) by rw [map_sub, hgc]; ring, ← hg (τ - c)]
  exact (Valuation.map_add _ _ _).trans (max_le le_rfl
    ((Valuation.map_sub_swap _ c τ).trans (hg (τ - c)).symm).le)

/-- **Theorem 5.3.7, the supremum** (Volume 10), under the named inputs of (I1):
`dist(τ, M^perf)` is the least upper bound of `|g(τ) - τ|` over the isometric automorphisms `g`
of `Ω` that fix `M` pointwise. -/
theorem isLUB_distance_perfectClosure (p : ℕ) [Fact p.Prime] [CharP κ p] :
    IsLUB {s | ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g ∧ (∀ m ∈ M, g m = m) ∧
      s = absVal (g τ - τ)}
      (distance ((perfectClosure M (HahnSeries ℝ κ)).restrictScalars k) τ) := by
  refine ⟨?_, fun r' hr' => distance_perfectClosure_le hK hC h0 h1 hM p fun g hg hgM =>
    hr' ⟨g, hg, hgM, rfl⟩⟩
  rintro _ ⟨g, hg, hgM, rfl⟩
  exact absVal_sub_le_distance_perfectClosure p hg hgM

end Singularity.Charts
