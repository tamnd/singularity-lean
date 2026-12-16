/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselTower
import Singularity.Charts.Proof.NearLiftBound

/-!
# Tools for extending a local embedding through a Hensel root

Generic facts used to extend a `k`-embedding `Q` of a subfield of `Ω` through a unit Hensel root,
for Route H of Section 21.3.

* Estimates: polynomials over `k` move by at most `c` when their arguments do, a polynomial with
  coefficients of absolute value at most `c` takes values of absolute value at most `c` on the unit
  ball, and a root `θ'` of `G` near a point `θ` with `|G'(θ)| = 1` lies at distance `|G(θ)|`.
* `Charts.corank_eq_of_le_henselizationIn`: two subfields that lie in the henselizations of each
  other have the same corank.
* `Charts.exists_algHom_adjoin_insert`: a `k`-embedding `φ` of `k(S)` extends to `k(S)(θ)` by
  sending `θ` to any root of the image under `φ` of the minimal polynomial of `θ`.
* `Charts.fieldRange_le_of_forall_mem`: the image of `k(S)` lies in a subfield `H` once the images
  of the elements of `S` do.
* `Charts.absVal_sub_le_of_mem_localRing_adjoin`: if `|S| ≤ 1` and `Q` moves every element of `S`
  by at most `c < 1`, then `Q` moves the local ring of `k[S]` by at most `c`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Estimates

/-- If `|u_i| ≤ 1`, `|u'_i| ≤ 1` and `|u_i - u'_i| ≤ c` for all `i`, then
`|P(u) - P(u')| ≤ c` for every polynomial `P` over `k`. -/
theorem absVal_aeval_sub_aeval_le {ι : Type*} {u u' : ι → HahnSeries ℝ κ} {c : ℝ≥0}
    (hu : ∀ i, absVal (u i) ≤ 1) (hu' : ∀ i, absVal (u' i) ≤ 1)
    (h : ∀ i, absVal (u i - u' i) ≤ c) (P : MvPolynomial ι k) :
    absVal (MvPolynomial.aeval u P - MvPolynomial.aeval u' P) ≤ c := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, sub_self, map_zero]
    exact zero_le
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact absVal.map_add_le hp hq
  | mul_X p i hp =>
    have hp1 : absVal (MvPolynomial.aeval u' p) ≤ 1 := by
      refine absVal_le_one_of_mem_adjoin (k := k) (S := Set.range u')
        (by rintro _ ⟨j, rfl⟩; exact hu' j) ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact AlgHom.mem_range_self _ _
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      show MvPolynomial.aeval u p * u i - MvPolynomial.aeval u' p * u' i =
        (MvPolynomial.aeval u p - MvPolynomial.aeval u' p) * u i +
          MvPolynomial.aeval u' p * (u i - u' i) by ring]
    refine absVal.map_add_le ?_ ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hu i)).trans hp
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hp1).trans (h i)

/-- If the coefficients of `P` have absolute value at most `c` and `|x| ≤ 1`, then
`|P(x)| ≤ c`. -/
theorem absVal_eval_le_of_coeff_le {P : (HahnSeries ℝ κ)[X]} {c : ℝ≥0}
    (hP : ∀ i, absVal (P.coeff i) ≤ c) {x : HahnSeries ℝ κ} (hx : absVal x ≤ 1) :
    absVal (P.eval x) ≤ c := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans (hP i)

/-- A root `θ'` of `G` with `|θ' - θ| < 1`, where `|θ| ≤ 1`, the coefficients of `G` have
absolute value at most `1` and `|G'(θ)| = 1`, lies at distance `|G(θ)|` from `θ`. -/
theorem absVal_sub_eq_absVal_eval {G : (HahnSeries ℝ κ)[X]}
    (hG : ∀ i, absVal (G.coeff i) ≤ 1) {θ θ' : HahnSeries ℝ κ} (hθ : absVal θ ≤ 1)
    (hd : absVal (G.derivative.eval θ) = 1) (h0' : G.eval θ' = 0)
    (hθθ' : absVal (θ' - θ) < 1) : absVal (θ' - θ) = absVal (G.eval θ) := by
  set O := (absVal (κ := κ)).integer
  have hθ'1 : absVal θ' ≤ 1 := by
    rw [show θ' = (θ' - θ) + θ by ring]
    exact absVal.map_add_le hθθ'.le hθ
  obtain ⟨q, rfl⟩ : ∃ q : O[X], q.map O.subtype = G :=
    (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨G.coeff n, hG n⟩, rfl⟩)
  have hev : ∀ (p : O[X]) (x : O), (p.map O.subtype).eval (x : HahnSeries ℝ κ) =
      ((p.eval x : O) : HahnSeries ℝ κ) := fun p x => by
    change (p.map O.subtype).eval (O.subtype x) = O.subtype (p.eval x)
    rw [eval_map, eval₂_at_apply]
  set a : O := ⟨θ, hθ⟩
  set b : O := ⟨θ', hθ'1⟩
  have hb0 : q.eval b = 0 := Subtype.ext (by rw [← hev]; exact h0')
  have hda : absVal ((q.derivative.eval a : O) : HahnSeries ℝ κ) = 1 := by
    rw [← hev, ← derivative_map]
    exact hd
  obtain ⟨e, he⟩ := binomExpansion q a (b - a)
  rw [add_sub_cancel, hb0] at he
  have hqa : q.eval a = -((b - a) * (q.derivative.eval a + e * (b - a))) := by
    linear_combination -he
  have hlt : absVal ((b : HahnSeries ℝ κ) - (a : HahnSeries ℝ κ)) < 1 := hθθ'
  have hunit : absVal (((q.derivative.eval a + e * (b - a) : O)) : HahnSeries ℝ κ) = 1 := by
    refine absVal_eq_one_of_absVal_sub_lt_one ?_ hda
    rw [AddMemClass.coe_add, add_sub_cancel_left, MulMemClass.coe_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le e.2) hlt
  have hGθ : (q.map O.subtype).eval θ = ((q.eval a : O) : HahnSeries ℝ κ) := hev q a
  rw [hGθ, hqa, NegMemClass.coe_neg, Valuation.map_neg, MulMemClass.coe_mul, map_mul, hunit,
    mul_one, AddSubgroupClass.coe_sub]

end Estimates

/-- Two subfields of `Ω` that lie in the henselizations of each other have the same corank. -/
theorem corank_eq_of_le_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)]
    {M N : IntermediateField k (HahnSeries ℝ κ)} (hMN : M ≤ henselizationIn N)
    (hNM : N ≤ henselizationIn M) : corank M = corank N := by
  have approx : ∀ {M N : IntermediateField k (HahnSeries ℝ κ)}, M ≤ henselizationIn N →
      ∀ z ∈ M, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ N, absVal (z - c) < ε :=
    fun h z hz ε hε => (mem_henselizationIn_iff.1 (h hz)).2 ε hε
  have alg : ∀ {M N : IntermediateField k (HahnSeries ℝ κ)}, M ≤ henselizationIn N →
      ∀ y ∈ M, IsAlgebraic N y :=
    fun h y hy => (mem_henselizationIn_iff.1 (h hy)).1.isIntegral.isAlgebraic
  rw [corank, corank,
    le_antisymm (trdeg_le_of_isAlgebraic (alg hMN)) (trdeg_le_of_isAlgebraic (alg hNM)),
    le_antisymm (ratRank_le_of_forall_exists_absVal_sub_lt (approx hMN))
      (ratRank_le_of_forall_exists_absVal_sub_lt (approx hNM)),
    le_antisymm (residueTrdeg_le_of_forall_exists_absVal_sub_lt (approx hMN))
      (residueTrdeg_le_of_forall_exists_absVal_sub_lt (approx hNM))]

section Extension

/-- A `k`-embedding `φ` of `F` extends to any `K ≤ F(θ)` by sending `θ` to a root `θ'` of the
image under `φ` of the minimal polynomial of `θ` over `F`. -/
private theorem exists_algHom_of_le_adjoin_simple {F K : IntermediateField k (HahnSeries ℝ κ)}
    {θ θ' : HahnSeries ℝ κ} (hint : IsIntegral F θ) (φ : F →ₐ[k] HahnSeries ℝ κ)
    (h : ((minpoly F θ).map φ.toRingHom).eval θ' = 0)
    (hKE : K ≤ (IntermediateField.adjoin F {θ}).restrictScalars k) :
    ∃ Q' : K →ₐ[k] HahnSeries ℝ κ,
      (∀ (a : K) (b : F), (a : HahnSeries ℝ κ) = b → Q' a = φ b) ∧
      ∀ a : K, (a : HahnSeries ℝ κ) = θ → Q' a = θ' := by
  classical
  have heval : (minpoly F θ).eval₂ φ.toRingHom θ' = 0 := by rw [← eval_map]; exact h
  let e : AdjoinRoot (minpoly F θ) ≃ₐ[F] IntermediateField.adjoin F {θ} :=
    IntermediateField.adjoinRootEquivAdjoin F hint
  let Φ : AdjoinRoot (minpoly F θ) →+* HahnSeries ℝ κ := AdjoinRoot.lift φ.toRingHom θ' heval
  have hΦ : ∀ x : F, Φ (e.symm (algebraMap F (IntermediateField.adjoin F {θ}) x)) = φ x :=
    fun x => by
      rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
      rfl
  have hΦθ : Φ (e.symm (IntermediateField.AdjoinSimple.gen F θ)) = θ' := by
    rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.lift_root]
  let Q' : K →ₐ[k] HahnSeries ℝ κ :=
    { toFun := fun z => Φ (e.symm ⟨z, hKE z.2⟩)
      map_one' := by
        change Φ (e.symm 1) = 1
        rw [map_one, map_one]
      map_mul' := fun z w => by
        change Φ (e.symm (⟨z, hKE z.2⟩ * ⟨w, hKE w.2⟩)) = _
        rw [map_mul, map_mul]
      map_zero' := by
        change Φ (e.symm 0) = 0
        rw [map_zero, map_zero]
      map_add' := fun z w => by
        change Φ (e.symm (⟨z, hKE z.2⟩ + ⟨w, hKE w.2⟩)) = _
        rw [map_add, map_add]
      commutes' := fun r => by
        change Φ (e.symm (algebraMap F _ (algebraMap k F r))) = _
        rw [hΦ, AlgHom.commutes] }
  refine ⟨Q', fun a b hab => ?_, fun a ha => ?_⟩
  · change Φ (e.symm ⟨a, hKE a.2⟩) = _
    rw [show (⟨a, hKE a.2⟩ : IntermediateField.adjoin F {θ}) = algebraMap F _ b from
      Subtype.ext hab, hΦ]
  · change Φ (e.symm ⟨a, hKE a.2⟩) = _
    rw [show (⟨a, hKE a.2⟩ : IntermediateField.adjoin F {θ}) =
      IntermediateField.AdjoinSimple.gen F θ from Subtype.ext ha, hΦθ]

/-- A `k`-embedding `φ` of `k(S)` extends to `k(S)(θ) = k(S ∪ {θ})` by sending `θ` to a root `θ'`
of the image under `φ` of the minimal polynomial of `θ` over `k(S)`. -/
theorem exists_algHom_adjoin_insert {S : Set (HahnSeries ℝ κ)} {θ θ' : HahnSeries ℝ κ}
    (hint : IsIntegral (IntermediateField.adjoin k S) θ)
    (φ : IntermediateField.adjoin k S →ₐ[k] HahnSeries ℝ κ)
    (h : ((minpoly (IntermediateField.adjoin k S) θ).map φ.toRingHom).eval θ' = 0) :
    ∃ Q' : IntermediateField.adjoin k (insert θ S) →ₐ[k] HahnSeries ℝ κ,
      (∀ (a : IntermediateField.adjoin k (insert θ S)) (b : IntermediateField.adjoin k S),
        (a : HahnSeries ℝ κ) = b → Q' a = φ b) ∧
      ∀ a : IntermediateField.adjoin k (insert θ S), (a : HahnSeries ℝ κ) = θ → Q' a = θ' :=
  exists_algHom_of_le_adjoin_simple hint φ h <|
    IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2
      ⟨IntermediateField.mem_adjoin_simple_self _ θ, fun s hs =>
        IntermediateField.algebraMap_mem _
          (⟨s, IntermediateField.subset_adjoin k S hs⟩ : IntermediateField.adjoin k S)⟩)

/-- The image of `k(S)` under a `k`-embedding lies in a subfield `H` once the images of the
elements of `S` do. -/
theorem fieldRange_le_of_forall_mem {S : Set (HahnSeries ℝ κ)}
    (Q : IntermediateField.adjoin k S →ₐ[k] HahnSeries ℝ κ)
    {H : IntermediateField k (HahnSeries ℝ κ)}
    (hH : ∀ a : IntermediateField.adjoin k S, (a : HahnSeries ℝ κ) ∈ S → Q a ∈ H) :
    Q.fieldRange ≤ H := by
  intro y hy
  obtain ⟨⟨a, ha⟩, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  clear hy
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx => exact hH _ hx
  | algebraMap r =>
    have e : Q ⟨algebraMap k _ r, IntermediateField.algebraMap_mem _ r⟩ = algebraMap k _ r :=
      Q.commutes r
    rw [e]
    exact H.algebraMap_mem r
  | add x y hx hy ihx ihy =>
    have e : Q ⟨x + y, add_mem hx hy⟩ = Q ⟨x, hx⟩ + Q ⟨y, hy⟩ := map_add Q ⟨x, hx⟩ ⟨y, hy⟩
    rw [e]
    exact H.add_mem ihx ihy
  | inv x hx ih =>
    have e : (⟨x⁻¹, (IntermediateField.adjoin k S).inv_mem hx⟩ : IntermediateField.adjoin k S) =
        (⟨x, hx⟩ : IntermediateField.adjoin k S)⁻¹ :=
      Subtype.ext (by simp only [IntermediateField.coe_inv])
    rw [e, map_inv₀]
    exact H.inv_mem ih
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, mul_mem hx hy⟩ : IntermediateField.adjoin k S) =
        (⟨x, hx⟩ : IntermediateField.adjoin k S) * ⟨y, hy⟩ := rfl
    rw [e, map_mul]
    exact H.mul_mem ihx ihy

/-- If `|s| ≤ 1` on `S ⊆ K` and the `k`-embedding `Q` of `K` moves every element of `S` by at most
`c < 1`, then `Q` moves every element of the local ring of `k[S]` by at most `c`. -/
theorem absVal_sub_le_of_mem_localRing_adjoin {S : Set (HahnSeries ℝ κ)}
    {K : IntermediateField k (HahnSeries ℝ κ)} (hSK : S ⊆ K) (hS : ∀ s ∈ S, absVal s ≤ 1)
    {c : ℝ≥0} (hc : c < 1) (Q : K →ₐ[k] HahnSeries ℝ κ)
    (hQS : ∀ a : K, (a : HahnSeries ℝ κ) ∈ S → absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c) (a : K)
    (ha : (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k S)) :
    absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c := by
  have hBK : Algebra.adjoin k S ≤ K.toSubalgebra := Algebra.adjoin_le hSK
  have hRK : localRing (Algebra.adjoin k S) ≤ K.toSubalgebra := by
    rintro _ ⟨x, hx, s, hs, -, rfl⟩
    exact K.div_mem (hBK hx) (hBK hs)
  have hR1 : ∀ f ∈ localRing (Algebra.adjoin k S), absVal f ≤ 1 := fun f hf =>
    absVal_le_one_of_mem_localRing (fun x hx => absVal_le_one_of_mem_adjoin hS hx) hf
  let QR : localRing (Algebra.adjoin k S) →ₐ[k] HahnSeries ℝ κ :=
    Q.comp (Subalgebra.inclusion hRK)
  have hT : Algebra.adjoin k S ≤ nearSubalgebra QR hR1 c hc.le := Algebra.adjoin_le fun s hs =>
    (mem_nearSubalgebra QR).2 ⟨mem_localRing_of_mem (Algebra.subset_adjoin hs), hQS ⟨s, hSK hs⟩ hs⟩
  exact absVal_map_sub_le_of_mem_localRing QR hR1 hc hT ⟨a, ha⟩ ha

end Extension

end Singularity.Charts
