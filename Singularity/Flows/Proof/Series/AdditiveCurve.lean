/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Nullstellensatz
import Singularity.Charts.Letter.Additive.Translate
import Singularity.Charts.Letter.Additive.VectorZeroLocus

/-!
# Additive curves in the closure of an infinite vector subgroup

For the proof of Statement F (issue #1434). Let `κ` be an algebraically closed field of
characteristic `p`, `σ` a finite type and `A` an infinite additive subgroup of `σ → κ`. The
Zariski closure of `A` contains a nonzero additive curve `a ↦ (cₖ(a))ₖ`, whose coordinates are
p-polynomials `cₖ(a) = ∑ₙ cₖₙ a ^ pⁿ`. The p-polynomials are the coefficient lists of
`Charts/Letter/Additive`, and the closure is Mathlib's `MvPolynomial.zeroLocus` of the
`MvPolynomial.vanishingIdeal`.

## Main results

* `Singularity.Series.additiveCurve`: the curve of a family of coefficient lists.
* `Singularity.Series.map_mem_zeroLocus_vanishingIdeal`: a polynomial map carrying `S` into `T`
  carries the closure of `S` into the closure of `T`.
* `Singularity.Series.exists_additiveCurve_mem_zeroLocus`: the curve in the closure of `A`.

## Proof

If no nonzero polynomial vanishes on `A`, every curve lies in the closure. Otherwise a nonzero
character `χ` vanishes on `A` (`exists_characterEval_eq_zero_of_forall_eval_eq_zero`), and we
induct on its size. If two coordinates `i ≠ j` of `χ` are nonzero with `deg χᵢ ≤ deg χⱼ`, divide
`-χⱼ` on the left by `χᵢ`. The elementary map adding the quotient at `zⱼ` to coordinate `i` is
onto and turns `χ` into a smaller character vanishing on the preimage of `A`; the curve for the
preimage, pushed forward, is a curve for `A`. If `χ` lives on one coordinate `i`, then `zᵢ` takes
finitely many values on `A`, so the vectors of `A` with `zᵢ = 0` form an infinite subgroup of
finite index. Dropping coordinate `i` lowers the number of coordinates, and the curve found there,
extended by zero, is a curve for `A`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Series

open Polynomial Singularity.Charts.Letter

universe u

section Curve

variable (p : ℕ) {κ : Type*} [Field κ] {σ : Type*}

/-- The additive curve of a family `c` of coefficient lists: coordinate `k` of its value at `a`
is the p-polynomial `c k` at `a`. -/
noncomputable def additiveCurve (c : σ → κ[X]) (a : κ) : σ → κ :=
  fun k => additivePolyEval p (c k) a

/-- Coordinate `k` of the additive curve. -/
@[simp]
theorem additiveCurve_apply (c : σ → κ[X]) (a : κ) (k : σ) :
    additiveCurve p c a k = additivePolyEval p (c k) a :=
  rfl

/-- The closure of the set `A` of vectors contains a nonzero additive curve. -/
def HasAdditiveCurve (A : Set (σ → κ)) : Prop :=
  ∃ c : σ → κ[X], c ≠ 0 ∧
    ∀ a, additiveCurve p c a ∈ MvPolynomial.zeroLocus κ (MvPolynomial.vanishingIdeal κ A)

end Curve

/-- A map given by the polynomials `e` that carries `S` into `T` carries the closure of `S` into
the closure of `T`. -/
theorem map_mem_zeroLocus_vanishingIdeal {κ σ τ : Type*} [Field κ] (e : σ → MvPolynomial τ κ)
    {S : Set (τ → κ)} {T : Set (σ → κ)}
    (hST : ∀ y ∈ S, (fun k => MvPolynomial.aeval y (e k)) ∈ T) {y : τ → κ}
    (hy : y ∈ MvPolynomial.zeroLocus κ (MvPolynomial.vanishingIdeal κ S)) :
    (fun k => MvPolynomial.aeval y (e k)) ∈
      MvPolynomial.zeroLocus κ (MvPolynomial.vanishingIdeal κ T) := by
  refine MvPolynomial.mem_zeroLocus_iff.2 fun f hf => ?_
  have h := MvPolynomial.mem_zeroLocus_iff.1 hy (MvPolynomial.bind₁ e f)
    (MvPolynomial.mem_vanishingIdeal_iff.2 fun x hx => by
      rw [MvPolynomial.aeval_bind₁]
      exact MvPolynomial.mem_vanishingIdeal_iff.1 hf _ (hST x hx))
  rwa [MvPolynomial.aeval_bind₁] at h

section Reduction

variable (p : ℕ) {κ : Type*} [Field κ] [IsAlgClosed κ] [Fact p.Prime] [CharP κ p]
  {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Two coordinates.** Let `χ` vanish on the infinite subgroup `A`, with `χ i` and `χ j`
nonzero for `i ≠ j` and `deg χᵢ ≤ deg χⱼ`. If every smaller nonzero character vanishing on an
infinite subgroup gives a curve, then `A` has a curve. -/
theorem hasAdditiveCurve_of_shear {A : AddSubgroup (σ → κ)} (hA : (A : Set (σ → κ)).Infinite)
    {χ : σ → κ[X]} (hχ : ∀ z ∈ A, characterEval p χ z = 0) {i j : σ} (hij : i ≠ j)
    (hi : χ i ≠ 0) (hj : χ j ≠ 0) (hdeg : (χ i).natDegree ≤ (χ j).natDegree)
    (ih : ∀ χ' : σ → κ[X], characterSize χ' < characterSize χ → χ' ≠ 0 →
      ∀ A' : AddSubgroup (σ → κ), (A' : Set (σ → κ)).Infinite →
        (∀ z ∈ A', characterEval p χ' z = 0) → HasAdditiveCurve p (A' : Set (σ → κ))) :
    HasAdditiveCurve p (A : Set (σ → κ)) := by
  obtain ⟨q, r, hqr, hr⟩ := exists_eq_additiveComp_add p hi (-χ j)
  set E := additivePolyMatrixAddHom p (elementaryMatrix i j q) with hEdef
  have hE : ∀ y k, E y k = y k + if k = i then additivePolyEval p q (y j) else 0 := fun y k => by
    rw [hEdef, additivePolyMatrixAddHom_apply, characterEval_elementaryMatrix]
  set χ' := χ + Pi.single j (additiveComp p (χ i) q) with hχ'
  have hcomp : ∀ y, characterEval p χ (E y) = characterEval p χ' y := fun y =>
    characterEval_additivePolyMatrixHom_elementaryMatrix p χ i j q (Multiplicative.ofAdd y)
  have hχj : χ' j = -r := by
    simp only [hχ', Pi.add_apply, Pi.single_eq_same]
    linear_combination -hqr
  have hχk : ∀ k ≠ j, χ' k = χ k := fun k hk => by simp [hχ', hk]
  open Classical in
  have hlt : (if χ' j = 0 then 0 else (χ' j).natDegree + 1) <
      if χ j = 0 then 0 else (χ j).natDegree + 1 := by
    rw [ite_eq_right hj, hχj]
    split_ifs with h0
    · exact Nat.succ_pos _
    · have hr0 : r ≠ 0 := fun h => h0 (by rw [h, neg_zero])
      have := natDegree_lt_natDegree hr0 hr
      rw [natDegree_neg]
      omega
  have hsize : characterSize χ' < characterSize χ := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, hlt⟩
    rcases eq_or_ne k j with rfl | hk
    · exact hlt.le
    · rw [hχk k hk]
  have hχ'0 : χ' ≠ 0 := fun h => hi (by rw [← hχk i hij, h, Pi.zero_apply])
  have hsurj : Function.Surjective E := fun z => by
    refine ⟨z - Pi.single i (additivePolyEval p q (z j)), funext fun k => ?_⟩
    rw [hE]
    split_ifs with hk
    · subst hk
      simp [hij.symm]
    · simp [hk]
  have hA' : ((A.comap E : AddSubgroup (σ → κ)) : Set (σ → κ)).Infinite := by
    rw [AddSubgroup.coe_comap]
    exact hA.preimage fun z _ => hsurj z
  obtain ⟨c', hc', hcurve⟩ := ih χ' hsize hχ'0 (A.comap E) hA' fun z hz => by
    rw [← hcomp]
    exact hχ (E z) (AddSubgroup.mem_comap.1 hz)
  set e : σ → MvPolynomial σ κ := fun k => MvPolynomial.X k +
    if k = i then ∑ n ∈ q.support, MvPolynomial.C (q.coeff n) * MvPolynomial.X j ^ p ^ n
    else 0 with he_def
  have he : ∀ y, (fun k => MvPolynomial.aeval y (e k)) = E y := fun y => funext fun k => by
    rw [hE, he_def]
    split_ifs with hk
    · simp [additivePolyEval, hk]
    · simp [hk]
  refine ⟨fun k => c' k + if k = i then additiveComp p q (c' j) else 0, fun h => ?_, fun a => ?_⟩
  · have hcj : c' j = 0 := by simpa [hij.symm] using congrFun h j
    exact hc' (funext fun k => by simpa [hcj] using congrFun h k)
  · have key := map_mem_zeroLocus_vanishingIdeal e (S := (A.comap E : Set (σ → κ)))
      (T := A) (fun y hy => by rw [he]; exact hy) (hcurve a)
    rw [he] at key
    convert key using 1
    funext k
    rw [hE]
    simp only [additiveCurve_apply]
    split_ifs <;> simp [additivePolyEval_add_left, additivePolyEval_additiveComp]

omit [IsAlgClosed κ] [CharP κ p] [Fintype σ] in
/-- **One coordinate.** If a nonzero p-polynomial `b` vanishes at coordinate `i` of every vector
of the infinite subgroup `A`, and every infinite subgroup of the vectors without coordinate `i`
has a curve, then `A` has a curve. -/
theorem hasAdditiveCurve_of_coordinate {A : AddSubgroup (σ → κ)}
    (hA : (A : Set (σ → κ)).Infinite) {i : σ} {b : κ[X]} (hb : b ≠ 0)
    (hAb : ∀ z ∈ A, additivePolyEval p b (z i) = 0)
    (ih : ∀ A' : AddSubgroup ({k // k ≠ i} → κ), (A' : Set ({k // k ≠ i} → κ)).Infinite →
      HasAdditiveCurve p (A' : Set ({k // k ≠ i} → κ))) :
    HasAdditiveCurve p (A : Set (σ → κ)) := by
  classical
  let φ : A →+ κ := (Pi.evalAddMonoidHom (fun _ => κ) i).comp A.subtype
  have hrange : (φ.range : Set κ).Finite := by
    refine (additivePolyToPoly p b).roots.toFinset.finite_toSet.subset fun x hx => ?_
    obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.1 hx
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots ((additivePolyToPoly_eq_zero_iff p).not.2 hb), IsRoot.def,
      eval_additivePolyToPoly]
    exact hAb z z.2
  have hker : Infinite φ.ker := by
    have : Infinite A := hA.to_subtype
    have : Finite φ.range := hrange.to_subtype
    have h1 := AddSubgroup.card_mul_index φ.ker
    rw [AddSubgroup.index_ker, Nat.card_eq_zero_of_infinite (α := A)] at h1
    have h2 : Nat.card φ.range ≠ 0 := Nat.card_ne_zero.2 ⟨⟨0, zero_mem _⟩, inferInstance⟩
    rcases Nat.card_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2) with h | h
    · exact (h.false ⟨0, zero_mem _⟩).elim
    · exact h
  let f : A →+ ({k // k ≠ i} → κ) :=
    (LinearMap.funLeft κ κ (Subtype.val : {k // k ≠ i} → σ)).toAddMonoidHom.comp A.subtype
  have hinj : Set.InjOn f (φ.ker : Set A) := by
    intro x hx y hy hxy
    refine Subtype.ext (funext fun k => ?_)
    by_cases hk : k = i
    · subst hk
      exact (AddMonoidHom.mem_ker.1 hx).trans (AddMonoidHom.mem_ker.1 hy).symm
    · exact congrFun hxy ⟨k, hk⟩
  have hA'' : ((φ.ker.map f : AddSubgroup _) : Set ({k // k ≠ i} → κ)).Infinite := by
    rw [AddSubgroup.coe_map]
    exact Set.Infinite.image hinj (Set.infinite_coe_iff.1 hker)
  obtain ⟨c, hc, hcurve⟩ := ih _ hA''
  let e : σ → MvPolynomial {k // k ≠ i} κ := fun k =>
    if h : k = i then 0 else MvPolynomial.X ⟨k, h⟩
  refine ⟨fun k => if h : k = i then 0 else c ⟨k, h⟩, fun h => ?_, fun a => ?_⟩
  · exact hc (funext fun k => by simpa [k.2] using congrFun h k.1)
  · have key := map_mem_zeroLocus_vanishingIdeal e (S := (φ.ker.map f : Set _))
      (T := A) (fun y hy => ?_) (hcurve a)
    · convert key using 1
      funext k
      simp only [additiveCurve_apply, e]
      split_ifs <;> simp
    · obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.1 hy
      have hval : (fun k => MvPolynomial.aeval (f x) (e k)) = (x : σ → κ) := funext fun k => by
        by_cases hk : k = i
        · subst hk
          simp only [e, dite_eq_left rfl, map_zero]
          exact (AddMonoidHom.mem_ker.1 hx).symm
        · simp only [e, dite_eq_right hk, MvPolynomial.aeval_X]
          rfl
      rw [hval]
      exact x.2

end Reduction

variable (p : ℕ) {κ : Type*} [Field κ] [IsAlgClosed κ] [Fact p.Prime] [CharP κ p]

/-- **Additive curve in the closure.** Over an algebraically closed field `κ` of characteristic
`p`, the Zariski closure of an infinite additive subgroup `A` of `σ → κ`, for a finite type `σ`,
contains a nonzero additive curve. -/
theorem exists_additiveCurve_mem_zeroLocus {σ : Type u} [Finite σ] (A : AddSubgroup (σ → κ))
    (hA : (A : Set (σ → κ)).Infinite) :
    ∃ c : σ → κ[X], c ≠ 0 ∧ ∀ a, additiveCurve p c a ∈
      MvPolynomial.zeroLocus κ (MvPolynomial.vanishingIdeal κ (A : Set (σ → κ))) := by
  suffices key : ∀ n (σ : Type u) [Finite σ], Nat.card σ = n → ∀ A : AddSubgroup (σ → κ),
      (A : Set (σ → κ)).Infinite → HasAdditiveCurve p (A : Set (σ → κ)) from
    key _ σ rfl A hA
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro σ _ hn A hA
  classical
  cases nonempty_fintype σ
  by_cases h0 : MvPolynomial.vanishingIdeal κ (A : Set (σ → κ)) = ⊥
  · obtain ⟨i⟩ : Nonempty σ := by
      by_contra hσ
      rw [not_nonempty_iff] at hσ
      exact hA Set.subsingleton_of_subsingleton.finite
    refine ⟨Pi.single i 1, fun h => by simpa using congrFun h i, fun a => ?_⟩
    rw [h0, MvPolynomial.zeroLocus_bot]
    exact Set.mem_univ _
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨χ, hχ0, hχ⟩ := exists_characterEval_eq_zero_of_forall_eval_eq_zero p A hf0
    fun z hz => MvPolynomial.mem_vanishingIdeal_iff.1 hf z hz
  suffices inner : ∀ m (A : AddSubgroup (σ → κ)) (χ : σ → κ[X]), characterSize χ = m →
      (A : Set (σ → κ)).Infinite → χ ≠ 0 → (∀ z ∈ A, characterEval p χ z = 0) →
      HasAdditiveCurve p (A : Set (σ → κ)) from
    inner _ A χ rfl hA hχ0 hχ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro A χ hm hA hχ0 hχ
  subst hm
  by_cases h2 : ∃ i j, i ≠ j ∧ χ i ≠ 0 ∧ χ j ≠ 0
  · obtain ⟨i, j, hij, hi, hj⟩ := h2
    rcases le_total (χ i).natDegree (χ j).natDegree with h | h
    · exact hasAdditiveCurve_of_shear p hA hχ hij hi hj h
        fun χ' hlt hne A' hA' hχ' => ihm _ hlt A' χ' rfl hA' hne hχ'
    · exact hasAdditiveCurve_of_shear p hA hχ hij.symm hj hi h
        fun χ' hlt hne A' hA' hχ' => ihm _ hlt A' χ' rfl hA' hne hχ'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hχ0
  have hz : ∀ k ≠ i, χ k = 0 := fun k hk => by_contra fun h => h2 ⟨i, k, hk.symm, hi, h⟩
  refine hasAdditiveCurve_of_coordinate p hA hi (fun z hz' => ?_)
    fun A' hA' => ihn _ ?_ {k // k ≠ i} rfl A' hA'
  · have h := hχ z hz'
    rwa [characterEval, Finset.sum_eq_single i
      (fun k _ hk => by rw [hz k hk, additivePolyEval_zero_left]) (by simp)] at h
  · rw [← hn]
    exact Finite.card_subtype_lt (p := (· ≠ i)) (x := i) (by simp)

end Singularity.Series
