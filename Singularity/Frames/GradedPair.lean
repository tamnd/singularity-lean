/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Singularity.Frames.RationalRank

/-!
# The weight lattice of a graded pair

This file proves parts 2 to 5 of Lemma 11.1.2 of Volume 10 for the variety `X` of a link frame: each nonzero `K_ℓ` is a line over `K^T`, the weights `ℓ` with `K_ℓ ≠ 0` form a subgroup `M_X` of `ℤ^r`, for nonzero elements `t_1, ..., t_j` of `K_ℓ` for a basis `ℓ_1, ..., ℓ_j` of `M_X` the sum of the `K_ℓ` is the Laurent polynomial ring `K^T[t_1^{±1}, ..., t_j^{±1}]` and the `t_i` form a transcendence basis of `K` over `K^T`, `trdeg_k K = n(X) + j(X)`, and every element of `K_ℓ` is a quotient of homogeneous sections over a torus stable affine open set.

Part 1 and the directness of the sum in part 2 are the fields `LinkFrame.mul_mem_weight`, `LinkFrame.inv_mem_weight`, `LinkFrame.base_mem_weight` and `LinkFrame.independent` of a link frame (see `Singularity.Statements.Frame`).

The proofs of parts 2 to 4 use only that `K_ℓ K_m ⊆ K_{ℓ+m}`, that inverses of elements of `K_ℓ` lie in `K_{-ℓ}`, and that the sum of the `K_ℓ` is direct. So they are stated for a weight family of additive subgroups `W_ℓ` of a field `L` (`IsWeightFamily`) and applied to the `K_ℓ` (`LinkFrame.isWeightFamily`). Proposition 11.2.3(2) applies them to the function field of a torus stable closed subset (`Singularity.Frames.StableClosedSubset`).

## The proof

Write `K_ℓ` for the weight subgroups and `K^T = K_0`. A product of nonzero elements of `K_ℓ` and `K_m` is a nonzero element of `K_{ℓ+m}`, and the inverse of a nonzero element of `K_ℓ` lies in `K_{-ℓ}`, so the weights with `K_ℓ ≠ 0` form a subgroup (`LinkFrame.weightLattice`).

Let `t_i ∈ K_{ℓ_i}` be nonzero for linearly independent weights `ℓ_i`. A monomial `t^e` lies in `K_{Σ e_i ℓ_i}`, and distinct exponents give distinct weights. So the terms of `P(t)` for a polynomial `P` over `K^T` lie in independent subgroups, and `P(t) = 0` forces every term to vanish (`iSupIndep.eq_zero_of_sum_eq_zero`). This is `LinkFrame.algebraicIndependent_of_mem_weight`.

The same argument with Laurent monomials shows that the map from the Laurent polynomial ring `K^T[ℤ^m]` to `K` that sends the monomial of `e` to `t^e` is injective (`LinkFrame.laurentMap_injective`). If the `ℓ_i` span `M_X`, a nonzero `f ∈ K_ℓ` has `ℓ = Σ e_i ℓ_i` and is `c t^e` with `c ∈ K^T`, so the image is the sum of the `K_ℓ` (`LinkFrame.range_laurentMap`).

If the `ℓ_i` span `M_X`, every nonzero `f ∈ K_ℓ` is `c t^a / t^b` for `c ∈ K^T` and exponents `a`, `b` with `ℓ = Σ (a_i - b_i) ℓ_i`. A section of the ring `B` of a torus stable affine open set is a sum of such elements, and `K` is the fraction field of `B`. So every element of `K` is a quotient of two elements of `K^T[t]`, and `K` is algebraic over `K^T[t]` (`LinkFrame.isTranscendenceBasis_of_mem_weight`). The tower law for transcendence degrees finishes the proof.

For part 5, an affine open set is torus stable if its ring of sections `B`, as a subring of `K`, is the sum of its intersections with the `K_ℓ` (`LinkFrame.IsTorusStable`). Write `f ∈ K_ℓ` as `a / b` with `a, b ∈ B`, and write `a` and `b` as sums of homogeneous elements of `B`. Since the sum of the `K_ℓ` is direct, `f b_ν = a_{ℓ+ν}` for every `ν` (`LinkFrame.exists_mul_eq_of_isGradedBy`).

With `trdeg_k K = n(X) + j(X)`, the bound `trdeg_k K` of `LinkFrame.FrameSystem.rationalRank` becomes the bound `D = max(1, n(A) + j(A))` of Proposition 11.3.3 (`LinkFrame.FrameSystem.rationalRank_le_max`). It also gives the bound `m(A) ≤ n(A) + j(A)` of Definition 11.1.10 (`LinkFrame.m_le_n_add_j`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Let `W` be an independent family of additive subgroups. If elements `v_i ∈ W (f i)` with `f` injective on `s` sum to zero, then each of them is zero. -/
theorem iSupIndep.eq_zero_of_sum_eq_zero {ι κ G : Type*} [AddCommGroup G]
    {W : ι → AddSubgroup G} (h : iSupIndep W) {s : Finset κ} {f : κ → ι} (hf : Set.InjOn f s)
    {v : κ → G} (hv : ∀ i ∈ s, v i ∈ W (f i)) (hsum : ∑ i ∈ s, v i = 0) {i : κ} (hi : i ∈ s) :
    v i = 0 := by
  classical
  have hrest : v i = -∑ j ∈ s.erase i, v j := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase s v hi, hsum]
  have hmem : v i ∈ ⨆ (ℓ) (_ : ℓ ≠ f i), W ℓ := by
    rw [hrest]
    refine neg_mem (sum_mem fun j hj => ?_)
    have hjs := Finset.mem_of_mem_erase hj
    exact AddSubgroup.mem_iSup_of_mem (f j) (AddSubgroup.mem_iSup_of_mem
      (fun e => Finset.ne_of_mem_erase hj (hf hjs hi e)) (hv j hjs))
  exact (AddSubgroup.mem_bot).1 ((h (f i)).le_bot (AddSubgroup.mem_inf.2 ⟨hv i hi, hmem⟩))

/-- The map from the sections on `U` to the function field through the stalk at `x ∈ U` is the germ at the generic point. -/
theorem sectionsToFunctionField_apply {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U]
    (x : X) (hx : x ∈ U) (r : Γ(X, U)) :
    sectionsToFunctionField U x hx r = algebraMap Γ(X, U) X.functionField r := by
  show (X.presheaf.stalkSpecializes _).hom ((X.presheaf.germ U x hx).hom r) =
    (X.presheaf.germ U (genericPoint X) _).hom r
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]

/-- A family of additive subgroups `W_ℓ` of a field `L`, indexed by `ℓ ∈ ℤ^r`, is a weight family if `W_ℓ W_m ⊆ W_{ℓ+m}`, the inverse of an element of `W_ℓ` lies in `W_{-ℓ}`, and `1 ∈ W_0`. The weight subgroups `K_ℓ` of a link frame form one (`LinkFrame.isWeightFamily`). -/
structure IsWeightFamily {L : Type*} [Field L] {r : ℕ} (W : (Fin r → ℤ) → AddSubgroup L) : Prop where
  mul_mem {ℓ m : Fin r → ℤ} {a b : L} : a ∈ W ℓ → b ∈ W m → a * b ∈ W (ℓ + m)
  inv_mem {ℓ : Fin r → ℤ} {a : L} : a ∈ W ℓ → a⁻¹ ∈ W (-ℓ)
  one_mem : (1 : L) ∈ W 0

namespace IsWeightFamily

variable {L : Type u} [Field L] {r : ℕ} {W : (Fin r → ℤ) → AddSubgroup L}

/-- `W_ℓ ≠ 0` if and only if `W_ℓ` has a nonzero element. -/
theorem ne_bot_iff {ℓ : Fin r → ℤ} : W ℓ ≠ ⊥ ↔ ∃ a ∈ W ℓ, a ≠ 0 := by
  simp [Ne, AddSubgroup.eq_bot_iff_forall]

/-- Let `W` be independent and `S` an additive subgroup that is the sum of its intersections with the `W_μ`. Let `u ∈ W_λ` and let `v` lie in the sum of the `W_μ` with `μ ≠ λ`. If `u - v ∈ S`, then `u ∈ S`: the component of `u - v` in `W_λ` is `u` and lies in `S`. -/
theorem mem_of_isGradedBy (hind : iSupIndep W) {S : AddSubgroup L} (hS : IsGradedBy W S)
    {l : Fin r → ℤ} {u v : L} (hu : u ∈ W l) (hv : v ∈ ⨆ (μ) (_ : μ ≠ l), W μ)
    (huv : u - v ∈ S) : u ∈ S := by
  have hdec : ∃ s ∈ S ⊓ W l, u - v - s ∈ ⨆ (μ) (_ : μ ≠ l), W μ := by
    rw [hS] at huv
    refine AddSubgroup.iSup_induction (C := fun z => ∃ s ∈ S ⊓ W l, z - s ∈ ⨆ (μ) (_ : μ ≠ l), W μ)
      _ huv (fun μ z hz => ?_) ⟨0, zero_mem _, by simp⟩ fun z z' ⟨s, hs, hzs⟩ ⟨s', hs', hzs'⟩ =>
        ⟨s + s', add_mem hs hs', by rw [add_sub_add_comm]; exact add_mem hzs hzs'⟩
    by_cases hμ : μ = l
    · subst hμ
      exact ⟨z, hz, by simp⟩
    · exact ⟨0, zero_mem _, by
        rw [sub_zero]
        exact AddSubgroup.mem_iSup_of_mem μ (AddSubgroup.mem_iSup_of_mem hμ (AddSubgroup.mem_inf.1 hz).2)⟩
  obtain ⟨s, hs, hrest⟩ := hdec
  obtain ⟨hsS, hsW⟩ := AddSubgroup.mem_inf.1 hs
  have h0 : u - s = 0 := AddSubgroup.mem_bot.1 ((hind l).le_bot (AddSubgroup.mem_inf.2
    ⟨sub_mem hu hsW, by
      rw [show u - s = u - v - s + v by abel]
      exact add_mem hrest hv⟩))
  rwa [sub_eq_zero.1 h0]

variable (hW : IsWeightFamily W)
include hW

/-- The subfield `W_0` of `L`. -/
def invariantField : Subfield L where
  carrier := W 0
  mul_mem' ha hb := by simpa using hW.mul_mem ha hb
  one_mem' := hW.one_mem
  add_mem' := (W 0).add_mem
  zero_mem' := (W 0).zero_mem
  neg_mem' := (W 0).neg_mem
  inv_mem' _ ha := by simpa using hW.inv_mem ha

/-- A power `a^n` of `a ∈ W_ℓ` lies in `W_{nℓ}`. -/
theorem pow_mem {ℓ : Fin r → ℤ} {a : L} (ha : a ∈ W ℓ) (n : ℕ) : a ^ n ∈ W ((n : ℤ) • ℓ) := by
  induction n with
  | zero => simpa using hW.one_mem
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact hW.mul_mem ih ha

/-- A power `a^n` with `n ∈ ℤ` of `a ∈ W_ℓ` lies in `W_{nℓ}`. -/
theorem zpow_mem {ℓ : Fin r → ℤ} {a : L} (ha : a ∈ W ℓ) (n : ℤ) : a ^ n ∈ W (n • ℓ) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hW.pow_mem ha n
  | negSucc n =>
    have h := hW.pow_mem ha (n + 1)
    rw [natCast_zsmul] at h
    rw [zpow_negSucc, negSucc_zsmul]
    exact hW.inv_mem h

/-- A Laurent monomial `t^e` in elements `t_i ∈ W_{ℓ_i}` lies in `W_{Σ e_i ℓ_i}`. -/
theorem prod_zpow_mem {m : ℕ} {ℓ : Fin m → Fin r → ℤ} {t : Fin m → L} (ht : ∀ i, t i ∈ W (ℓ i))
    (e : Fin m → ℤ) : ∏ i, t i ^ e i ∈ W (∑ i, e i • ℓ i) := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using hW.one_mem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hW.mul_mem (hW.zpow_mem (ht i) _) ih

/-- A monomial `t^e` in elements `t_i ∈ W_{ℓ_i}` lies in `W_{Σ e_i ℓ_i}`. -/
theorem prod_pow_mem {m : ℕ} {ℓ : Fin m → Fin r → ℤ} {t : Fin m → L} (ht : ∀ i, t i ∈ W (ℓ i))
    (e : Fin m → ℕ) : ∏ i, t i ^ e i ∈ W (∑ i, (e i : ℤ) • ℓ i) := by
  have h := hW.prod_zpow_mem ht fun i => (e i : ℤ)
  simp only [zpow_natCast] at h
  exact h

/-- Let `v` lie in the sum of the `W_μ` with `μ ≠ λ`, and `w ∈ W_N`. Then `v w` lies in the sum of the `W_μ` with `μ ≠ λ + N`. -/
theorem mul_mem_iSup_ne {l N : Fin r → ℤ} {v w : L} (hv : v ∈ ⨆ (μ) (_ : μ ≠ l), W μ)
    (hw : w ∈ W N) : v * w ∈ ⨆ (μ) (_ : μ ≠ l + N), W μ := by
  refine AddSubgroup.iSup_induction (C := fun v => v * w ∈ ⨆ (μ) (_ : μ ≠ l + N), W μ) _ hv
    (fun μ z hz => ?_) (by rw [zero_mul]; exact zero_mem _) fun z z' h h' => by
      rw [add_mul]; exact add_mem h h'
  by_cases hμ : μ = l
  · rw [iSup_neg (not_not.2 hμ), AddSubgroup.mem_bot] at hz
    rw [hz, zero_mul]
    exact zero_mem _
  · rw [iSup_pos hμ] at hz
    exact AddSubgroup.mem_iSup_of_mem (μ + N) (AddSubgroup.mem_iSup_of_mem
      (fun h => hμ (add_right_cancel h)) (hW.mul_mem hz hw))

/-- Each nonzero `W_ℓ` is a line over a subfield `F` with underlying set `W_0`: if `g ∈ W_ℓ` is nonzero, the elements of `W_ℓ` are the `c g` with `c ∈ F`, since `f / g ∈ W_{ℓ-ℓ} = W_0`. -/
theorem mem_iff_exists_mul {F : Subfield L} (hF : ∀ x, x ∈ F ↔ x ∈ W 0) {ℓ : Fin r → ℤ} {g : L}
    (hg : g ∈ W ℓ) (hg0 : g ≠ 0) {f : L} : f ∈ W ℓ ↔ ∃ c ∈ F, f = c * g := by
  refine ⟨fun hf => ⟨f * g⁻¹, (hF _).2 ?_, (inv_mul_cancel_right₀ hg0 f).symm⟩, ?_⟩
  · simpa using hW.mul_mem hf (hW.inv_mem hg)
  · rintro ⟨c, hc, rfl⟩
    simpa using hW.mul_mem ((hF c).1 hc) hg

/-- The weights `ℓ` with `W_ℓ ≠ 0` form a subgroup of `ℤ^r`. -/
def lattice : AddSubgroup (Fin r → ℤ) where
  carrier := {ℓ | W ℓ ≠ ⊥}
  zero_mem' := ne_bot_iff.2 ⟨1, hW.one_mem, one_ne_zero⟩
  add_mem' {ℓ m} hℓ hm := by
    obtain ⟨a, ha, ha0⟩ := ne_bot_iff.1 hℓ
    obtain ⟨b, hb, hb0⟩ := ne_bot_iff.1 hm
    exact ne_bot_iff.2 ⟨_, hW.mul_mem ha hb, mul_ne_zero ha0 hb0⟩
  neg_mem' {ℓ} hℓ := by
    obtain ⟨a, ha, ha0⟩ := ne_bot_iff.1 hℓ
    exact ne_bot_iff.2 ⟨_, hW.inv_mem ha, inv_ne_zero ha0⟩

/-- The subgroup of `ℤ^r` generated by the weights `ℓ` with `W_ℓ ≠ 0` is the set of these weights. -/
theorem mem_span_iff {ℓ : Fin r → ℤ} :
    ℓ ∈ Submodule.span ℤ {ℓ : Fin r → ℤ | W ℓ ≠ ⊥} ↔ W ℓ ≠ ⊥ := by
  rw [show {ℓ : Fin r → ℤ | W ℓ ≠ ⊥} = (hW.lattice.toIntSubmodule : Set _) from rfl,
    Submodule.span_eq]
  rfl

/-- Let `W` be independent and `F` a subfield with underlying set `W_0`. Nonzero elements `t_i ∈ W_{ℓ_i}` for linearly independent weights `ℓ_i` are algebraically independent over `F`. The terms of a polynomial in the `t_i` lie in distinct `W_ℓ`. -/
theorem algebraicIndependent (hind : iSupIndep W) {F : Subfield L} (hF : ∀ x, x ∈ F ↔ x ∈ W 0)
    {m : ℕ} {ℓ : Fin m → Fin r → ℤ} (hℓ : LinearIndependent ℤ ℓ) {t : Fin m → L}
    (ht : ∀ i, t i ∈ W (ℓ i)) (ht0 : ∀ i, t i ≠ 0) : AlgebraicIndependent F t := by
  rw [algebraicIndependent_iff]
  intro p hp
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
  have hinj : Set.InjOn (fun d : Fin m →₀ ℕ => ∑ i, (d i : ℤ) • ℓ i) p.support := by
    intro d _ d' _ h
    have h0 := Fintype.linearIndependent_iff.1 hℓ (fun i => (d i : ℤ) - d' i) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h)
    ext i
    have := h0 i
    omega
  refine MvPolynomial.ext _ _ fun e => ?_
  by_cases he : e ∈ p.support
  · have h := iSupIndep.eq_zero_of_sum_eq_zero hind hinj
      (fun d _ => by
        have := hW.mul_mem ((hF _).1 (p.coeff d).2) (hW.prod_pow_mem ht d)
        rwa [zero_add] at this)
      hp he
    rcases mul_eq_zero.1 h with h | h
    · simpa using h
    · exact absurd h (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ht0 i))
  · simpa [MvPolynomial.notMem_support_iff] using he

/-- Let `F` be a subfield with underlying set `W_0` and `t_i ∈ W_{ℓ_i}` nonzero. An element of `W_{ℓ'}` with `ℓ'` in the span of the `ℓ_i` lies in `F(t_1, ..., t_m)`: it is `c t^e` with `c ∈ F` and `ℓ' = Σ e_i ℓ_i`. -/
theorem mem_adjoin {F : Subfield L} (hF : ∀ x, x ∈ F ↔ x ∈ W 0) {m : ℕ}
    {ℓ : Fin m → Fin r → ℤ} {t : Fin m → L} (ht : ∀ i, t i ∈ W (ℓ i)) (ht0 : ∀ i, t i ≠ 0)
    {ℓ' : Fin r → ℤ} (hℓ' : ℓ' ∈ Submodule.span ℤ (Set.range ℓ)) {y : L} (hy : y ∈ W ℓ') :
    y ∈ IntermediateField.adjoin F (Set.range t) := by
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hℓ'
  have hte := hW.prod_zpow_mem ht e
  rw [he] at hte
  obtain ⟨c, hc, rfl⟩ := (hW.mem_iff_exists_mul hF hte
    (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ht0 i))).1 hy
  exact MulMemClass.mul_mem (IntermediateField.algebraMap_mem _ (⟨c, hc⟩ : F))
    (prod_mem fun i _ => _root_.zpow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) _)

/-- Let `W` be independent, `F` a subfield with underlying set `W_0`, and assume that every `y ∈ L` has `y s ∈ B` for a nonzero `s` in the sum `B` of the `W_ℓ`. Nonzero elements `t_i ∈ W_{ℓ_i}`, for linearly independent weights `ℓ_i` that span the weights `ℓ` with `W_ℓ ≠ 0`, form a transcendence basis of `L` over `F`. The sum `B` lies in `F(t_1, ..., t_m)` (`IsWeightFamily.mem_adjoin`), so `L = F(t_1, ..., t_m)`. -/
theorem isTranscendenceBasis (hind : iSupIndep W) {F : Subfield L} (hF : ∀ x, x ∈ F ↔ x ∈ W 0)
    (hfrac : ∀ y : L, ∃ s ∈ ⨆ ℓ, W ℓ, s ≠ 0 ∧ y * s ∈ ⨆ ℓ, W ℓ) {m : ℕ}
    {ℓ : Fin m → Fin r → ℤ} (hℓ : LinearIndependent ℤ ℓ)
    (hspan : ∀ ℓ', W ℓ' ≠ ⊥ → ℓ' ∈ Submodule.span ℤ (Set.range ℓ)) {t : Fin m → L}
    (ht : ∀ i, t i ∈ W (ℓ i)) (ht0 : ∀ i, t i ≠ 0) : IsTranscendenceBasis F t := by
  have hsum : ∀ y ∈ ⨆ ℓ, W ℓ, y ∈ IntermediateField.adjoin F (Set.range t) := fun y hy =>
    AddSubgroup.iSup_induction (C := (· ∈ IntermediateField.adjoin F (Set.range t))) _ hy
      (fun ℓ' z hz => by
        by_cases hz0 : z = 0
        · rw [hz0]
          exact zero_mem _
        exact hW.mem_adjoin hF ht ht0 (hspan ℓ' (ne_bot_iff.2 ⟨z, hz, hz0⟩)) hz)
      (zero_mem _) fun _ _ => add_mem
  have htop : IntermediateField.adjoin F (Set.range t) = ⊤ := eq_top_iff.2 fun y _ => by
    obtain ⟨s, hs, hs0, hys⟩ := hfrac y
    have h := div_mem (hsum _ hys) (hsum _ hs)
    rwa [mul_div_cancel_right₀ y hs0] at h
  refine (hW.algebraicIndependent hind hF hℓ ht ht0).isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop]
  exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField F L))⟩

/-- Lemma 11.1.2(4) for a weight family: let `W` be independent, `F` a subfield with underlying set `W_0` that is a `k`-algebra compatibly with `L`, and assume that every `y ∈ L` has `y s ∈ B` for a nonzero `s` in the sum `B` of the `W_ℓ`. Then `trdeg_k L = trdeg_k F + j`, where `j` is the rank of the lattice of the weights `ℓ` with `W_ℓ ≠ 0`. Nonzero `t_i ∈ W_{ℓ_i}` for a basis `ℓ_i` of the lattice form a transcendence basis of `L` over `F` (`IsWeightFamily.isTranscendenceBasis`). -/
theorem trdeg_eq {k : Type u} [Field k] [Algebra k L] (hind : iSupIndep W) {F : Subfield L}
    [Algebra k F] [IsScalarTower k F L] (hF : ∀ x, x ∈ F ↔ x ∈ W 0)
    (hfrac : ∀ y : L, ∃ s ∈ ⨆ ℓ, W ℓ, s ≠ 0 ∧ y * s ∈ ⨆ ℓ, W ℓ) :
    Algebra.trdeg k L =
      Algebra.trdeg k F + Module.finrank ℤ (Submodule.span ℤ {ℓ : Fin r → ℤ | W ℓ ≠ ⊥}) := by
  classical
  set N := Submodule.span ℤ {ℓ : Fin r → ℤ | W ℓ ≠ ⊥}
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) N
  have hex : ∀ i, ∃ a ∈ W (b i), a ≠ 0 := fun i => ne_bot_iff.1 (hW.mem_span_iff.1 (b i).2)
  choose t ht ht0 using hex
  have hℓ : LinearIndependent ℤ (fun i => (b i : Fin r → ℤ)) :=
    b.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
  have hspan : ∀ ℓ', W ℓ' ≠ ⊥ → ℓ' ∈ Submodule.span ℤ (Set.range fun i => (b i : Fin r → ℤ)) := by
    intro ℓ' h
    rw [show (Set.range fun i => (b i : Fin r → ℤ)) = N.subtype '' Set.range b by
      rw [← Set.range_comp]; rfl, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    exact hW.mem_span_iff.2 h
  have htr : Algebra.trdeg F L = m := by
    simpa using (hW.isTranscendenceBasis hind hF hfrac hℓ hspan ht ht0).lift_cardinalMk_eq_trdeg.symm
  have : FaithfulSMul k F := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k F).injective
  have : FaithfulSMul F L := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  have h := lift_trdeg_add_eq k F L
  simp only [Cardinal.lift_id, htr] at h
  rw [← h, Module.finrank_eq_card_basis b, Fintype.card_fin]

end IsWeightFamily

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- The weight subgroups `K_ℓ` of a link frame form a weight family. -/
theorem isWeightFamily : IsWeightFamily A.weight where
  mul_mem := A.mul_mem_weight _ _ _ _
  inv_mem := A.inv_mem_weight _ _
  one_mem := by simpa using A.base_mem_weight 1

/-- The unit lies in `K_0`. -/
theorem one_mem_weight : (1 : A.X.functionField) ∈ A.weight 0 :=
  A.isWeightFamily.one_mem

/-- A Laurent monomial `t^e` in elements `t_i ∈ K_{ℓ_i}` lies in `K_{Σ e_i ℓ_i}`. -/
theorem prod_zpow_mem_weight {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ}
    {t : Fin m → A.X.functionField} (ht : ∀ i, t i ∈ A.weight (ℓ i)) (e : Fin m → ℤ) :
    ∏ i, t i ^ e i ∈ A.weight (∑ i, e i • ℓ i) :=
  A.isWeightFamily.prod_zpow_mem ht e

/-- `K_ℓ ≠ 0` if and only if `K_ℓ` has a nonzero element. -/
theorem weight_ne_bot_iff {ℓ : Fin A.rank → ℤ} :
    A.weight ℓ ≠ ⊥ ↔ ∃ a ∈ A.weight ℓ, a ≠ 0 :=
  IsWeightFamily.ne_bot_iff

/-- Lemma 11.1.2(2): each nonzero `K_ℓ` is a line over `K^T`. If `g ∈ K_ℓ` is nonzero, the elements
of `K_ℓ` are the `c g` with `c ∈ K^T`, since `f / g` lies in `K_{ℓ-ℓ} = K^T`. The sum of the `K_ℓ`
is direct by the frame (`LinkFrame.independent`). -/
theorem mem_weight_iff_exists_mul {ℓ : Fin A.rank → ℤ} {g : A.X.functionField}
    (hg : g ∈ A.weight ℓ) (hg0 : g ≠ 0) {f : A.X.functionField} :
    f ∈ A.weight ℓ ↔ ∃ c ∈ A.invariantField, f = c * g :=
  A.isWeightFamily.mem_iff_exists_mul (fun _ => Iff.rfl) hg hg0

/-- The weight lattice `M_X` (Lemma 11.1.2(3)): the weights `ℓ` with `K_ℓ ≠ 0` form a subgroup of `ℤ^r`. -/
noncomputable def weightLattice : AddSubgroup (Fin A.rank → ℤ) :=
  A.isWeightFamily.lattice

/-- Lemma 11.1.2(3): the subgroup `M_X` generated by the weights `ℓ` with `K_ℓ ≠ 0` is the set of these weights. -/
theorem mem_span_weights_iff {ℓ : Fin A.rank → ℤ} :
    ℓ ∈ Submodule.span ℤ {ℓ : Fin A.rank → ℤ | A.weight ℓ ≠ ⊥} ↔ A.weight ℓ ≠ ⊥ :=
  A.isWeightFamily.mem_span_iff

/-- Lemma 11.1.2(3): nonzero elements `t_i ∈ K_{ℓ_i}` for linearly independent weights `ℓ_i` are algebraically independent over `K^T`. The terms of a polynomial in the `t_i` lie in distinct weight subgroups. -/
theorem algebraicIndependent_of_mem_weight {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ}
    (hℓ : LinearIndependent ℤ ℓ) {t : Fin m → A.X.functionField} (ht : ∀ i, t i ∈ A.weight (ℓ i))
    (ht0 : ∀ i, t i ≠ 0) : AlgebraicIndependent A.invariantField t :=
  A.isWeightFamily.algebraicIndependent A.independent (fun _ => Iff.rfl) hℓ ht ht0

/-- The map `K^T[t_1^{±1}, ..., t_m^{±1}] → K` from the Laurent polynomial ring `K^T[ℤ^m]`, which sends the monomial of `e` to `t^e = ∏ t_i^{e_i}`. -/
noncomputable def laurentMap {m : ℕ} (t : Fin m → A.X.functionField) (ht0 : ∀ i, t i ≠ 0) :
    AddMonoidAlgebra A.invariantField (Fin m → ℤ) →ₐ[A.invariantField] A.X.functionField :=
  AddMonoidAlgebra.lift _ _ _
    { toFun e := ∏ i, t i ^ e.toAdd i
      map_one' := by simp
      map_mul' e e' := by
        simp only [toAdd_mul, Pi.add_apply, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => zpow_add₀ (ht0 i) _ _ }

/-- Lemma 11.1.2(3): Laurent monomials in nonzero `t_i ∈ K_{ℓ_i}` with linearly independent `ℓ_i` are linearly independent over `K^T`, so the map from the Laurent polynomial ring `K^T[t^{±1}]` to `K` is injective. The term of `t^e` lies in `K_{Σ e_i ℓ_i}`, distinct exponents give distinct weights, and the `K_ℓ` are independent. -/
theorem laurentMap_injective {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ} (hℓ : LinearIndependent ℤ ℓ)
    {t : Fin m → A.X.functionField} (ht : ∀ i, t i ∈ A.weight (ℓ i)) (ht0 : ∀ i, t i ≠ 0) :
    Function.Injective (A.laurentMap t ht0) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  rw [laurentMap, AddMonoidAlgebra.lift_apply', Finsupp.sum] at hp
  have hinj : Set.InjOn (fun e : Fin m → ℤ => ∑ i, e i • ℓ i) p.coeff.support := by
    intro e _ e' _ h
    have h0 := Fintype.linearIndependent_iff.1 hℓ (e - e') (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h)
    funext i
    exact sub_eq_zero.1 (h0 i)
  rw [← AddMonoidAlgebra.coeff_eq_zero]
  ext e
  by_cases he : e ∈ p.coeff.support
  · have h := iSupIndep.eq_zero_of_sum_eq_zero A.independent hinj (fun e _ => by
      have h := A.mul_mem_weight _ _ _ _ (p.coeff e).2 (A.prod_zpow_mem_weight ht e)
      rwa [zero_add] at h) hp he
    rcases mul_eq_zero.1 h with h | h
    · simpa using h
    · exact absurd h (show ∏ i, t i ^ e i ≠ 0 from
        Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ht0 i))
  · simpa using he

/-- Lemma 11.1.2(3): for nonzero `t_i ∈ K_{ℓ_i}`, where the `ℓ_i` span the weight lattice `M_X`, the image of the Laurent polynomial ring `K^T[t^{±1}]` in `K` is the sum of the `K_ℓ`. A nonzero `f ∈ K_ℓ` has `ℓ = Σ e_i ℓ_i`, and `f = c t^e` with `c ∈ K^T` because `K_ℓ` is a line over `K^T`. With `LinkFrame.laurentMap_injective` and a basis of `M_X`, the sum of the `K_ℓ`, which is direct by `LinkFrame.independent`, is the Laurent polynomial ring `K^T[t_1^{±1}, ..., t_j^{±1}]`. -/
theorem range_laurentMap {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ}
    (hspan : ∀ ℓ', A.weight ℓ' ≠ ⊥ → ℓ' ∈ Submodule.span ℤ (Set.range ℓ))
    {t : Fin m → A.X.functionField} (ht : ∀ i, t i ∈ A.weight (ℓ i)) (ht0 : ∀ i, t i ≠ 0) :
    Set.range (A.laurentMap t ht0) = ((⨆ ℓ', A.weight ℓ' : AddSubgroup A.X.functionField) : Set _) := by
  classical
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    rw [laurentMap, AddMonoidAlgebra.lift_apply', Finsupp.sum]
    refine sum_mem fun e _ => AddSubgroup.mem_iSup_of_mem (∑ i, e i • ℓ i) ?_
    have h := A.mul_mem_weight _ _ _ _ (p.coeff e).2 (A.prod_zpow_mem_weight ht e)
    rwa [zero_add] at h
  · intro hy
    refine AddSubgroup.iSup_induction (C := fun y => y ∈ Set.range (A.laurentMap t ht0)) _ hy
      (fun ℓ' f hf => ?_) ⟨0, map_zero _⟩ ?_
    · by_cases hf0 : f = 0
      · exact ⟨0, by rw [map_zero, hf0]⟩
      obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
        (hspan ℓ' (A.weight_ne_bot_iff.2 ⟨f, hf, hf0⟩))
      have hte := A.prod_zpow_mem_weight ht e
      rw [he] at hte
      obtain ⟨c, hc, rfl⟩ := (A.mem_weight_iff_exists_mul hte
        (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ht0 i))).1 hf
      refine ⟨AddMonoidAlgebra.single e ⟨c, hc⟩, ?_⟩
      rw [laurentMap, AddMonoidAlgebra.lift_single, Algebra.smul_def]
      rfl
    · rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨p + q, map_add _ _ _⟩

/-- Every `y ∈ K` has `y s ∈ B` for a nonzero `s` in the sum `B` of the `K_ℓ`. The field `K` is the fraction field of the ring of sections of the torus stable affine open set `U_x` at the generic point, and each section is a sum of homogeneous sections. -/
theorem exists_mul_mem_iSup_weight (y : A.X.functionField) :
    ∃ s ∈ ⨆ ℓ, A.weight ℓ, s ≠ 0 ∧ y * s ∈ ⨆ ℓ, A.weight ℓ := by
  let x := genericPoint A.X
  let U : A.X.Opens := A.stableOpen x
  have : Nonempty U := ⟨⟨x, A.mem_stableOpen x⟩⟩
  have : IsFractionRing Γ(A.X, U) A.X.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.X U (A.stableOpen x).2
  have hsec : ∀ a : Γ(A.X, U), algebraMap Γ(A.X, U) A.X.functionField a ∈ ⨆ ℓ, A.weight ℓ := by
    intro a
    have ha : sectionsToFunctionField U x (A.mem_stableOpen x) a ∈
        (sectionsToFunctionField U x (A.mem_stableOpen x)).range.toAddSubgroup := ⟨a, rfl⟩
    rw [A.graded x, sectionsToFunctionField_apply] at ha
    exact (iSup_mono fun _ => inf_le_right : (⨆ ℓ, _ ⊓ A.weight ℓ) ≤ ⨆ ℓ, A.weight ℓ) ha
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective Γ(A.X, U) y
  have hb0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := A.X.functionField) hb
  exact ⟨_, hsec b, hb0, by rw [div_mul_cancel₀ _ hb0]; exact hsec a⟩

/-- Lemma 11.1.2(4): nonzero elements `t_i ∈ K_{ℓ_i}`, for a basis `ℓ_1, ..., ℓ_j` of the weight lattice `M_X`, form a transcendence basis of `K` over `K^T`. A nonzero `f ∈ K_ℓ` is `c t^a / t^b` with `c ∈ K^T`; a section of a torus stable affine open set is a sum of such elements; and `K` is the fraction field of this ring of sections (`LinkFrame.exists_mul_mem_iSup_weight`). So every element of `K` lies in `K^T(t_1, ..., t_j)`. -/
theorem isTranscendenceBasis_of_mem_weight {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ}
    (hℓ : LinearIndependent ℤ ℓ)
    (hspan : ∀ ℓ', A.weight ℓ' ≠ ⊥ → ℓ' ∈ Submodule.span ℤ (Set.range ℓ))
    {t : Fin m → A.X.functionField} (ht : ∀ i, t i ∈ A.weight (ℓ i)) (ht0 : ∀ i, t i ≠ 0) :
    IsTranscendenceBasis A.invariantField t :=
  A.isWeightFamily.isTranscendenceBasis A.independent (fun _ => Iff.rfl)
    A.exists_mul_mem_iSup_weight hℓ hspan ht ht0

/-- `trdeg_k K = trdeg_k K^T + j(X)` (Lemma 11.1.2(4), `IsWeightFamily.trdeg_eq`). -/
theorem trdeg_eq_trdeg_invariantField_add :
    letI := A.algebraFunctionField
    Algebra.trdeg k A.X.functionField = Algebra.trdeg k A.invariantField + A.j := by
  let _ := A.algebraFunctionField
  have : IsScalarTower k A.invariantField A.X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact A.isWeightFamily.trdeg_eq A.independent (fun _ => Iff.rfl) A.exists_mul_mem_iSup_weight

/-- The transcendence degree of `K^T` over `k` is finite, so it is `n(A)`. It is at most `trdeg_k K`, which is finite. -/
theorem trdeg_invariantField : Algebra.trdeg k A.invariantField = A.n :=
  (Cardinal.cast_toNat_of_lt_aleph0 ((self_le_add_right _ _).trans_lt
    (A.trdeg_eq_trdeg_invariantField_add ▸ A.trdeg_lt_aleph0))).symm

/-- Lemma 11.1.2(4): `trdeg_k K = n(X) + j(X)`. Choose a basis `ℓ_1, ..., ℓ_j` of the weight lattice and nonzero `t_i ∈ K_{ℓ_i}`. They form a transcendence basis of `K` over `K^T`, so `trdeg_{K^T} K = j`, and `trdeg_k K = trdeg_k K^T + trdeg_{K^T} K`. -/
theorem trdeg_eq :
    letI := A.algebraFunctionField
    Algebra.trdeg k A.X.functionField = A.n + A.j := by
  rw [A.trdeg_eq_trdeg_invariantField_add, A.trdeg_invariantField]

/-- Let `B` be an additive subgroup of `K` that is the sum of its intersections with the `K_ℓ`, and let `f ∈ K_ℓ` with `f b = a` for `a, b ∈ B` and `b ≠ 0`. Then `f b' = a'` for some `a' ∈ B ∩ K_{ℓ+ν}` and nonzero `b' ∈ B ∩ K_ν`. Write `a = Σ_μ a_μ` and `b = Σ_ν b_ν` with homogeneous terms in `B`. The terms `f b_{μ-ℓ} - a_μ` lie in the independent subgroups `K_μ` and sum to `f b - a = 0`, so `f b_ν = a_{ℓ+ν}` for every `ν`. Take `ν` with `b_ν ≠ 0`. -/
theorem exists_mul_eq_of_isGradedBy {B : AddSubgroup A.X.functionField}
    (hB : IsGradedBy A.weight B) {ℓ : Fin A.rank → ℤ} {f a b : A.X.functionField}
    (hf : f ∈ A.weight ℓ) (ha : a ∈ B) (hb : b ∈ B) (hb0 : b ≠ 0) (hab : f * b = a) :
    ∃ ν, ∃ a' ∈ B ⊓ A.weight (ℓ + ν), ∃ b' ∈ B ⊓ A.weight ν, b' ≠ 0 ∧ f * b' = a' := by
  classical
  have hdec : ∀ y ∈ B, ∃ β : (Fin A.rank → ℤ) →₀ A.X.functionField,
      (∀ ν, β ν ∈ (B ⊓ A.weight ν).toIntSubmodule) ∧ (β.sum fun _ z => z) = y := by
    intro y hy
    rw [hB] at hy
    refine (Submodule.mem_iSup_iff_exists_finsupp _ y).1 ?_
    rw [← AddSubgroup.toIntSubmodule.map_iSup]
    exact hy
  obtain ⟨α, hα, rfl⟩ := hdec a ha
  obtain ⟨β, hβ, rfl⟩ := hdec b hb
  obtain ⟨ν, hν⟩ : β.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    exact hb0 (Finsupp.sum_zero_index)
  set s := α.support ∪ β.support.image (ℓ + ·)
  have hα_sum : ∑ μ ∈ s, α μ = α.sum fun _ z => z :=
    (Finsupp.sum_of_support_subset α Finset.subset_union_left (fun _ z => z) fun _ _ => rfl).symm
  have hβ_sum : ∑ μ ∈ s, β (μ - ℓ) = β.sum fun _ z => z := by
    have hsub := Finset.sum_subset (f := fun μ => β (μ - ℓ))
      (Finset.subset_union_right (s₁ := α.support) (s₂ := β.support.image (ℓ + ·)))
        fun μ _ hμ => Finsupp.notMem_support_iff.1 fun h =>
          hμ (Finset.mem_image.2 ⟨μ - ℓ, h, add_sub_cancel ℓ μ⟩)
    rw [← hsub, Finset.sum_image fun _ _ _ _ h => add_left_cancel h]
    simp only [add_sub_cancel_left]
    rfl
  have hsum : ∑ μ ∈ s, (f * β (μ - ℓ) - α μ) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hβ_sum, hα_sum, hab, sub_self]
  have h0 := iSupIndep.eq_zero_of_sum_eq_zero A.independent (Set.injOn_id _)
    (v := fun μ => f * β (μ - ℓ) - α μ) (fun μ _ => sub_mem (by
      have h := A.mul_mem_weight _ _ _ _ hf (AddSubgroup.mem_inf.1 (hβ (μ - ℓ))).2
      rwa [add_sub_cancel] at h) (AddSubgroup.mem_inf.1 (hα μ)).2) hsum
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hν))
  simp only [add_sub_cancel_left, sub_eq_zero] at h0
  exact ⟨ν, α (ℓ + ν), hα _, β ν, hβ ν, Finsupp.mem_support_iff.1 hν, h0⟩

/-- An affine open set `U` of `X` is torus stable if its ring of sections, as a subring of `K`, is the sum of its intersections with the `K_ℓ`. The open sets `U_x` of the frame are torus stable (`LinkFrame.isTorusStable_stableOpen`). -/
def IsTorusStable (U : A.X.affineOpens) : Prop :=
  ∀ x (hx : x ∈ (U : A.X.Opens)),
    IsGradedBy A.weight (sectionsToFunctionField (U : A.X.Opens) x hx).range.toAddSubgroup

/-- The open set `U_x` of the frame is torus stable. The map from its sections to `K` does not depend on the point. -/
theorem isTorusStable_stableOpen (x : A.X) : A.IsTorusStable (A.stableOpen x) := by
  intro y hy
  have : Nonempty (A.stableOpen x : A.X.Opens) := ⟨⟨y, hy⟩⟩
  have h : sectionsToFunctionField (A.stableOpen x : A.X.Opens) y hy =
      sectionsToFunctionField _ x (A.mem_stableOpen x) :=
    RingHom.ext fun r => by rw [sectionsToFunctionField_apply, sectionsToFunctionField_apply]
  rw [h]
  exact A.graded x

/-- Lemma 11.1.2(5): let `U = Spec B` be a torus stable affine open set and `f ∈ K_ℓ`. Then `f = a / b` with `a ∈ B_{ℓ+ν}` and nonzero `b ∈ B_ν` for some weight `ν`. Write `f = a / b` with `a, b ∈ B`, as `K` is the fraction field of `B`, and compare components (`LinkFrame.exists_mul_eq_of_isGradedBy`). -/
theorem exists_mul_eq_of_mem_weight_of_isTorusStable {U : A.X.affineOpens}
    (hU : A.IsTorusStable U) {x : A.X} (hx : x ∈ (U : A.X.Opens)) {ℓ : Fin A.rank → ℤ}
    {f : A.X.functionField} (hf : f ∈ A.weight ℓ) :
    ∃ ν, ∃ a b : Γ(A.X, U), sectionsToFunctionField (U : A.X.Opens) x hx a ∈ A.weight (ℓ + ν) ∧
      sectionsToFunctionField (U : A.X.Opens) x hx b ∈ A.weight ν ∧ b ≠ 0 ∧
        f * sectionsToFunctionField (U : A.X.Opens) x hx b =
          sectionsToFunctionField (U : A.X.Opens) x hx a := by
  have : Nonempty (U : A.X.Opens) := ⟨⟨x, hx⟩⟩
  have : IsFractionRing Γ(A.X, U) A.X.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.X _ U.2
  have hφ := sectionsToFunctionField_apply (U : A.X.Opens) x hx
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective Γ(A.X, U) f
  have hb0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := A.X.functionField) hb
  obtain ⟨ν, _, ha', _, hb', hb'0, h⟩ := A.exists_mul_eq_of_isGradedBy (hU x hx) hf ⟨a, rfl⟩
    ⟨b, rfl⟩ (by rwa [hφ]) (by rw [hφ, hφ, ← hab, div_mul_cancel₀ _ hb0])
  obtain ⟨ha', ha'ν⟩ := AddSubgroup.mem_inf.1 ha'
  obtain ⟨hb', hb'ν⟩ := AddSubgroup.mem_inf.1 hb'
  obtain ⟨a', rfl⟩ := RingHom.mem_range.1 ha'
  obtain ⟨b', rfl⟩ := RingHom.mem_range.1 hb'
  exact ⟨ν, a', b', ha'ν, hb'ν, fun h0 => hb'0 (by rw [h0, map_zero]), h⟩

/-- Definition 11.1.10: the codimension of a frame satisfies `m(A) ≤ n(A) + j(A)`, since `codim_A(z) ≤ trdeg_k K = n(A) + j(A)` at every point `z`. -/
theorem m_le_n_add_j : A.m ≤ A.n + A.j := by
  refine csSup_le' ?_
  rintro _ ⟨z, -, rfl⟩
  have h : A.codim z ≤
      (letI := A.algebraFunctionField; (Algebra.trdeg k A.X.functionField).toNat) :=
    Nat.sub_le _ _
  rwa [A.trdeg_eq, ← Nat.cast_add, Cardinal.toNat_natCast] at h

namespace FrameSystem

variable {A} {p : ℕ} (G : A.FrameSystem p)

/-- Proposition 11.3.3: the patching system of a frame satisfies P3 on `L_∅` with the bound `D = max(1, n(A) + j(A))`. The bound `trdeg_k K` of `FrameSystem.rationalRank` is `n(A) + j(A)` by Lemma 11.1.2(4). -/
theorem rationalRank_le_max (w : G.sys.L ∅) (n : ℕ) (ψ : Fin n → G.sys.PLFun ∅)
    (hψ : LinearIndependent ℚ (fun j => (ψ j).eval w)) : n ≤ max 1 (A.n + A.j) := by
  have h := G.rationalRank w n ψ hψ
  rw [A.trdeg_eq, ← Nat.cast_add, Cardinal.toNat_natCast] at h
  exact le_max_of_le_right h

end FrameSystem

end LinkFrame

end Singularity
