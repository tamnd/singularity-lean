/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5KindOne

/-!
# Full good rings of corank 2 from M (Target T5, Lemma 11.31.3)

This module serves Target T5 of issue #678. It proves the named statement `Singularity.T5KindOne.FullGoodRingOfPropertyM`. This is Lemma 11.31.3 of the handbook, Volume 9, with `A = k`, `Z = {x₁, …, x_m}` and corank `s = 2`. The proof is that of the corank 1 case `Singularity.T7GoodRing.goodRingMonomialOfPropertyM` (Lemma 3.50.6), done two times.

* `not_linearIndependent_of_hasFullValues`: if the values of `x₁, …, x_m` generate the value group, then no `m + 1` values are independent over `ℤ`.
* `exists_equiv_ne`: in a family of `m + 2` values that contains `m` independent values in its span, there is an element `j₀` such that `m` of the other elements have independent values.
* `exists_stage`: one step. Let `(η, u)` be a regular system of parameters of a state with `m + 2` elements, and let the values of `m` of the `η` be free. The lattice of `Singularity.T2ChartStep.exists_lattice` and the monomial transform `Singularity.T2MonomialTransform.monomialTransform` on the `m + 1` elements `η` give a later state with parameters `(u, t, z)`. Each unit times a monomial in `(η, u)` is a unit times a monomial in `z` times the same power of `u`.
* `exists_isFullGoodRingTwo`: the property M puts the `x_i` in monomial form on a state. Two steps of `exists_stage` then give a full good ring of corank 2 with parameters `(x', t₁, t₂)`. Each `x_i` is a unit times a Laurent monomial in `x'`.
* `fullGoodRingOfPropertyM`: the named statement `FullGoodRingOfPropertyM` holds.

The proof does not use the toric input [Ful93, Section 2.6] of the handbook. The monomial transform of Lemma 5.13.7 (`Singularity.T2MonomialTransform.monomialTransform`) does that work in Lean.

So Theorem 9.77.2 and Corollary 9.77.3 hold with no named hypothesis. The lemmas in the section `Consequences` are the results of `Singularity.Valuation.T5KindOne` without the hypothesis `FullGoodRingOfPropertyM`. The module does not use `Singularity.T5Termination.AlgebraicTypeTermination`, `SecondLevelExchange` or `AlgebraicTypeTerminationCellFour`.
-/

open IsLocalRing

open scoped Matrix

namespace Singularity

namespace T5FullGoodRing

open T2MonomialTransform T2ChartStep T7GoodRing T5KindOne T1DescentAssembly

universe u

/-! ### Values -/

section Values

variable {K : Type*} [Field K] {V : ValuationSubring K}

/-- If the values of `x₁, …, x_m` generate the value group, then each element of the value group, in additive notation, is in the span over `ℤ` of the values of the `x_i`. -/
theorem addValue_mem_span {m : ℕ} {x : Fin m → K} (hx : ∀ i, x i ≠ 0)
    (hfull : HasFullValues V x) (a : Additive V.ValueGroupˣ) :
    a ∈ Submodule.span ℤ
      (Set.range fun j => T3InseparableBase.addValue V (Units.mk0 (x j) (hx j))) := by
  obtain ⟨u, rfl⟩ := T3InseparableBase.addValue_surjective (V := V) a
  obtain ⟨c, hc⟩ := hfull (u : K) u.ne_zero
  have h3 : ∑ j, c j • T3InseparableBase.addValue V (Units.mk0 (x j) (hx j)) =
      T3InseparableBase.addValue V (∏ j, Units.mk0 (x j) (hx j) ^ c j) := by
    simp [T3InseparableBase.addValue, map_prod, ofMul_prod]
  have h4 : V.valuation (u : K) =
      V.valuation ((∏ j, Units.mk0 (x j) (hx j) ^ c j : Kˣ) : K) := by
    rw [hc, laurentMonomial_eq_units hx]
  have h5 : T3InseparableBase.addValue V u =
      T3InseparableBase.addValue V (∏ j, Units.mk0 (x j) (hx j) ^ c j) := by
    show Additive.ofMul _ = Additive.ofMul _
    congr 1
    ext
    simpa using h4
  rw [h5, ← h3]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- If the values of `x₁, …, x_m` generate the value group, then no `m + 1` elements of the value group are independent over `ℤ`. -/
theorem not_linearIndependent_of_hasFullValues {m : ℕ} {x : Fin m → K} (hx : ∀ i, x i ≠ 0)
    (hfull : HasFullValues V x) (w : Fin (m + 1) → Additive V.ValueGroupˣ) :
    ¬ LinearIndependent ℤ w := by
  classical
  intro hw
  have h1 := linearIndependent_le_span' (R := ℤ) w hw
    ((Finset.univ.image fun j => T3InseparableBase.addValue V (Units.mk0 (x j) (hx j)) :
      Finset (Additive V.ValueGroupˣ)) : Set (Additive V.ValueGroupˣ)) (by
      rintro _ ⟨i, rfl⟩
      have h := addValue_mem_span hx hfull (w i)
      rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ])
  simp only [Cardinal.mk_fin, Finset.coe_sort_coe, Fintype.card_coe, Nat.cast_le] at h1
  have h2 := h1.trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- If the values of `x₁, …, x_m` generate the value group, then the values of `m + 1` nonzero elements are not free. -/
theorem not_hasFreeValues_of_hasFullValues {m : ℕ} {x : Fin m → K} (hx : ∀ i, x i ≠ 0)
    (hfull : HasFullValues V x) (y : Fin (m + 1) → K) (hy : ∀ i, y i ≠ 0) :
    ¬ HasFreeValues V y := fun h =>
  not_linearIndependent_of_hasFullValues hx hfull _
    ((T3InseparableBase.hasFreeValues_iff' hy).1 h)

end Values

/-! ### A selection of independent values -/

section Selection

/-- **A selection of independent values, corank 2.** Let `v` be a family of `m + 2` elements of an abelian group in which no `m + 1` elements are independent over `ℤ`, and let the span of `v` contain `m` independent elements. Then there is an index `j₀` such that `m` of the other elements of the family are independent. -/
theorem exists_equiv_ne {G ι : Type*} [AddCommGroup G] [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hι : Fintype.card ι = m + 2) (v : ι → G)
    (hle : ∀ w : Fin (m + 1) → G, ¬ LinearIndependent ℤ w) {g : Fin m → G}
    (hg : LinearIndependent ℤ g) (hgv : ∀ i, g i ∈ Submodule.span ℤ (Set.range v)) :
    ∃ (j0 : ι) (e : Option (Fin m) ≃ {j // j ≠ j0}),
      LinearIndependent ℤ (fun i => v (e (some i))) := by
  have hv : ¬ LinearIndependent ℤ v := fun h => hle _ (h.comp
    (fun i => (Fintype.equivFinOfCardEq hι).symm (Fin.castSucc i))
    ((Fintype.equivFinOfCardEq hι).symm.injective.comp (Fin.castSucc_injective _)))
  obtain ⟨c, hc, j0, hj0⟩ := Fintype.not_linearIndependent_iff.1 hv
  set S := Submodule.span ℤ (Set.range fun j : {j // j ≠ j0} => v j) with hS
  have hmemS : ∀ j, j ≠ j0 → v j ∈ S := fun j hj => Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have hj0S : c j0 • v j0 ∈ S := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j => c j • v j) (Finset.mem_univ j0)
    rw [hc] at h1
    rw [eq_neg_of_add_eq_zero_left h1]
    exact neg_mem (Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (hmemS j (Finset.ne_of_mem_erase hj)))
  have hNv : ∀ j, c j0 • v j ∈ S := by
    intro j
    by_cases hj : j = j0
    · rw [hj]
      exact hj0S
    · exact Submodule.smul_mem _ _ (hmemS j hj)
  have hNspan : ∀ y ∈ Submodule.span ℤ (Set.range v), c j0 • y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hNv j
    | zero => rw [smul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | smul a y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ a hy
  have hNg : LinearIndependent ℤ (fun i => c j0 • g i) := by
    rw [Fintype.linearIndependent_iff] at hg ⊢
    intro d hd i
    have h1 := hg (fun i => d i * c j0) (by simpa only [mul_smul] using hd) i
    exact (mul_eq_zero.1 h1).resolve_right hj0
  have hcard : Fintype.card {j // j ≠ j0} = m + 1 := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe j0)
    rw [Fintype.card_option, hι] at h
    omega
  obtain ⟨e, he, -⟩ := exists_equiv_option hcard (fun j : {j // j ≠ j0} => v j) hle hNg
    (fun i => hNspan _ (hgv i))
  exact ⟨j0, e, he⟩

/-- A product over `ι` is the factor at `j₀` times the product over the other indices, through an equivalence `e`. -/
theorem prod_eq_mul_prod_equiv {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] {n : ℕ}
    (j0 : ι) (e : Option (Fin n) ≃ {j // j ≠ j0}) (f : ι → M) :
    ∏ j, f j = f j0 * ∏ o, f (e o) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne f j0]
  exact congrArg (f j0 * ·) (e.prod_comp fun j => f j.1).symm

end Selection

/-! ### One step -/

section Stage

open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- **One step of Lemma 11.31.3** (Volume 9 of the handbook, the proof of Lemma 3.50.6, Steps 5 and 6, with one passive parameter). Let `V` have residue field `k`, and let no `m + 1` nonzero elements have free values. Let `(A, {u} ∪ η)` be a state with `m + 2 = dim A` parameters, and let the values of `η_1, …, η_m` be free. Then there is a later state `A' ⊇ A` with the `m + 2` parameters `(u, t, z)`, and the values of `z` are free. Each element `w η^a u^b` with a unit `w` of `A` is `w' z^c u^b` with a unit `w'` of `A'`.

The lattice of `Singularity.T2ChartStep.exists_lattice` is for the `m + 1` elements `η`. The monomial transform `Singularity.T2MonomialTransform.monomialTransform` is for the `m + 2` elements `(η_none, u, η_1, …, η_m)`, and `u` is a monomial of exponent one in it. So `u` stays a parameter of `A'`. -/
theorem exists_stage {k F : Type u} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    {V : ValuationSubring F}
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1) {m : ℕ}
    (hrank : ∀ y : Fin (m + 1) → F, (∀ i, y i ≠ 0) → ¬ HasFreeValues V y)
    {A : Subalgebra k F} (η : Option (Fin m) → A) (u : A)
    (hS : IsState V A (insert u (Finset.univ.image η)))
    (hcard : (insert u (Finset.univ.image η)).card = m + 2)
    (hdim : ringKrullDim A = (m + 2 : ℕ))
    (hind : HasFreeValues V (fun i => (η (some i) : F)))
    {n : ℕ} (w : Fin n → A) (hw : ∀ j, IsUnit (w j)) (a : Fin n → Option (Fin m) → ℤ)
    (b : Fin n → ℤ) (y : Fin n → F)
    (hy : ∀ j, y j = (w j : F) * laurentMonomial (fun o => (η o : F)) (a j) * (u : F) ^ b j) :
    ∃ (A' : Subalgebra k F) (hAA' : A ≤ A') (z : Fin m → A') (t : A'),
      IsState V A' (insert (Subalgebra.inclusion hAA' u) (insert t (Finset.univ.image z))) ∧
      (insert (Subalgebra.inclusion hAA' u) (insert t (Finset.univ.image z))).card = m + 2 ∧
      ringKrullDim A' = (m + 2 : ℕ) ∧ HasFreeValues V (fun i => (z i : F)) ∧
      ∃ (w' : Fin n → A') (c : Fin n → Fin m → ℤ), (∀ j, IsUnit (w' j)) ∧
        ∀ j, y j = (w' j : F) * laurentMonomial (fun i => (z i : F)) (c j) * (u : F) ^ b j := by
  obtain ⟨hreg, hess, hfr, hmem, hdom, -⟩ := id hS
  have := hreg
  have := hess
  have := hfr
  have : IsLocalRing A := hreg.toIsLocalRing
  have : IsNoetherianRing A := isNoetherianRing_of_essFiniteType k A
  have hresA : ∀ a : A, ∃ c : k, ¬ IsUnit (a - algebraMap k A c) := fun a => by
    obtain ⟨c, hc⟩ := exists_sub_mem_maximalIdeal hmem hres a
    exact ⟨c, (mem_maximalIdeal _).1 hc⟩
  have hrsp : IsRegularSystemOfParameters (insert u (Finset.univ.image η)) :=
    ⟨hS.span_eq (by rw [hcard, hdim]), by rw [hcard, hdim]⟩
  have h0 : (0 : A) ∉ insert u (Finset.univ.image η) :=
    zero_notMem_of_isRegularSystemOfParameters hrsp
  have hmemD : ∀ d ∈ insert u (Finset.univ.image η), (d : F) ≠ 0 := fun d hd h => h0 (by
    rwa [show d = 0 from Subtype.ext h] at hd)
  have hlt : ∀ d ∈ insert u (Finset.univ.image η), V.valuation (d : F) < 1 := fun d hd =>
    hdom d (hS.not_isUnit hd)
  have hηmem : ∀ o, η o ∈ insert u (Finset.univ.image η) := fun o =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ o))
  have hult : V.valuation (u : F) < 1 := hlt u (Finset.mem_insert_self _ _)
  have hηlt : ∀ o, V.valuation ((η o : A) : F) < 1 := fun o => hlt _ (hηmem o)
  set ηF : Option (Fin m) → F := fun o => ((η o : A) : F) with hηF
  have hηF0 : ∀ o, ηF o ≠ 0 := fun o => hmemD _ (hηmem o)
  set τ : Option (Fin m) → V.ValueGroupˣ :=
    fun o => Units.mk0 (V.valuation (ηF o)) (by simpa using hηF0 o) with hτ_def
  have hτ : ∀ o, V.valuation (ηF o) = τ o := fun o => rfl
  have hind' : ∀ b : Fin m → ℤ, ∏ i, τ (some i) ^ b i = 1 → b = 0 := by
    intro b hb
    have h1 := T2ChainCharts.valuation_laurentMonomial_of (V := V) (y := fun i => ηF (some i))
      (fun i => hτ (some i)) b
    apply hind b
    exact h1.trans (by rw [hb, Units.val_one])
  -- A relation between the values of the `η`.
  have hlmcons : ∀ aa : Fin (m + 1) → ℤ,
      laurentMonomial (Fin.cons (ηF none) fun i => ηF (some i) : Fin (m + 1) → F) aa =
        ηF none ^ aa 0 * laurentMonomial (fun i => ηF (some i)) (fun i => aa i.succ) := by
    intro aa
    simp only [laurentMonomial, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hy0 : ∀ i, (Fin.cons (ηF none) fun i => ηF (some i) : Fin (m + 1) → F) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero]
      exact hηF0 none
    · rw [Fin.cons_succ]
      exact hηF0 (some i)
  obtain ⟨aa, haa1, haa0⟩ : ∃ aa : Fin (m + 1) → ℤ,
      V.valuation (laurentMonomial (Fin.cons (ηF none) fun i => ηF (some i) :
        Fin (m + 1) → F) aa) = 1 ∧ ¬ aa = 0 := by
    have h := hrank _ hy0
    simp only [HasFreeValues, not_forall] at h
    obtain ⟨aa, h1, h2⟩ := h
    exact ⟨aa, h1, h2⟩
  rw [hlmcons] at haa1
  have hn0 : aa 0 ≠ 0 := by
    intro h
    apply haa0
    rw [h, zpow_zero, one_mul] at haa1
    have h1 := hind (fun i => aa i.succ) haa1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using h
    · simpa using congrFun h1 i
  have hτrel : τ none ^ aa 0 * ∏ i, τ (some i) ^ aa i.succ = 1 := by
    apply Units.ext
    rw [map_mul, map_zpow₀, T2ChainCharts.valuation_laurentMonomial_of
      (fun i => hτ (some i)), hτ none] at haa1
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_one]
    exact haa1
  set H := Subgroup.closure (Set.range fun i => τ (some i)) with hH
  have hnH : τ none ^ aa 0 ∈ H := by
    rw [eq_inv_of_mul_eq_one_left hτrel]
    exact H.inv_mem (Subgroup.prod_mem _ fun i _ =>
      Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _)
  have he0 : H.relIndex (H ⊔ Subgroup.zpowers (τ none)) ≠ 0 := by
    rw [T2ChartStep.relIndex_sup_zpowers]
    refine (IsOfFinOrder.orderOf_pos ?_).ne'
    refine isOfFinOrder_iff_zpow_eq_one.2 ⟨aa 0, hn0, ?_⟩
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff]
    exact hnH
  -- The lattice.
  obtain ⟨Sv, hSv⟩ : ∃ Sv : Finset V.ValueGroupˣ, Sv = Finset.univ.image τ := ⟨_, rfl⟩
  have hτmem : ∀ o, τ o ∈ H ⊔ Subgroup.zpowers (τ none) := by
    rintro (_ | i)
    · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)
  have hSvτ : ∀ o, τ o ∈ Sv := fun o => by
    rw [hSv]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ o)
  have hSvc : ∀ s ∈ Sv, s ∈ H ⊔ Subgroup.zpowers (τ none) ∧ (s : V.ValueGroup) ≤ 1 := by
    intro s hs
    rw [hSv] at hs
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨hτmem o, by rw [← hτ o]; exact (hηlt o).le⟩
  obtain ⟨W, ρ, ζ', cf, θf, hWv, hζ'lt, -, hind'', hρv, -, -, hdec, -, hcfnn⟩ :=
    exists_lattice V hηF0 hτ hind' he0 rfl Sv hSvc
  have hρmem : laurentMonomial ηF ρ ∈ V :=
    (ValuationSubring.valuation_le_one_iff V _).mp hρv.le
  obtain ⟨c, hcv⟩ := hres _ hρmem
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hρv] at hcv
    exact lt_irrefl _ hcv
  have hcf0 : ∀ a, V.valuation (laurentMonomial ηF a) < 1 → cf a ≠ 0 := by
    intro a ha h0
    rw [hdec a, h0, laurentMonomial_zero, one_mul, map_zpow₀, hρv, one_zpow] at ha
    exact lt_irrefl _ ha
  have hcfs : ∀ i q, 0 ≤ cf (Pi.single i 1) q := fun i q =>
    hcfnn (Pi.single i 1) (τ i) (hSvτ i) (by rw [laurentMonomial_single, hτ]) q
  obtain ⟨B, hB⟩ : ∃ B : Option (Fin m) → Fin m → ℕ,
      B = fun i q => (cf (Pi.single i 1) q).toNat := ⟨_, rfl⟩
  have hBc : ∀ i q, (B i q : ℤ) = cf (Pi.single i 1) q := fun i q => by
    rw [hB]
    exact Int.toNat_of_nonneg (hcfs i q)
  have hηdec : ∀ i, ηF i = (∏ q, laurentMonomial ηF (W q) ^ B i q) *
      laurentMonomial ηF ρ ^ θf (Pi.single i 1) := by
    intro i
    have h := hdec (Pi.single i 1)
    rw [laurentMonomial_single] at h
    rw [h, laurentMonomial]
    congr 1
    exact Finset.prod_congr rfl fun q _ => by rw [← hBc, zpow_natCast]
  have hB0 : ∀ i, B i ≠ 0 := by
    intro i h0
    apply hcf0 (Pi.single i 1) (by rw [laurentMonomial_single]; exact hηlt i)
    funext q
    have h1 := hBc i q
    rw [h0] at h1
    simp only [Pi.zero_apply, Nat.cast_zero] at h1
    exact h1.symm
  -- The `m + 2` parameters `(η_none, u, η_1, …, η_m)`.
  obtain ⟨P, hPn, hP0, hPs⟩ : ∃ P : Option (Fin (m + 1)) → A, P none = η none ∧
      P (some 0) = u ∧ ∀ i, P (some i.succ) = η (some i) :=
    ⟨fun o => o.elim (η none) (Fin.cons u fun i => η (some i)), rfl, by simp, fun i => by simp⟩
  have hPimage : Finset.univ.image P = insert u (Finset.univ.image η) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨o, rfl⟩
      rcases o with _ | i
      · exact Or.inr ⟨none, hPn.symm⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact Or.inl hP0
        · exact Or.inr ⟨some i, (hPs i).symm⟩
    · rintro (rfl | ⟨o, rfl⟩)
      · exact ⟨some 0, hP0⟩
      · rcases o with _ | i
        · exact ⟨none, hPn⟩
        · exact ⟨some i.succ, hPs i⟩
  have hPinj : Function.Injective P := by
    have h1 : (Finset.univ.image P).card = (Finset.univ : Finset (Option (Fin (m + 1)))).card := by
      rw [hPimage, hcard, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    have h2 := Finset.card_image_iff.1 h1
    intro a b hab
    exact h2 (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab
  have hstP : IsState V A (Finset.univ.image P) := by
    rw [hPimage]
    exact hS
  obtain ⟨ext, hext⟩ : ∃ ext : (Option (Fin m) → ℤ) → ℤ → Option (Fin (m + 1)) → ℤ,
      ∀ a b, laurentMonomial (fun o => ((P o : A) : F)) (ext a b) =
        laurentMonomial ηF a * (u : F) ^ b := by
    refine ⟨fun a b o => o.elim (a none) (Fin.cons b fun i => a (some i)), fun a b => ?_⟩
    simp only [laurentMonomial, Fintype.prod_option, Fin.prod_univ_succ, Option.elim_none,
      Option.elim_some, Fin.cons_zero, Fin.cons_succ, hPn, hP0, hPs, hηF]
    ring
  obtain ⟨W', hW'0, hW's⟩ : ∃ W' : Fin (m + 1) → Option (Fin (m + 1)) → ℤ,
      W' 0 = ext 0 1 ∧ ∀ q, W' q.succ = ext (W q) 0 :=
    ⟨Fin.cons (ext 0 1) fun q => ext (W q) 0, by simp, fun q => by simp⟩
  have hlmW0 : laurentMonomial (fun o => ((P o : A) : F)) (W' 0) = (u : F) := by
    rw [hW'0, hext, laurentMonomial_zero, one_mul, zpow_one]
  have hlmWs : ∀ q, laurentMonomial (fun o => ((P o : A) : F)) (W' q.succ) =
      laurentMonomial ηF (W q) := fun q => by
    rw [hW's, hext, zpow_zero, mul_one]
  have hlmρ : laurentMonomial (fun o => ((P o : A) : F)) (ext ρ 0) = laurentMonomial ηF ρ := by
    rw [hext, zpow_zero, mul_one]
  obtain ⟨B', hBn0, hBns, hB00, hB0s, hBs0, hBss⟩ :
      ∃ B' : Option (Fin (m + 1)) → Fin (m + 1) → ℕ, B' none 0 = 0 ∧
        (∀ q : Fin m, B' none q.succ = B none q) ∧ B' (some 0) 0 = 1 ∧
        (∀ q : Fin m, B' (some 0) q.succ = 0) ∧ (∀ i : Fin m, B' (some i.succ) 0 = 0) ∧
        ∀ i q : Fin m, B' (some i.succ) q.succ = B (some i) q :=
    ⟨fun o => o.elim (Fin.cons 0 (B none))
      (Fin.cons (Fin.cons 1 0 : Fin (m + 1) → ℕ) fun i => (Fin.cons 0 (B (some i)) :
        Fin (m + 1) → ℕ)), by simp, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨θ', hθn, hθ0, hθs⟩ : ∃ θ' : Option (Fin (m + 1)) → ℤ,
      θ' none = θf (Pi.single none 1) ∧ θ' (some 0) = 0 ∧
        ∀ i, θ' (some i.succ) = θf (Pi.single (some i) 1) :=
    ⟨fun o => o.elim (θf (Pi.single none 1)) (Fin.cons 0 fun i => θf (Pi.single (some i) 1)),
      rfl, by simp, fun i => by simp⟩
  have hrel' : ∀ i, ((P i : A) : F) = (∏ q, laurentMonomial (fun o => ((P o : A) : F)) (W' q) ^
      B' i q) * laurentMonomial (fun o => ((P o : A) : F)) (ext ρ 0) ^ θ' i := by
    rintro (_ | i)
    · simp only [Fin.prod_univ_succ, hlmW0, hlmWs, hBn0, hBns, pow_zero, one_mul, hlmρ, hθn,
        hPn]
      exact hηdec none
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.prod_univ_succ, hlmW0, hlmWs, hB00, hB0s, pow_one, pow_zero,
          Finset.prod_const_one, mul_one, hθ0, zpow_zero, hP0]
      · simp only [Fin.prod_univ_succ, hlmW0, hlmWs, hBs0, hBss, pow_zero, one_mul, hlmρ, hθs,
          hPs]
        exact hηdec (some i)
  have hB'0 : ∀ i, B' i ≠ 0 := by
    rintro (_ | i)
    · intro h
      exact hB0 none (funext fun q => by simpa [hBns] using congrFun h q.succ)
    · refine Fin.cases ?_ (fun i => ?_) i
      · intro h
        simpa [hB00] using congrFun h 0
      · intro h
        exact hB0 (some i) (funext fun q => by simpa [hBss] using congrFun h q.succ)
  have hW'lt : ∀ q, V.valuation (laurentMonomial (fun o => ((P o : A) : F)) (W' q)) < 1 := by
    intro q
    refine Fin.cases ?_ (fun q => ?_) q
    · rw [hlmW0]
      exact hult
    · rw [hlmWs, hWv]
      exact hζ'lt q
  -- The monomial transform.
  obtain ⟨A', ζ, hAA', hζs, hζn, hst', hinj', hdim', -⟩ :=
    monomialTransform k F V A (m + 1) P hstP hPinj hdim hresA W' (ext ρ 0) B' θ' c hrel' hB'0
      hW'lt hc0 (by rw [hlmρ]; exact hcv)
  obtain ⟨hreg', -, -, -, -, -⟩ := id hst'
  have : IsLocalRing A' := hreg'.toIsLocalRing
  have hζ0 : ζ (some 0) = Subalgebra.inclusion hAA' u :=
    Subtype.ext (by rw [hζs, hlmW0, Subalgebra.coe_inclusion])
  have hζz : ∀ q, ((ζ (some q.succ) : A') : F) = laurentMonomial ηF (W q) := fun q => by
    rw [hζs, hlmWs]
  have hDeq : insert (Subalgebra.inclusion hAA' u) (insert (ζ none)
      (Finset.univ.image fun q : Fin m => ζ (some q.succ))) = Finset.univ.image ζ := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | ⟨q, rfl⟩)
      · exact ⟨some 0, hζ0⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some q.succ, rfl⟩
    · rintro ⟨o, rfl⟩
      rcases o with _ | q
      · exact Or.inr (Or.inl rfl)
      · refine Fin.cases ?_ (fun q => ?_) q
        · exact Or.inl hζ0
        · exact Or.inr (Or.inr ⟨q, rfl⟩)
  have hcardζ : (Finset.univ.image ζ).card = m + 2 := by
    rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_option,
      Fintype.card_fin]
  have hsA' : laurentMonomial ηF ρ ∈ A' := by
    have h := add_mem (ζ none).2 (A'.algebraMap_mem c)
    rwa [hζn, hlmρ, sub_add_cancel] at h
  have hsinv : (laurentMonomial ηF ρ)⁻¹ ∈ A' := hst'.inv_mem hsA' hρv
  obtain ⟨spw, hspw⟩ : ∃ spw : ℤ → A', ∀ θ, (spw θ : F) = laurentMonomial ηF ρ ^ θ :=
    ⟨fun θ => ⟨_, zpow_mem_of_inv_mem hsA' hsinv θ⟩, fun θ => rfl⟩
  have hspwU : ∀ θ, IsUnit (spw θ) := fun θ =>
    hst'.isUnit_of_valuation_eq_one (by rw [hspw, map_zpow₀, hρv, one_zpow])
  have hzfun : (fun q : Fin m => ((ζ (some q.succ) : A') : F)) =
      fun q => laurentMonomial ηF (W q) :=
    funext hζz
  refine ⟨A', hAA', fun q : Fin m => ζ (some q.succ), ζ none, by rw [hDeq]; exact hst',
    by rw [hDeq, hcardζ], hdim', ?_, ?_⟩
  · intro b hb
    have h2 : V.valuation (laurentMonomial (fun q : Fin m => ((ζ (some q.succ) : A') : F)) b) =
        ((∏ q, ζ' q ^ b q : V.ValueGroupˣ) : V.ValueGroup) := by
      rw [hzfun]
      exact T2ChainCharts.valuation_laurentMonomial_of hWv b
    exact hind'' b (Units.val_eq_one.1 (h2.symm.trans hb))
  · refine ⟨fun j => Subalgebra.inclusion hAA' (w j) * spw (θf (a j)), fun j => cf (a j),
      fun j => ((hw j).map _).mul (hspwU _), fun j => ?_⟩
    beta_reduce
    have hlmz : laurentMonomial (fun q : Fin m => ((ζ (some q.succ) : A') : F)) (cf (a j)) =
        laurentMonomial (fun q => laurentMonomial ηF (W q)) (cf (a j)) := by
      rw [hzfun]
    rw [hy j, Subalgebra.coe_mul, Subalgebra.coe_inclusion, hspw, hlmz, hdec (a j)]
    ring

end Stage

/-! ### Lemma 11.31.3 -/

section Main

open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- **Good rings from M, the full form** (Volume 9, Lemma 11.31.3 of the handbook, with `A = k`, `Z = {x₁, …, x_m}` and `s = 2`). Let `k` be algebraically closed, and let `V` have residue field `k` and `trdeg_k F = m + 2`. Let the values of `x` form a basis of the value group, and assume M(`F`). Then `F` has a full good ring `A` of corank 2 with parameters `(x', t₁, t₂)` such that each `x_i` is a unit of `A` times a Laurent monomial in `x'`.

The property M gives a state `(A₁, D₁)` on which each `x_i` is a monomial. Complete `D₁` to a regular system of parameters `T` with `m + 2` elements. By `exists_equiv_ne`, there is `j₀ ∈ T` such that `m` of the other elements have free values. The first step `exists_stage` keeps `j₀` passive. The second step keeps the new parameter `t` passive, and `j₀` is a monomial of the step. -/
theorem exists_isFullGoodRingTwo {k F : Type u} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] {V : ValuationSubring F}
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1) {m : ℕ}
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) {x : Fin m → F} (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x) (hM : HasPropertyM k V) :
    ∃ (A : Subalgebra k F) (x' : Fin m → A) (t₁ t₂ : A), IsFullGoodRingTwo k V A x' t₁ t₂ ∧
      ∃ (w : Fin m → Aˣ) (a : Matrix (Fin m) (Fin m) ℤ),
        ∀ i, x i = ((w i : A) : F) * laurentMonomial (fun j => (x' j : F)) (a i) := by
  have hle := not_linearIndependent_of_hasFullValues hx hfull
  have hrank := not_hasFreeValues_of_hasFullValues hx hfull
  -- Step 1: a state on which each `x_i` is a monomial.
  obtain ⟨⟨A0, D0, hst0⟩, hMs⟩ := hM
  obtain ⟨A1, D1, ⟨hst1, -, -⟩, hmono, -⟩ := hMs A0 D0 hst0 (Finset.univ.image x) (by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact hx i)
  obtain ⟨hreg, hess, hfr, hmem, hdom, s', hdisj, hrsp⟩ := id hst1
  have := hreg
  have := hess
  have := hfr
  have : IsLocalRing A1 := hreg.toIsLocalRing
  have : IsNoetherianRing A1 := isNoetherianRing_of_essFiniteType k A1
  have hresA : ∀ a : A1, ∃ c : k, ¬ IsUnit (a - algebraMap k A1 c) := fun a => by
    obtain ⟨c, hc⟩ := exists_sub_mem_maximalIdeal hmem hres a
    exact ⟨c, (mem_maximalIdeal _).1 hc⟩
  obtain ⟨T, hrsp, hD1T⟩ : ∃ T : Finset A1, IsRegularSystemOfParameters T ∧ D1 ⊆ T :=
    ⟨_, hrsp, by convert Finset.subset_union_left (s₁ := D1) (s₂ := s')⟩
  have hdim : ringKrullDim A1 = (m + 2 : ℕ) := by
    obtain ⟨n, xs, hxs, hn⟩ := exists_isTranscendenceBasis_ringKrullDim A1 hresA
    have h := hxs.lift_cardinalMk_eq_trdeg
    rw [htr] at h
    simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Nat.cast_inj] at h
    rw [hn, h]
  have hTcard : T.card = m + 2 := by
    have h := hrsp.2
    rw [hdim] at h
    exact_mod_cast h
  have hT0 : ∀ d ∈ T, (d : F) ≠ 0 := fun d hd h0 =>
    IsRegularSystemOfParameters.ne_zero_of_mem hrsp hd (Subtype.ext h0)
  -- Step 2: the values of `T`.
  obtain ⟨v, hv⟩ : ∃ v : T → Additive V.ValueGroupˣ,
      v = fun d : T => T3InseparableBase.addValue V (Units.mk0 ((d : A1) : F) (hT0 d.1 d.2)) :=
    ⟨_, rfl⟩
  have hmonoT : ∀ i, ∃ w : A1, IsUnit w ∧ ∃ aT : T → ℤ,
      x i = (w : F) * laurentMonomial (fun d : T => ((d : A1) : F)) aT := by
    intro i
    obtain ⟨w, hw, a, ha⟩ := hmono (x i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    refine ⟨w, hw, fun d => if (d : A1) ∈ D1 then a d else 0, ?_⟩
    rw [ha]
    congr 1
    rw [laurentMonomial]
    calc ∏ d ∈ D1, ((d : A1) : F) ^ a d
        = ∏ d ∈ T, (if d ∈ D1 then ((d : A1) : F) ^ a d else 1) := by
          rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hD1T]
      _ = ∏ d : T, ((d : A1) : F) ^ (if (d : A1) ∈ D1 then a d else 0) := by
          rw [← Finset.prod_coe_sort T]
          refine Finset.prod_congr rfl fun d _ => ?_
          split_ifs <;> simp
  have haddv : ∀ w : A1, IsUnit w → ∀ (aT : T → ℤ)
      (h0 : (w : F) * laurentMonomial (fun d : T => ((d : A1) : F)) aT ≠ 0),
      T3InseparableBase.addValue V (Units.mk0 _ h0) = ∑ d, aT d • v d := by
    intro w hw aT h0
    have hw0 : (w : F) ≠ 0 := fun h => hw.ne_zero (Subtype.ext h)
    have e1 : Units.mk0 _ h0 = Units.mk0 (w : F) hw0 *
        ∏ d : T, Units.mk0 ((d : A1) : F) (hT0 d.1 d.2) ^ aT d := by
      ext
      simp [laurentMonomial]
    have hvu : T3InseparableBase.addValue V (Units.mk0 (w : F) hw0) = 0 := by
      have h1 := hst1.valuation_eq_one_of_isUnit hw
      show Additive.ofMul _ = Additive.ofMul 1
      congr 1
      ext
      simpa using h1
    rw [e1, T3InseparableBase.addValue_mul, hvu, zero_add, hv]
    simp [T3InseparableBase.addValue, map_prod, ofMul_prod]
  have hgv : ∀ i, T3InseparableBase.addValue V (Units.mk0 (x i) (hx i)) ∈
      Submodule.span ℤ (Set.range v) := by
    intro i
    obtain ⟨w, hw, aT, haT⟩ := hmonoT i
    have h0 : (w : F) * laurentMonomial (fun d : T => ((d : A1) : F)) aT ≠ 0 := by
      rw [← haT]
      exact hx i
    have h1 : Units.mk0 (x i) (hx i) = Units.mk0 _ h0 := Units.ext haT
    rw [h1, haddv w hw aT h0]
    exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
  -- Step 3: an element `j₀` of `T` and `m` other elements with free values.
  obtain ⟨j0, e, he_ind⟩ := exists_equiv_ne (by rw [Fintype.card_coe, hTcard]) v hle
    ((T3InseparableBase.hasFreeValues_iff' hx).1 hfree) hgv
  have hTeq : insert (j0 : A1) (Finset.univ.image fun o => ((e o).1 : A1)) = T := by
    ext d
    rw [Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨o, -, rfl⟩)
      · exact j0.2
      · exact (e o).1.2
    · intro hd
      by_cases h : (⟨d, hd⟩ : T) = j0
      · exact Or.inl (congrArg Subtype.val h)
      · refine Or.inr ⟨e.symm ⟨⟨d, hd⟩, h⟩, Finset.mem_univ _, ?_⟩
        rw [Equiv.apply_symm_apply]
  have hS1 : IsState V A1 (insert (j0 : A1) (Finset.univ.image fun o => ((e o).1 : A1))) := by
    rw [hTeq]
    exact (hst1.of_span_eq hdim hrsp.1 hTcard.le).1
  have hcard1 : (insert (j0 : A1) (Finset.univ.image fun o => ((e o).1 : A1))).card = m + 2 := by
    rw [hTeq, hTcard]
  have hind1 : HasFreeValues V (fun i => ((((e (some i)).1 : A1)) : F)) :=
    (T3InseparableBase.hasFreeValues_iff' (fun i => hT0 _ (e (some i)).1.2)).2 (by
      rw [hv] at he_ind
      exact he_ind)
  choose! wU hwU aT haT using hmonoT
  have hx1 : ∀ i, x i = (wU i : F) * laurentMonomial (fun o => (((e o).1 : A1) : F))
      (fun o => aT i (e o)) * ((j0 : A1) : F) ^ aT i j0 := by
    intro i
    rw [haT i]
    simp only [laurentMonomial]
    rw [prod_eq_mul_prod_equiv j0 e]
    ring
  -- Step 4: the first step, with `j₀` passive.
  obtain ⟨A2, h12, z1, t1, hS2, hcard2, hdim2, hfree2, w1, c1, hw1, hx2⟩ :=
    exists_stage hres hrank (fun o => ((e o).1 : A1)) (j0 : A1) hS1 hcard1 hdim hind1 wU hwU
      (fun i o => aT i (e o)) (fun i => aT i j0) x hx1
  -- Step 5: the second step, with `t1` passive.
  have himg2 : insert t1 (Finset.univ.image fun o : Option (Fin m) =>
      o.elim (Subalgebra.inclusion h12 (j0 : A1)) z1) =
      insert (Subalgebra.inclusion h12 (j0 : A1)) (insert t1 (Finset.univ.image z1)) := by
    rw [image_elim, Finset.insert_comm]
  have hx2' : ∀ i, x i = ((w1 i : A2) : F) * laurentMonomial (fun o : Option (Fin m) =>
      ((o.elim (Subalgebra.inclusion h12 (j0 : A1)) z1 : A2) : F))
      (fun o => o.elim (aT i j0) (c1 i)) * (t1 : F) ^ (0 : ℤ) := by
    intro i
    rw [hx2 i, zpow_zero, mul_one]
    simp only [laurentMonomial, Fintype.prod_option, Option.elim_none, Option.elim_some,
      Subalgebra.coe_inclusion]
    ring
  obtain ⟨A3, h23, z2, t2, hS3, hcard3, hdim3, hfree3, w2, c2, hw2, hx3⟩ :=
    exists_stage hres hrank (fun o : Option (Fin m) =>
      o.elim (Subalgebra.inclusion h12 (j0 : A1)) z1) t1 (by rw [himg2]; exact hS2)
      (by rw [himg2]; exact hcard2) hdim2 hfree2 w1 hw1 (fun i o => o.elim (aT i j0) (c1 i))
      (fun _ => 0) x hx2'
  have hx3' : ∀ i, x i = ((w2 i : A3) : F) * laurentMonomial (fun q => (z2 q : F)) (c2 i) := by
    intro i
    rw [hx3 i, zpow_zero, mul_one]
  -- Step 6: the full good ring.
  obtain ⟨hreg3, hess3, hfr3, hmem3, hdom3, -⟩ := id hS3
  have : IsLocalRing A3 := hreg3.toIsLocalRing
  have := hess3
  have : IsNoetherianRing A3 := isNoetherianRing_of_essFiniteType k A3
  have hrsp3 : IsRegularSystemOfParameters
      (insert (Subalgebra.inclusion h23 t1) (insert t2 (Finset.univ.image z2))) :=
    ⟨hS3.span_eq (by rw [hcard3, hdim3]), by rw [hcard3, hdim3]⟩
  have h03 := zero_notMem_of_isRegularSystemOfParameters hrsp3
  have hz20 : ∀ j, ((z2 j : A3) : F) ≠ 0 := fun j h => by
    have hj : z2 j ∈ insert (Subalgebra.inclusion h23 t1) (insert t2 (Finset.univ.image z2)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [show z2 j = 0 from Subtype.ext h] at hj
    exact h03 hj
  have hfull3 : HasFullValues V (fun j => ((z2 j : A3) : F)) := by
    intro y hy
    obtain ⟨c, hc⟩ := hfull y hy
    refine ⟨c ᵥ* (c2 : Matrix (Fin m) (Fin m) ℤ), ?_⟩
    have hxfun : x = fun i => ((w2 i : A3) : F) * laurentMonomial (fun q => (z2 q : F)) (c2 i) :=
      funext hx3'
    rw [hc, hxfun, laurentMonomial_mul_pi,
      laurentMonomial_vecMul hz20 c (c2 : Matrix (Fin m) (Fin m) ℤ), map_mul,
      valuation_laurentMonomial_eq_one (fun i => hS3.valuation_eq_one_of_isUnit (hw2 i)), one_mul]
  refine ⟨A3, z2, t2, Subalgebra.inclusion h23 t1,
    ⟨hreg3, hess3, hfr3, hmem3, hdom3, hrsp3, hcard3, hfree3, hfull3⟩,
    fun i => (hw2 i).unit, c2, fun i => ?_⟩
  rw [IsUnit.unit_spec]
  exact hx3' i

/-- **Lemma 11.31.3 holds** (Volume 9 of the handbook, with `A = k`, `Z = {x₁, …, x_m}` and `s = 2`). The named statement `Singularity.T5KindOne.FullGoodRingOfPropertyM` is true. The proof does not use that `F` is a function field, that `V` has rank 1, or that `m > 0`. -/
theorem fullGoodRingOfPropertyM (p : ℕ) : FullGoodRingOfPropertyM.{u} p := by
  intro _ k F _ _ _ _ _ V _ _ hres _ m _ htr x hx hfree hfull hM
  exact exists_isFullGoodRingTwo hres htr hx hfree hfull hM

end Main

/-! ### Theorem 9.77.2 and its corollaries -/

section Consequences

open IntermediateField T5ExchangeTauOne

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

/-- **Theorem 9.77.2, part 2** (Volume 9 of the handbook). Let `(F, V)` be a pair of `𝒫_m` and let the values of `x` form a basis of the value group. If M(`F`) holds, then `F` has a full good ring of corank 2 with parameters `(x'', t₁, t₂)` and `k(x'') = k(x)`. -/
theorem exists_isFullGoodRingTwo_of_hasPropertyM (hp : p.Prime)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x) (hM : HasPropertyM k V) :
    ∃ (A : Subalgebra k F) (x'' : Fin m → A) (t₁ t₂ : A), IsFullGoodRingTwo k V A x'' t₁ t₂ ∧
      adjoin k (Set.range fun j => ((x'' j : A) : F)) = adjoin k (Set.range x) :=
  T5KindOne.exists_isFullGoodRingTwo_of_hasPropertyM (fullGoodRingOfPropertyM p) hp hk hV hres
    hfg hm htr hx hfree hfull hM

/-- **Theorem 9.77.2, part 1** (Volume 9 of the handbook). Let `(F, V)` be a pair of `𝒫_m`, let the values of `x` form a basis of the value group, and let `W` lie over `V`. If M(`F`) holds, then there are `t₁, t₂ ∈ F` with `F ⊆ h(K₀(t₁, t₂))`. There is no hypothesis on `τ`, and T5-M(`m`) is not assumed. -/
theorem exists_le_henselization_of_hasPropertyM (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x) (hM : HasPropertyM k V) :
    ∃ t₁ t₂ : F, (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert (algebraMap F Ω t₂) (insert (algebraMap F Ω t₁)
        (Set.range (algebraMap F Ω ∘ x))))) :=
  T5KindOne.exists_le_henselization_of_hasPropertyM (fullGoodRingOfPropertyM p) hp hW hk hV
    hres hfg hm htr hx hfree hfull hM

/-- **Theorem 9.77.2, part 1, kind (K1)** (Volume 9 of the handbook). M(`F`) gives kind (K1), with the given value basis `x`. -/
theorem isKindOne_of_hasPropertyM (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x) (hM : HasPropertyM k V) :
    IsKindOne k W x :=
  T5KindOne.isKindOne_of_hasPropertyM (fullGoodRingOfPropertyM p) hp hW hk hV hres hfg hm htr hx
    hfree hfull hM

/-- **Corollary 9.77.3, the first claim** (Volume 9 of the handbook). Off kind (K1), M fails. -/
theorem not_hasPropertyM_of_not_isKindOne (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x) (h1 : ¬ IsKindOne k W x) :
    ¬ HasPropertyM k V :=
  T5KindOne.not_hasPropertyM_of_not_isKindOne (fullGoodRingOfPropertyM p) hp hW hk hV hres hfg hm
    htr hx hfree hfull h1

/-- **Corollary 9.77.3, the kinds (K2), (K3) and (K4)** (Volume 9 of the handbook). M fails on each pair of kind (K2), (K3) or (K4). In particular Question 9.74.6 has the answer no at each instance. -/
theorem not_hasPropertyM_of_kinds (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x)
    (h : IsKindTwo k W x ∨ IsKindThree k W x ∨ IsKindFour k W x) : ¬ HasPropertyM k V :=
  T5KindOne.not_hasPropertyM_of_kinds (fullGoodRingOfPropertyM p) hp hW hk hV hres hfg hm htr hx
    hfree hfull h

/-- **Corollary 9.77.3, part 5** (Volume 9 of the handbook). If M(`F`) holds, then the pair has none of the kinds (K2), (K3) and (K4). So M on all of `𝒫_m` gives (K2) = (K3) = (K4) = ∅. -/
theorem not_kinds_of_hasPropertyM (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x) (hM : HasPropertyM k V) :
    ¬ IsKindTwo k W x ∧ ¬ IsKindThree k W x ∧ ¬ IsKindFour k W x :=
  T5KindOne.not_kinds_of_hasPropertyM (fullGoodRingOfPropertyM p) hp hW hk hV hres hfg hm htr hx
    hfree hfull hM

/-- **Corollary 9.77.4, part 4** (Volume 9 of the handbook). Let M hold on each pair of kind (K1), as Theorem 9.66.6, part 3, gives under (N1) and (N2). Then M(`F`) holds if and only if the pair has kind (K1). The conclusion of Theorem 9.66.6, part 3, at this pair is the hypothesis `hK1`. On (O)_G, `Singularity.T5KindOneM.hasPropertyM_iff_isKindOne` is this result without `hK1`, under (N1), (N2) and Theorem 9.8.4. -/
theorem hasPropertyM_iff_isKindOne (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x)
    (hK1 : IsKindOne k W x → HasPropertyM k V) : HasPropertyM k V ↔ IsKindOne k W x :=
  T5KindOne.hasPropertyM_iff_isKindOne (fullGoodRingOfPropertyM p) hp hW hk hV hres hfg hm htr hx
    hfree hfull hK1

section ClassOG

open T5KindsTwoToFour

/-- **Theorem 9.77.2, part 1, on (O)_G** (Volume 9 of the handbook). If a pair `(F, x)` of (O)_G has M, then it has kind (K1). -/
theorem isKindOne_of_isClassOG_of_hasPropertyM (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOG k V W x) (hM : HasPropertyM k V) :
    IsKindOne k W x :=
  T5KindOne.isKindOne_of_isClassOG_of_hasPropertyM (fullGoodRingOfPropertyM p) hp hW hk hV hO hM

/-- **Corollary 9.77.3 on (O)_G** (Volume 9 of the handbook). M fails on each pair of (O)_G of kind (K2), (K3) or (K4). -/
theorem not_hasPropertyM_of_isClassOG_of_kinds (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOG k V W x)
    (h : IsKindTwo k W x ∨ IsKindThree k W x ∨ IsKindFour k W x) : ¬ HasPropertyM k V :=
  T5KindOne.not_hasPropertyM_of_isClassOG_of_kinds (fullGoodRingOfPropertyM p) hp hW hk hV hO h

/-- **Question 9.74.6 has the answer no at each instance** (Volume 9, Corollary 9.77.3 of the handbook). M fails on each pair of (O)_G of kind (K2). -/
theorem not_hasPropertyM_of_isClassOG_of_isKindTwo (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOG k V W x) (h2 : IsKindTwo k W x) :
    ¬ HasPropertyM k V :=
  T5KindOne.not_hasPropertyM_of_isClassOG_of_isKindTwo (fullGoodRingOfPropertyM p) hp hW hk hV hO
    h2

/-- **Corollary 9.77.3, part 3, for Question 9.74.6** (Volume 9 of the handbook). A positive answer to Question 9.74.6 (`T5KindsTwoToFour.PropertyMKindTwo`) is the same as (K2-EMPTY) on (O)_G. -/
theorem propertyMKindTwo_iff_kindTwoEmptyClassOG :
    PropertyMKindTwo.{u} p ↔ KindTwoEmptyClassOG.{u} p :=
  T5KindOne.propertyMKindTwo_iff_kindTwoEmptyClassOG (fullGoodRingOfPropertyM p)

end ClassOG

end Consequences

end T5FullGoodRing

end Singularity
