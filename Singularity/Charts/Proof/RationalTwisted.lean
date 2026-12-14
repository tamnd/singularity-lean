/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.RationalAbsorbing
import Singularity.Charts.Proof.AbsorbingTwisted

/-!
# The twisted P3 for rational letters

Item P3 of Lemma AB (Statement C, Section 21.3 of Volume 10) in the form that Lemma AB uses. The
letters are group elements `g_j(β)`, given for the parameters `β` where a denominator `h` does not
vanish, the columns form a cocycle `M`, and the group acts by conjugation with characters `D` of
τ-degree `0`. The untwisted letters `N_j = M_j D_j` are rational with denominator `h`.

* A homomorphism commutes with words, so `M_w D_w` is the word in the `N_j`
  (`mul_untwist_wordFamily`).
* At algebraically independent parameters the rank of a rational family is the transcendence
  degree of its coordinates (`lift_polyRank_eq_trdeg_rat`).
* The coordinates of `x y` have transcendence degree at most the sum for `x` and `y`, and an element
  of τ-degree `0` contributes at most `#ι`.
* The entry point `exists_degLE_twisted_on`: a bound `r` on the transcendence degree of the actual
  word columns at one algebraically independent point per word gives the τ-degree bound
  `m n d₀` with `m ≤ r + #ι` for every word, wherever its denominator does not vanish.
-/

namespace Singularity.Charts.AbsorbingWord

open MvPolynomial Singularity.Charts.BoundaryCocycle

universe u v w

variable {K₀ : Type u} {κ : Type v} {T : Type*} {ι : Type w} [Field K₀] [Field κ] [Algebra K₀ κ]
  [Monoid T] {C : Coords K₀ κ T ι}

omit [Field κ] in
/-- A homomorphism commutes with word families. -/
theorem map_wordFamily {G T' : Type*} [Monoid G] [Monoid T'] (N : G →* T') {n : ℕ} {σ : Type*}
    (g : Fin n → (σ → κ) → G) :
    ∀ (w : List (Fin n)) (β : Fin w.length × σ → κ),
      N (wordFamily g w β) = wordFamily (fun j β => N (g j β)) w β
  | [], _ => map_one N
  | j :: w, β => by
    rw [wordFamily, wordFamily, map_mul, map_wordFamily N g w]

/-- **Untwisting along words.** If `G` acts by conjugation with `D`, the word column times the
character of the word is the word in the untwisted letters `M_j D_j`. -/
theorem mul_untwist_wordFamily {G : Type*} [Group G] [MulDistribMulAction G T] (D : G →* Tˣ)
    (hD : ∀ (x : G) (y : T), x • y = D x * y * ↑(D x)⁻¹) {M : G → Tˣ} (hM : IsCocycle M)
    {n : ℕ} {σ : Type*} (g : Fin n → (σ → κ) → G) (w : List (Fin n))
    (β : Fin w.length × σ → κ) :
    (M (wordFamily g w β) : T) * D (wordFamily g w β) =
      wordFamily (fun j β => (M (g j β) : T) * D (g j β)) w β := by
  let N : G →* Tˣ :=
    { toFun := fun x => M x * D x
      map_one' := by simp [hM.apply_one]
      map_mul' := hM.untwist D hD }
  simpa [N] using map_wordFamily ((Units.coeHom T).comp N) g w β

/-- At algebraically independent parameters, the rank of a rational family is the transcendence
degree of its coordinates. -/
theorem lift_polyRank_eq_trdeg_rat [Infinite κ] {σ : Type*} {h : MvPolynomial σ K₀} (hh : h ≠ 0)
    {F : (σ → κ) → T} (hF : IsRatFamily C h F) {β : σ → κ} (hβ : AlgebraicIndependent K₀ β) :
    Cardinal.lift.{v} (polyRank C F) =
      Cardinal.lift.{max u w}
        (Algebra.trdeg K₀ (Algebra.adjoin K₀ (Set.range (C.coord (F β))))) := by
  obtain ⟨⟨P, k, hP⟩, -, hgood⟩ := hF
  have hinj := algebraicIndependent_iff_injective_aeval.mp hβ
  have hβh : aeval β h ≠ 0 := fun e => hh (hinj (by rw [e, map_zero]))
  have hI : vanishingIdeal C F = RingHom.ker (aeval (C.coord (F β))) := by
    ext f
    rw [RingHom.mem_ker]
    obtain ⟨m, Ψ, hΨ⟩ := exists_mul_pow_eq_aeval (κ := κ) h P k f
    rw [mem_vanishingIdeal_iff_of_isRatFamily hh hgood hP hΨ]
    have e := hΨ β _ (hP β · hβh)
    constructor
    · rintro rfl
      rw [map_zero] at e
      exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ hβh)
    · intro hf
      apply hinj
      rw [← e, hf, zero_mul, map_zero]
  let e := ((Ideal.quotientEquivAlgOfEq K₀ (hI.trans (AlgHom.ker_rangeRestrict _).symm)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (aeval (C.coord (F β))).rangeRestrict_surjective)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval K₀ (C.coord (F β))).symm)
  exact e.lift_trdeg_eq

/-- The coordinates of a product have transcendence degree at most the sum for the factors. -/
theorem trdeg_coord_mul_le (x y : T) :
    Algebra.trdeg K₀ (Algebra.adjoin K₀ (Set.range (C.coord (x * y)))) ≤
      Algebra.trdeg K₀ (Algebra.adjoin K₀ (Set.range (C.coord x))) +
        Algebra.trdeg K₀ (Algebra.adjoin K₀ (Set.range (C.coord y))) := by
  have : FaithfulSMul K₀ κ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K₀ κ).injective
  have hle : Algebra.adjoin K₀ (Set.range (C.coord (x * y))) ≤
      Algebra.adjoin K₀ (Set.range (C.coord x) ∪ Set.range (C.coord y)) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨c, rfl⟩
    rw [C.coord_mul, ← Set.Sum.elim_range, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨C.mulPoly c, rfl⟩
  have hZ := trdeg_adjoin_le_cRk (K₀ := K₀) (Z := Set.range (C.coord (x * y)))
    (W := Set.range (C.coord x) ∪ Set.range (C.coord y)) fun z hz =>
      isAlgebraic_algebraMap
        (⟨z, hle hz⟩ : Algebra.adjoin K₀ (Set.range (C.coord x) ∪ Set.range (C.coord y)))
  have hU := (AlgebraicIndependent.matroid K₀ κ).cRk_inter_add_cRk_union_le
    (X := Set.range (C.coord x)) (Y := Set.range (C.coord y))
  exact hZ.trans <| le_add_self.trans <| hU.trans <|
    add_le_add (cRk_le_trdeg_adjoin _) (cRk_le_trdeg_adjoin _)

/-- The coordinates of an element of τ-degree `0` have transcendence degree at most `#ι`. -/
theorem trdeg_coord_le_of_degLE_zero [Fintype ι] {x : T} (hx : C.DegLE x 0) :
    Algebra.trdeg K₀ (Algebra.adjoin K₀ (Set.range (C.coord x))) ≤ Fintype.card ι := by
  have : FaithfulSMul K₀ κ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K₀ κ).injective
  let W := Set.range fun i : ι => C.coord x (0, i)
  have hle : Algebra.adjoin K₀ (Set.range (C.coord x)) ≤ Algebra.adjoin K₀ W := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨j, i⟩, rfl⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
    · rw [hx _ hj]
      exact zero_mem _
  have hZ := trdeg_adjoin_le_cRk (K₀ := K₀) (Z := Set.range (C.coord x)) (W := W) fun z hz =>
    isAlgebraic_algebraMap (⟨z, hle hz⟩ : Algebra.adjoin K₀ W)
  have hW : Cardinal.lift.{w} (Cardinal.mk W) ≤ Cardinal.lift.{v} (Cardinal.mk ι) :=
    Cardinal.mk_range_le_lift
  rw [Cardinal.mk_fintype ι, Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hW
  exact hZ.trans ((Matroid.cRk_le_cardinalMk _ _).trans hW)

/-- **The twisted P3 for rational letters, the entry point of Lemma AB.** The letters `g j β ∈ G`
matter only where `h(β) ≠ 0`, with `h(0) ≠ 0` and `g j 0 = 1`. The group acts on `T` by
conjugation with characters `D` of τ-degree `0` whose inverses have τ-degree `0`, `M` is a cocycle,
the untwisted letters `M_j D_j` have coordinates `P_j / h^{k_j}` where `h ≠ 0`, and the letter
columns have τ-degree at most `d₀` there. If the coordinates of each word column have
transcendence degree at most `r` at one algebraically independent point, then for some
`m ≤ r + #ι` every word column has τ-degree at most `m n d₀` wherever its denominator does not
vanish. -/
theorem exists_degLE_twisted_on [Infinite κ] [Fintype ι] (hC : C.DegMul) {G : Type*} [Group G]
    [MulDistribMulAction G T] (D : G →* Tˣ) (hD : ∀ (x : G) (y : T), x • y = D x * y * ↑(D x)⁻¹)
    (hD0 : ∀ x : G, C.DegLE (D x : T) 0) (hDinv : ∀ x : G, C.DegLE (↑(D x)⁻¹ : T) 0)
    {M : G → Tˣ} (hM : IsCocycle M) {n : ℕ} {σ : Type*} {h : MvPolynomial σ K₀}
    (h0 : aeval (0 : σ → κ) h ≠ 0) (g : Fin n → (σ → κ) → G) (hg0 : ∀ j, g j 0 = 1)
    {P : Fin n → ℕ × ι → MvPolynomial σ K₀} {k : Fin n → ℕ × ι → ℕ}
    (hP : ∀ j β c, aeval β h ≠ 0 →
      C.coord ((M (g j β) : T) * D (g j β)) c * aeval β h ^ k j c = aeval β (P j c))
    {d₀ : ℕ} (hd : ∀ j β, aeval β h ≠ 0 → C.DegLE (M (g j β) : T) d₀)
    (α : (w : List (Fin n)) → Fin w.length × σ → κ) (hα : ∀ w, AlgebraicIndependent K₀ (α w))
    {r : ℕ} (hr : ∀ w, Algebra.trdeg K₀
      (Algebra.adjoin K₀ (Set.range (C.coord (M (wordFamily g w (α w)) : T)))) ≤ r) :
    ∃ m ≤ r + Fintype.card ι, ∀ (w : List (Fin n)) (β : Fin w.length × σ → κ),
      aeval β (wordDen h w.length) ≠ 0 → C.DegLE (M (wordFamily g w β) : T) (m * n * d₀) := by
  have hh : h ≠ 0 := fun e => h0 (by rw [e, map_zero])
  let N : Fin n → (σ → κ) → T := fun j β => (M (g j β) : T) * D (g j β)
  have hNd : ∀ j β, aeval β h ≠ 0 → C.DegLE (N j β) d₀ := fun j β hβ => by
    simpa using hC _ _ _ _ (hd j β hβ) (hD0 (g j β))
  let A : Fin n → (σ → κ) → T := fun j => patch h 0 (N j)
  have hA : ∀ j, IsRatFamily C h (A j) := fun j => isRatFamily_patch h0 (hP j) (hNd j)
  have hA0 : ∀ j, A j 0 = 1 := fun j => by
    simp [A, patch_of_ne h0, N, hg0, hM.apply_one]
  have hAd : ∀ j β, C.DegLE (A j β) d₀ := fun j β => by
    by_cases hβ : aeval β h = 0
    · rw [show A j β = N j 0 from patch_of_eq hβ]
      exact hNd j 0 h0
    · rw [show A j β = N j β from patch_of_ne hβ]
      exact hNd j β hβ
  have hword : ∀ w β, aeval β (wordDen h w.length) ≠ 0 →
      wordFamily A w β = (M (wordFamily g w β) : T) * D (wordFamily g w β) := fun w β hβ =>
    (wordFamily_patch (h := h) (β₀ := 0) N w β hβ).trans (mul_untwist_wordFamily D hD hM g w β).symm
  have hR : ∀ w : List (Fin n), polyRank C (wordFamily A w) ≤ (r + Fintype.card ι : ℕ) := by
    intro w
    have hα0 : aeval (α w) (wordDen h w.length) ≠ 0 := fun e =>
      wordDen_ne_zero hh w.length
        (algebraicIndependent_iff_injective_aeval.mp (hα w) (by rw [e, map_zero]))
    have e := lift_polyRank_eq_trdeg_rat (wordDen_ne_zero hh _) (isRatFamily_wordFamily hC hA w)
      (hα w)
    rw [hword w _ hα0] at e
    rw [← Cardinal.lift_le.{v}, e, Cardinal.lift_natCast, Cardinal.lift_le_nat_iff, Nat.cast_add]
    exact (trdeg_coord_mul_le _ _).trans (add_le_add (hr w) (trdeg_coord_le_of_degLE_zero (hD0 _)))
  obtain ⟨m, hm, -, hdeg⟩ := exists_absorbing_rat hC hh hA hA0 hAd hR
  refine ⟨m, hm, fun w β hβ => ?_⟩
  have := hC _ _ _ _ (hdeg w β) (hDinv (wordFamily g w β))
  rwa [hword w β hβ, mul_assoc, Units.mul_inv, mul_one, add_zero] at this

end Singularity.Charts.AbsorbingWord
