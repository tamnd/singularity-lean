/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselRootLift

/-!
# Extending a local embedding through a unit Hensel root

Let `C` be a chart with coordinates `z`, let `θ` be a root of the polynomial `G = q(z)` over
`k[z]` that is the minimal polynomial of `θ` over `k(z)`, and let `K = k(z, θ)`. Let `θ₀` be a
second element with `|θ₀| ≤ 1`, `|θ - θ₀| < 1` and `|G'(θ₀)| = 1`, so that `θ` is the Hensel root
of `G` near `θ₀`, and assume that `θ₀` is itself the Hensel root of a monic polynomial
`G₀ = q₀(z)` over `k[z]`. This is the output of `Charts.exists_henselTower_of_isMonomialChart`,
with `L = k(θ₀, z)` the top of the tower.

A `k`-embedding `Q` of `L` that moves the local ring of `k[θ₀, z]` by at most `c < 1` then extends
to `K`: `θ` goes to the unique root `θ'` of `Q(G)` near `Q(θ₀)`. The extension agrees with `Q` on
`k(z)`, moves the local ring of `k[θ, z]` by at most `c`, lands in `M^h` whenever the image of `L`
lies in `M^h`, and its image has the corank of the image of `L`, since the two images lie in the
henselizations of each other.

## Main results

* `Charts.towerBase`, `Charts.map_towerBase`: the polynomial `q(0, 0, W)` over `k[z]`, whose image
  is the polynomial `G₀` of the tower, so the tower output can be passed in directly.
* `Charts.exists_extend_of_henselRoot`: the extension.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The polynomial `q(0, 0, W)` over `k[z]`: the coefficients of `q` with the monomial and
non-monomial coordinates set to `0`. Its image under `z ↦ C.coord` is the polynomial `G₀` of
`Charts.exists_henselTower_of_isMonomialChart`. -/
noncomputable def towerBase (C : Chart k κ) (q : (MvPolynomial C.Idx k)[X]) :
    (MvPolynomial C.Idx k)[X] :=
  q.map (MvPolynomial.aeval (Sum.elim 0 (Sum.elim 0 fun l => MvPolynomial.X (Sum.inr (Sum.inr l))) :
    C.Idx → MvPolynomial C.Idx k)).toRingHom

theorem monic_towerBase {C : Chart k κ} {q : (MvPolynomial C.Idx k)[X]} (hq : q.Monic) :
    (towerBase C q).Monic :=
  hq.map _

theorem map_towerBase (C : Chart k κ) (q : (MvPolynomial C.Idx k)[X]) :
    (towerBase C q).map (MvPolynomial.aeval C.coord).toRingHom =
      q.map (MvPolynomial.aeval (Sum.elim 0 (Sum.elim 0 C.w) : C.Idx → HahnSeries ℝ κ)).toRingHom := by
  have h : (MvPolynomial.aeval C.coord).comp (MvPolynomial.aeval (Sum.elim 0
      (Sum.elim 0 fun l => MvPolynomial.X (Sum.inr (Sum.inr l))) : C.Idx → MvPolynomial C.Idx k)) =
      MvPolynomial.aeval (Sum.elim 0 (Sum.elim 0 C.w) : C.Idx → HahnSeries ℝ κ) := by
    rw [MvPolynomial.comp_aeval]
    refine congrArg MvPolynomial.aeval (funext fun m => ?_)
    rcases m with i | i | i
    · simp only [Sum.elim_inl, Pi.zero_apply, map_zero]
    · simp only [Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, map_zero]
    · simp only [Sum.elim_inr, MvPolynomial.aeval_X]
      rfl
  rw [towerBase, Polynomial.map_map]
  exact congrArg (fun g : MvPolynomial C.Idx k →ₐ[k] HahnSeries ℝ κ => q.map g.toRingHom) h

/-- **Extension through a unit Hensel root.** Let `θ` be a root of `G = q(z)`, the minimal
polynomial of `θ` over `k(z)`, with `K = k(z, θ)`, and let `θ₀` satisfy `|θ₀| ≤ 1`,
`|θ - θ₀| < 1` and `|G'(θ₀)| = 1`, with `θ₀` a root of `G₀ = q₀(z)`, `q₀` monic, and
`|G₀'(θ₀)| = 1`. Let `Q` be a `k`-embedding of `L = k(θ₀, z)` with `|Q a - a| ≤ c < 1` on the local
ring of `k[θ₀, z]`, whose image lies in `M^h`. Then `Q` extends to a `k`-embedding `Q'` of `K` that
agrees with `Q` on `k(z)`, satisfies `|Q' a - a| ≤ c` on the local ring of `k[θ, z]`, has its
image in `M^h`, and has the corank of the image of `Q`. -/
theorem exists_extend_of_henselRoot [IsAlgClosed (HahnSeries ℝ κ)] {C : Chart k κ}
    {K M : IntermediateField k (HahnSeries ℝ κ)}
    {θ θ₀ : HahnSeries ℝ κ} {q q₀ : (MvPolynomial C.Idx k)[X]} (hq : q.Monic) (hq₀ : q₀.Monic)
    (hcoord : ∀ m, absVal (C.coord m) ≤ 1)
    (hmin : (minpoly (IntermediateField.adjoin k (Set.range C.coord)) θ).map (algebraMap _ _) =
      q.map (MvPolynomial.aeval C.coord).toRingHom)
    (hK : K = IntermediateField.adjoin k (insert θ (Set.range C.coord)))
    (hθ₀ : absVal θ₀ ≤ 1) (hθθ₀ : absVal (θ - θ₀) < 1)
    (hG' : absVal ((q.map (MvPolynomial.aeval C.coord).toRingHom).derivative.eval θ₀) = 1)
    (hG₀ : (q₀.map (MvPolynomial.aeval C.coord).toRingHom).eval θ₀ = 0)
    (hG₀' : absVal ((q₀.map (MvPolynomial.aeval C.coord).toRingHom).derivative.eval θ₀) = 1)
    {c : ℝ≥0} (hc : c < 1)
    (Q : IntermediateField.adjoin k (insert θ₀ (Set.range C.coord)) →ₐ[k] HahnSeries ℝ κ)
    (hQ : ∀ a : IntermediateField.adjoin k (insert θ₀ (Set.range C.coord)),
      (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ₀ (Set.range C.coord))) →
        absVal (Q a - (a : HahnSeries ℝ κ)) ≤ c)
    (hM : (Q.fieldRange : Set (HahnSeries ℝ κ)) ⊆ henselization M) :
    ∃ Q' : K →ₐ[k] HahnSeries ℝ κ,
      (∀ (a : K) (b : IntermediateField.adjoin k (insert θ₀ (Set.range C.coord))),
        (a : HahnSeries ℝ κ) = b →
          (a : HahnSeries ℝ κ) ∈ IntermediateField.adjoin k (Set.range C.coord) → Q' a = Q b) ∧
      (∀ a : K, (a : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) →
        absVal (Q' a - (a : HahnSeries ℝ κ)) ≤ c) ∧
      (Q'.fieldRange : Set (HahnSeries ℝ κ)) ⊆ henselization M ∧
      corank Q'.fieldRange = corank Q.fieldRange := by
  classical
  subst hK
  set F := IntermediateField.adjoin k (Set.range C.coord) with hFdef
  set A := Algebra.adjoin k (insert θ₀ (Set.range C.coord)) with hAdef
  have hFL : F ≤ IntermediateField.adjoin k (insert θ₀ (Set.range C.coord)) :=
    IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)
  have hAL : ∀ x ∈ A, x ∈ IntermediateField.adjoin k (insert θ₀ (Set.range C.coord)) :=
    fun x hx => IntermediateField.algebra_adjoin_le_adjoin k _ hx
  have hcA : ∀ m, C.coord m ∈ A := fun m =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨m, rfl⟩)
  have hθ₀A : θ₀ ∈ A := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hcF : ∀ m, C.coord m ∈ F := fun m => IntermediateField.subset_adjoin k _ ⟨m, rfl⟩
  have hQA : ∀ x : IntermediateField.adjoin k (insert θ₀ (Set.range C.coord)),
      (x : HahnSeries ℝ κ) ∈ A → absVal (Q x - (x : HahnSeries ℝ κ)) ≤ c :=
    fun x hx => hQ x (mem_localRing_of_mem hx)
  -- `Q` on `A`, and the images `z'` of the coordinates and `t'` of `θ₀`.
  let QA : A →ₐ[k] HahnSeries ℝ κ :=
    Q.comp (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k _))
  set z' : C.Idx → HahnSeries ℝ κ := fun m => Q ⟨C.coord m, hAL _ (hcA m)⟩ with hz'def
  set t' := Q ⟨θ₀, hAL _ hθ₀A⟩ with ht'def
  have hz'c : ∀ m, absVal (z' m - C.coord m) ≤ c := fun m => hQA _ (hcA m)
  have ht'c : absVal (t' - θ₀) ≤ c := hQA _ hθ₀A
  have hle1 : ∀ {x y : HahnSeries ℝ κ}, absVal (x - y) ≤ c → absVal y ≤ 1 → absVal x ≤ 1 :=
    fun {x y} h hy => by
      rw [show x = (x - y) + y by ring]
      exact absVal.map_add_le (h.trans hc.le) hy
  have hz'1 : ∀ m, absVal (z' m) ≤ 1 := fun m => hle1 (hz'c m) (hcoord m)
  have ht'1 : absVal t' ≤ 1 := hle1 ht'c hθ₀
  -- `Q` commutes with polynomial expressions in `θ₀` and `z`.
  set zA : C.Idx → A := fun m => ⟨C.coord m, hcA m⟩
  have hQaeval : ∀ p : MvPolynomial C.Idx k, QA (MvPolynomial.aeval zA p) =
      MvPolynomial.aeval z' p := fun p =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval (R := k) zA QA) p
  have hcoeA : ∀ p : MvPolynomial C.Idx k,
      ((MvPolynomial.aeval zA p : A) : HahnSeries ℝ κ) = MvPolynomial.aeval C.coord p := fun p =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval (R := k) zA A.val) p
  have hQpoly : ∀ p : (MvPolynomial C.Idx k)[X],
      ∃ x : A, (x : HahnSeries ℝ κ) = (p.map (MvPolynomial.aeval C.coord).toRingHom).eval θ₀ ∧
        QA x = (p.map (MvPolynomial.aeval z').toRingHom).eval t' := fun p => by
    refine ⟨p.eval₂ (MvPolynomial.aeval zA).toRingHom ⟨θ₀, hθ₀A⟩, ?_, ?_⟩
    · change A.val.toRingHom (p.eval₂ _ _) = _
      rw [Polynomial.hom_eval₂, eval_map]
      exact congrArg₂ (fun f x => p.eval₂ f x) (RingHom.ext hcoeA) rfl
    · change QA.toRingHom (p.eval₂ _ _) = _
      rw [Polynomial.hom_eval₂, eval_map]
      exact congrArg₂ (fun f x => p.eval₂ f x) (RingHom.ext hQaeval) rfl
  -- The polynomials `G = q(z)`, `Q(G) = q(Q z)` and `Q(G₀) = q₀(Q z)`.
  set G := q.map (MvPolynomial.aeval C.coord).toRingHom with hGdef
  set QG := q.map (MvPolynomial.aeval z').toRingHom with hQGdef
  set QG₀ := q₀.map (MvPolynomial.aeval z').toRingHom with hQG₀def
  have hint1 : ∀ {u : C.Idx → HahnSeries ℝ κ}, (∀ m, absVal (u m) ≤ 1) →
      ∀ p : MvPolynomial C.Idx k, absVal (MvPolynomial.aeval u p) ≤ 1 := fun {u} hu p =>
    absVal_le_one_of_mem_adjoin (k := k) (S := Set.range u) (by rintro _ ⟨j, rfl⟩; exact hu j)
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ _)
  have hG1 : ∀ i, absVal (G.coeff i) ≤ 1 := fun i => by
    simp only [hGdef, coeff_map]; exact hint1 hcoord _
  have hQG1 : ∀ i, absVal (QG.coeff i) ≤ 1 := fun i => by
    simp only [hQGdef, coeff_map]; exact hint1 hz'1 _
  have hQG₀1 : ∀ i, absVal (QG₀.coeff i) ≤ 1 := fun i => by
    simp only [hQG₀def, coeff_map]; exact hint1 hz'1 _
  have hQGG : ∀ i, absVal ((QG - G).coeff i) ≤ c := fun i => by
    rw [coeff_sub, hQGdef, hGdef, coeff_map, coeff_map]
    exact absVal_aeval_sub_aeval_le hz'1 hcoord hz'c _
  have hmem1 : ∀ {g : (HahnSeries ℝ κ)[X]}, (∀ i, absVal (g.coeff i) ≤ 1) →
      ∀ i, g.coeff i ∈ (absVal (κ := κ)).integer := fun h i => h i
  -- `θ` is a root of `G` with `|G'(θ)| = 1`, so `|Q(G)(θ)| ≤ c` and `|Q(G)'(θ)| = 1`.
  have hθ1 : absVal θ ≤ 1 := by
    rw [show θ = (θ - θ₀) + θ₀ by ring]
    exact absVal.map_add_le hθθ₀.le hθ₀
  have hGθ : G.eval θ = 0 := by
    have h := congrArg (Polynomial.eval θ) hmin
    rw [eval_map, ← aeval_def, minpoly.aeval] at h
    exact h.symm
  have hG'θ : absVal (G.derivative.eval θ) = 1 :=
    absVal_eq_one_of_absVal_sub_lt_one ((absVal_eval_sub_eval_le _
      (coeff_derivative_mem_integer (hmem1 hG1)) hθ1 hθ₀).trans_lt hθθ₀) hG'
  have hQGθ : absVal (QG.eval θ) ≤ c := by
    have := absVal_eval_le_of_coeff_le hQGG hθ1
    rwa [eval_sub, hGθ, sub_zero] at this
  have hQG'θ : absVal (QG.derivative.eval θ) = 1 := by
    refine absVal_eq_one_of_absVal_sub_lt_one ?_ hG'θ
    rw [← eval_sub, ← derivative_sub]
    refine (absVal_eval_le_of_coeff_le (fun i => ?_) hθ1).trans_lt hc
    have hi : absVal ((i : HahnSeries ℝ κ) + 1) ≤ 1 :=
      (add_mem (natCast_mem _ i) (one_mem _) : _ ∈ (absVal (κ := κ)).integer)
    rw [coeff_derivative, map_mul]
    exact (mul_le_of_le_one_right zero_le hi).trans (hQGG (i + 1))
  -- The root `θ'` of `Q(G)` near `Q(θ₀)`, in the henselization of the image of `Q`.
  have ht'θ : absVal (t' - θ) < 1 := by
    rw [show t' - θ = (t' - θ₀) + -(θ - θ₀) by ring]
    exact absVal.map_add_lt (ht'c.trans_lt hc) (by rwa [Valuation.map_neg])
  have hQaevalRange : ∀ p : MvPolynomial C.Idx k, MvPolynomial.aeval z' p ∈ Q.fieldRange :=
    fun p => AlgHom.mem_fieldRange.2 ⟨_, hQaeval p⟩
  obtain ⟨θ', hθ'H, hθ'0, hθ't'⟩ := exists_root_henselizationIn Q.fieldRange (hq.map _)
    (fun i => le_henselizationIn _ (by simp only [coeff_map]; exact hQaevalRange _)) hQG1
    (le_henselizationIn _ (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)) ht'1
    (by
      rw [show QG.eval t' = (QG.eval t' - QG.eval θ) + QG.eval θ by ring]
      exact absVal.map_add_lt
        ((absVal_eval_sub_eval_le _ (hmem1 hQG1) ht'1 hθ1).trans_lt ht'θ) (hQGθ.trans_lt hc))
    (absVal_eq_one_of_absVal_sub_lt_one ((absVal_eval_sub_eval_le _
      (coeff_derivative_mem_integer (hmem1 hQG1)) ht'1 hθ1).trans_lt ht'θ) hQG'θ)
  have hθ'c : absVal (θ' - θ) ≤ c := by
    rw [absVal_sub_eq_absVal_eval hQG1 hθ1 hQG'θ hθ'0 (by
      rw [show θ' - θ = (θ' - t') + (t' - θ) by ring]
      exact absVal.map_add_lt hθ't' ht'θ)]
    exact hQGθ
  have hθ'1 : absVal θ' ≤ 1 := hle1 hθ'c hθ1
  -- The extension `Q'`, sending `θ` to `θ'`.
  have hint : IsIntegral F θ := by
    by_contra h
    rw [minpoly.eq_zero h, Polynomial.map_zero] at hmin
    exact (hq.map (MvPolynomial.aeval C.coord).toRingHom).ne_zero hmin.symm
  let φ : F →ₐ[k] HahnSeries ℝ κ := Q.comp (IntermediateField.inclusion hFL)
  have hφ : (minpoly F θ).map φ.toRingHom = QG := by
    refine Polynomial.ext fun i => ?_
    simp only [hQGdef, coeff_map]
    have hci : ((minpoly F θ).coeff i : HahnSeries ℝ κ) =
        MvPolynomial.aeval C.coord (q.coeff i) := by
      have h := congrArg (fun g => g.coeff i) hmin
      simp only [hGdef, coeff_map] at h
      exact h
    change Q ⟨_, hFL ((minpoly F θ).coeff i).2⟩ = MvPolynomial.aeval z' (q.coeff i)
    rw [← hQaeval]
    exact congrArg Q (Subtype.ext (hci.trans (hcoeA _).symm))
  obtain ⟨Q', hQ'F, hQ'θ⟩ := exists_algHom_adjoin_insert hint φ (by rw [hφ, hθ'0])
  have hQ'z : ∀ (a : IntermediateField.adjoin k (insert θ (Set.range C.coord))) (m : C.Idx),
      (a : HahnSeries ℝ κ) = C.coord m → Q' a = z' m := fun a m ha =>
    (hQ'F a ⟨_, hcF m⟩ ha).trans rfl
  have hFK : F ≤ IntermediateField.adjoin k (insert θ (Set.range C.coord)) :=
    IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)
  -- `Q'` moves the local ring of `k[θ, z]` by at most `c`.
  have hloc := absVal_sub_le_of_mem_localRing_adjoin (IntermediateField.subset_adjoin k _)
    (by rintro _ (rfl | ⟨m, rfl⟩); exacts [hθ1, hcoord m]) hc Q' (by
      rintro a (ha | ⟨m, ha⟩)
      · rw [hQ'θ a ha, ha]; exact hθ'c
      · rw [hQ'z a m ha.symm, ← ha]; exact hz'c m)
  -- The two images lie in the henselizations of each other.
  have hQ'H : Q'.fieldRange ≤ henselizationIn Q.fieldRange := fieldRange_le_of_forall_mem Q' (by
    rintro a (ha | ⟨m, ha⟩)
    · rw [hQ'θ a ha]; exact hθ'H
    · rw [hQ'z a m ha.symm]
      exact le_henselizationIn _ (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩))
  -- `Q(θ₀)` is the Hensel root of `Q(G₀)` near `θ'`, over the image of `Q'`.
  obtain ⟨x₀, hx₀, hQx₀⟩ := hQpoly q₀
  obtain ⟨x₁, hx₁, hQx₁⟩ := hQpoly (derivative q₀)
  have hQG₀t' : QG₀.eval t' = 0 := by
    rw [hQG₀def, ← hQx₀, show x₀ = 0 from Subtype.ext (hx₀.trans hG₀), map_zero]
  have hQG₀'t' : absVal (QG₀.derivative.eval t') = 1 := by
    rw [hQG₀def, derivative_map, ← hQx₁]
    have h1 : absVal (x₁ : HahnSeries ℝ κ) = 1 := by rw [hx₁, ← derivative_map]; exact hG₀'
    exact absVal_eq_one_of_absVal_sub_lt_one ((hQA ⟨x₁, hAL _ x₁.2⟩ x₁.2).trans_lt hc) h1
  have hQ'aeval : ∀ p : MvPolynomial C.Idx k, MvPolynomial.aeval z' p ∈ Q'.fieldRange := fun p => by
    have hpF : MvPolynomial.aeval C.coord p ∈ F := by
      refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact AlgHom.mem_range_self _ _
    refine AlgHom.mem_fieldRange.2 ⟨⟨_, hFK hpF⟩, ?_⟩
    rw [hQ'F _ ⟨_, hpF⟩ rfl, ← hQaeval]
    exact congrArg Q (Subtype.ext (hcoeA p).symm)
  have hθK : θ ∈ IntermediateField.adjoin k (insert θ (Set.range C.coord)) :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  obtain ⟨ζ, hζH, hζ0, hζθ'⟩ := exists_root_henselizationIn Q'.fieldRange (hq₀.map _)
    (fun i => le_henselizationIn _ (by simp only [coeff_map]; exact hQ'aeval _)) hQG₀1
    (le_henselizationIn _ (AlgHom.mem_fieldRange.2 ⟨⟨θ, hθK⟩, hQ'θ _ rfl⟩)) hθ'1
    (by
      rw [show QG₀.eval θ' = QG₀.eval θ' - QG₀.eval t' by rw [hQG₀t', sub_zero]]
      exact (absVal_eval_sub_eval_le _ (hmem1 hQG₀1) hθ'1 ht'1).trans_lt hθ't')
    (absVal_eq_one_of_absVal_sub_lt_one ((absVal_eval_sub_eval_le _
      (coeff_derivative_mem_integer (hmem1 hQG₀1)) hθ'1 ht'1).trans_lt hθ't') hQG₀'t')
  have hζt' : ζ = t' := eq_of_eval_eq_zero_of_absVal_sub_lt_one hQG₀1 ht'1 hQG₀t' hQG₀'t' hζ0 (by
    rw [show ζ - t' = (ζ - θ') + (θ' - t') by ring]
    exact absVal.map_add_lt hζθ' hθ't')
  have hQH : Q.fieldRange ≤ henselizationIn Q'.fieldRange := fieldRange_le_of_forall_mem Q (by
    rintro a (ha | ⟨m, ha⟩)
    · rw [show a = ⟨θ₀, hAL _ hθ₀A⟩ from Subtype.ext ha, ← ht'def, ← hζt']
      exact hζH
    · rw [show a = ⟨C.coord m, hAL _ (hcA m)⟩ from Subtype.ext ha.symm]
      exact le_henselizationIn _
        (AlgHom.mem_fieldRange.2 ⟨⟨C.coord m, hFK (hcF m)⟩, hQ'z _ m rfl⟩))
  have hQM : Q.fieldRange ≤ henselizationIn M := fun x hx => by
    simpa [henselization_eq_henselizationIn] using hM hx
  refine ⟨Q', fun a b hab ha => ?_, hloc, fun x hx => ?_, corank_eq_of_le_henselizationIn hQ'H hQH⟩
  · rw [hQ'F a ⟨_, ha⟩ rfl]
    exact congrArg Q (Subtype.ext hab)
  · rw [henselization_eq_henselizationIn]
    exact henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn M) hQM (hQ'H hx)

end Singularity.Charts
