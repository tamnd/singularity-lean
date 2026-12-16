/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.LocalStructure
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# The residue section of a chart

The first claim after Statement 16.5.6 of Volume 10 of the handbook (item O1 of the plan for
Statement M). Let `C = (R; x; y; W)` be a regular local chart of `L` with standard étale
presentation `(z, θ, G)`, `z = (x, y, W)`: the element `θ ∈ R` is a root of a monic `G` with
coefficients in `k[z]`, with `|G'(θ)| = 1`, and `R` is the local ring at the centre of `k[z, θ]`
(Lemma 13.3.3(c), `IsRegularLocalChart.exists_minpoly_root`).

Set the monomial coordinates `x_1, …, x_r` equal to `0` in the coefficients of `G`. This gives a
monic `G₀` with coefficients in `k[y, W]`, the specialization of `G` along `x_1 ⋯ x_r = 0`.
Its root `θ₁` near `θ` is the specialization of `θ`: `|θ - θ₁| < 1` and `|G₀'(θ₁)| = 1`, so
`θ₁` is the simple root of `G₀` with the residue of `θ`. Let `B` be the local ring at the centre
of `k[y, W, θ₁]`, the residue section. Then every element `f` of `R` expands along
`x_1 ⋯ x_r = 0` with coefficients in `B`: for every `N` there is a polynomial `c` over `B` with
`f = c(x) + e(x)`, where `e` has coefficients of absolute value at most `1` and only monomials of
total degree at least `N`. With `ρ = max_i |x_i| < 1` this gives `|f - c(x)| ≤ ρ^N`, so the
polynomials `c(x)` converge to `f`.

The proof works in the local ring `T` at the centre of `k[z, θ, θ₁]`. Write `I` for the set of
sums `∑ x_i h_i` with `h_i ∈ T`. The coefficients of `G - G₀` lie in `I`, so `G(θ₁) ∈ I`. The
Taylor expansion `0 = G(θ) = G(θ₁) + (θ - θ₁) u` with `u = G'(θ₁) + K (θ - θ₁)` a unit of `T`
gives `θ - θ₁ ∈ I`. The elements `g` of `T` with `g ∈ B + I` form a `k`-subalgebra which
contains the generators `x, y, W, θ, θ₁` and the inverses of its elements of absolute value `1`,
so it is all of `T`: every `g ∈ T` is `g₀ + ∑ x_i h_i` with `g₀ ∈ B` and `h_i ∈ T`. Applying this
again to the `h_i` gives the expansion to any order.

## Main definitions

* `residueSectionCoord C`: the coordinates `(0, y, W)`, with the monomial coordinates set to `0`.
* `sectionRing C θ₁`: the local ring `B` at the centre of `k[y, W, θ₁]`.
* `expansionRing C θ θ₁`: the local ring `T` at the centre of `k[z, θ, θ₁]`.

## Main results

* `exists_specialization`: the specialization `G₀` of `G` and its root `θ₁` near `θ`, with
  `θ - θ₁ = ∑ x_i h_i`, `h_i ∈ T`.
* `exists_expansion_one`: every `g ∈ T` is `g₀ + ∑ x_i h_i` with `g₀ ∈ B` and `h_i ∈ T`.
* `exists_expansion`: the expansion to order `N`.
* `exists_absVal_sub_eval_lt`: every `g ∈ T` is approximated by `c(x)` with `c` over `B`.
* `exists_residueSection`: the first claim after Statement 16.5.6, for a regular local chart.
* `IsEtaleResidueSection`, `exists_isEtaleResidueSection`: the étale generator and the residue
  section in the form used by the charts up and down of the outside case.

## Choices

The book's ring `S_0` of the residue coordinates is read as the local ring of `k[y, W]` at its
centre, which keeps the non-monomial coordinates `y`: the expansion is along `x_1 ⋯ x_r = 0`
only, and the exchanged field `l'_0` of the book contains `y`. The coefficient ring is the local
ring `B` of `k[y, W, θ₁]`, which contains `S_0[θ₁]`. When there are non-monomial coordinates an
expansion cannot bound the coefficients by `|f|`: for `f = y - x_1` with `|y| = |x_1|` the
constant coefficient is `y` and can be larger than `f`. What the expansion keeps of the valuation
is the bound `|f - c(x)| ≤ ρ^N` and `|c_α| ≤ 1`.

The polynomial `G` is lifted to a monic polynomial over `k[X_z]`, the polynomial ring on the
coordinates, and `G₀` is the image of the lift under `X_x ↦ 0`. No algebraic independence of the
coordinates is used. The root `θ₁` is found among the roots of `G₀` in the algebraically closed
field `Ω`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Definitions

variable (C : Chart k κ)

/-- The coordinates `(0, y, W)` of the chart `C`, with the monomial coordinates set to `0`. -/
def residueSectionCoord : C.Idx → HahnSeries ℝ κ :=
  Sum.elim 0 (Sum.elim C.y C.w)

@[simp]
theorem residueSectionCoord_inl (i : Fin C.r) : residueSectionCoord C (Sum.inl i) = 0 :=
  rfl

@[simp]
theorem residueSectionCoord_inr (m : Fin C.c ⊕ Fin C.s) :
    residueSectionCoord C (Sum.inr m) = Sum.elim C.y C.w m :=
  rfl

/-- The residue section `B`: the local ring at the centre of `k[y, W, θ₁]`. -/
noncomputable def sectionRing (θ₁ : HahnSeries ℝ κ) : Subalgebra k (HahnSeries ℝ κ) :=
  localRing (Algebra.adjoin k (insert θ₁ (Set.range (Sum.elim C.y C.w))))

/-- The ring `T` of the expansion: the local ring at the centre of `k[z, θ, θ₁]`. -/
noncomputable def expansionRing (θ θ₁ : HahnSeries ℝ κ) : Subalgebra k (HahnSeries ℝ κ) :=
  localRing (Algebra.adjoin k (insert θ₁ (insert θ (Set.range C.coord))))

theorem range_residueCoord_subset : Set.range (Sum.elim C.y C.w) ⊆ Set.range C.coord := by
  rintro _ ⟨m, rfl⟩
  exact ⟨Sum.inr m, rfl⟩

theorem sectionRing_le_expansionRing (θ θ₁ : HahnSeries ℝ κ) :
    sectionRing C θ₁ ≤ expansionRing C θ θ₁ :=
  localRing_mono (Algebra.adjoin_mono (Set.insert_subset_insert
    ((range_residueCoord_subset C).trans (Set.subset_insert _ _))))

theorem mem_expansionRing {θ θ₁ a : HahnSeries ℝ κ}
    (ha : a ∈ insert θ₁ (insert θ (Set.range C.coord))) : a ∈ expansionRing C θ θ₁ :=
  mem_localRing_of_mem (Algebra.subset_adjoin ha)

theorem coord_mem_expansionRing (θ θ₁ : HahnSeries ℝ κ) (m : C.Idx) :
    C.coord m ∈ expansionRing C θ θ₁ :=
  mem_expansionRing C (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨m, rfl⟩))

theorem z_mem_expansionRing (θ θ₁ : HahnSeries ℝ κ) (i : Fin C.r) :
    C.z i ∈ expansionRing C θ θ₁ :=
  coord_mem_expansionRing C θ θ₁ (Sum.inl i)

theorem adjoin_coord_le_expansionRing (θ θ₁ : HahnSeries ℝ κ) :
    Algebra.adjoin k (Set.range C.coord) ≤ expansionRing C θ θ₁ :=
  fun _ ha => mem_localRing_of_mem (Algebra.adjoin_mono
    ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) ha)

/-- The elements of `T` have absolute value at most `1` when the generators do. -/
theorem absVal_le_one_of_mem_expansionRing (hcoord : ∀ m, absVal (C.coord m) ≤ 1)
    {θ θ₁ : HahnSeries ℝ κ} (hθ : absVal θ ≤ 1) (hθ₁ : absVal θ₁ ≤ 1) {f : HahnSeries ℝ κ}
    (hf : f ∈ expansionRing C θ θ₁) : absVal f ≤ 1 := by
  refine absVal_le_one_of_mem_localRing (fun a ha => absVal_le_one_of_mem_adjoin ?_ ha) hf
  intro x hx
  rcases hx with hx | hx | ⟨m, rfl⟩
  · rw [hx]; exact hθ₁
  · rw [hx]; exact hθ
  · exact hcoord m

/-- A sum `∑ x_i h_i` with `|x_i| < 1` and `|h_i| ≤ 1` has absolute value less than `1`. -/
theorem absVal_sum_z_mul_lt_one (hz : ∀ i, absVal (C.z i) < 1) {h : Fin C.r → HahnSeries ℝ κ}
    (hh : ∀ i, absVal (h i) ≤ 1) : absVal (∑ i, C.z i * h i) < 1 :=
  absVal.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (hh i)).trans_lt (hz i)

end Definitions

section Specialization

variable (C : Chart k κ)

/-- The difference of a coordinate and its specialization: `x_i - 0 = x_i`, and `0` for the
other coordinates. -/
theorem coord_sub_residueSectionCoord (m : C.Idx) :
    C.coord m - residueSectionCoord C m =
      ∑ i, C.z i * if m = Sum.inl i then (1 : HahnSeries ℝ κ) else 0 := by
  rcases m with i | m
  · simp [Chart.coord]
  · simp [Chart.coord]

/-- The specialization `X_x ↦ 0` changes a polynomial in the coordinates by an element of the
ideal generated by the monomial coordinates: `P(x, y, W) - P(0, y, W) = ∑ x_i h_i` with `h_i` in
any `k`-subalgebra `T` containing the coordinates. -/
theorem aeval_sub_aeval_residueSectionCoord {T : Subalgebra k (HahnSeries ℝ κ)}
    (hT : ∀ m, C.coord m ∈ T) (P : MvPolynomial C.Idx k) :
    ∃ h : Fin C.r → HahnSeries ℝ κ, (∀ i, h i ∈ T) ∧
      MvPolynomial.aeval C.coord P - MvPolynomial.aeval (residueSectionCoord C) P =
        ∑ i, C.z i * h i := by
  have hT0 : ∀ m, residueSectionCoord C m ∈ T := by
    rintro (i | m)
    · exact T.zero_mem
    · exact hT (Sum.inr m)
  have hA0 : ∀ Q : MvPolynomial C.Idx k, MvPolynomial.aeval (residueSectionCoord C) Q ∈ T := by
    intro Q
    have hle : Algebra.adjoin k (Set.range (residueSectionCoord C)) ≤ T :=
      Algebra.adjoin_le (by rintro _ ⟨m, rfl⟩; exact hT0 m)
    exact hle (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩)
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ => T.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨h, hh, he⟩ := hp
    obtain ⟨h', hh', he'⟩ := hq
    refine ⟨h + h', fun i => T.add_mem (hh i) (hh' i), ?_⟩
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, ← he, ← he']
    ring
  | mul_X p m hp =>
    obtain ⟨h, hh, he⟩ := hp
    have hite : ∀ i, (if m = Sum.inl i then (1 : HahnSeries ℝ κ) else 0) ∈ T := fun i => by
      split_ifs
      exacts [T.one_mem, T.zero_mem]
    refine ⟨fun i => h i * C.coord m +
        MvPolynomial.aeval (residueSectionCoord C) p * if m = Sum.inl i then 1 else 0,
      fun i => T.add_mem (T.mul_mem (hh i) (hT m)) (T.mul_mem (hA0 p) (hite i)), ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    calc _ = (MvPolynomial.aeval C.coord p - MvPolynomial.aeval (residueSectionCoord C) p) *
          C.coord m + MvPolynomial.aeval (residueSectionCoord C) p *
            (C.coord m - residueSectionCoord C m) := by ring
      _ = _ := by
        rw [he, coord_sub_residueSectionCoord, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- The specialization of a polynomial in the coordinates lies in `k[y, W]`. -/
theorem aeval_residueSectionCoord_mem (P : MvPolynomial C.Idx k) :
    MvPolynomial.aeval (residueSectionCoord C) P ∈
      Algebra.adjoin k (Set.range (Sum.elim C.y C.w)) := by
  have hle : Algebra.adjoin k (Set.range (residueSectionCoord C)) ≤
      Algebra.adjoin k (Set.range (Sum.elim C.y C.w)) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i | m, rfl⟩
    · exact zero_mem _
    · exact Algebra.subset_adjoin ⟨m, rfl⟩
  exact hle (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)

/-- The evaluations of a polynomial over `k[X_z]` and of its specialization at a point `a` of `T`
differ by `∑ x_i H_i` with `H_i ∈ T`. -/
theorem eval_map_sub_eval_map (P : (MvPolynomial C.Idx k)[X]) {T : Subalgebra k (HahnSeries ℝ κ)}
    (hT : ∀ m, C.coord m ∈ T) {a : HahnSeries ℝ κ} (ha : a ∈ T) :
    ∃ H : Fin C.r → HahnSeries ℝ κ, (∀ i, H i ∈ T) ∧
      (P.map (MvPolynomial.aeval (R := k) C.coord).toRingHom).eval a -
        (P.map (MvPolynomial.aeval (R := k) (residueSectionCoord C)).toRingHom).eval a =
          ∑ i, C.z i * H i := by
  choose h hh he using fun n => aeval_sub_aeval_residueSectionCoord C hT (P.coeff n)
  set n := P.natDegree + 1
  refine ⟨fun i => ∑ j ∈ Finset.range n, h j i * a ^ j,
    fun i => T.sum_mem fun j _ => T.mul_mem (hh j i) (T.pow_mem ha j), ?_⟩
  have hc : ∀ j, (P.map (MvPolynomial.aeval (R := k) C.coord).toRingHom).coeff j -
      (P.map (MvPolynomial.aeval (R := k) (residueSectionCoord C)).toRingHom).coeff j =
        ∑ i, C.z i * h j i := fun j => by
    rw [coeff_map, coeff_map]
    exact he j
  rw [eval_eq_sum_range' ((natDegree_map_le).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range' ((natDegree_map_le).trans_lt (Nat.lt_succ_self _)),
    ← Finset.sum_sub_distrib]
  calc _ = ∑ j ∈ Finset.range n, (∑ i, C.z i * h j i) * a ^ j :=
        Finset.sum_congr rfl fun j _ => by rw [← hc j, sub_mul]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The specialization of the étale generator.** Let `θ` be a root of a monic `G` with
coefficients in `k[z]` and `|G'(θ)| = 1`, with `|θ| ≤ 1`. Then there are a monic `G₀` with
coefficients in `k[y, W]`, obtained from `G` by setting the monomial coordinates to `0`, and a
root `θ₁` of `G₀` with `|θ - θ₁| < 1` and `|G₀'(θ₁)| = 1`, such that `θ - θ₁ = ∑ x_i h_i` with
`h_i` in the local ring `T` of `k[z, θ, θ₁]`. -/
theorem exists_specialization [IsAlgClosed (HahnSeries ℝ κ)] (hz : ∀ i, absVal (C.z i) < 1)
    (hcoord : ∀ m, absVal (C.coord m) ≤ 1) {θ : HahnSeries ℝ κ} (hθ : absVal θ ≤ 1)
    {G : (HahnSeries ℝ κ)[X]} (hGS : ∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord))
    (hGm : G.Monic) (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1) :
    ∃ (G₀ : (HahnSeries ℝ κ)[X]) (θ₁ : HahnSeries ℝ κ),
      (∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w))) ∧ G₀.Monic ∧
      (∀ n, ∃ h : Fin C.r → HahnSeries ℝ κ,
        (∀ i, h i ∈ Algebra.adjoin k (Set.range C.coord)) ∧
          G.coeff n - G₀.coeff n = ∑ i, C.z i * h i) ∧
      G₀.eval θ₁ = 0 ∧ absVal (G₀.derivative.eval θ₁) = 1 ∧ absVal (θ - θ₁) < 1 ∧
      ∃ h : Fin C.r → HahnSeries ℝ κ, (∀ i, h i ∈ expansionRing C θ θ₁) ∧
        θ = θ₁ + ∑ i, C.z i * h i := by
  classical
  set φ : MvPolynomial C.Idx k →+* HahnSeries ℝ κ :=
    (MvPolynomial.aeval (R := k) C.coord).toRingHom with hφ
  set φ₀ : MvPolynomial C.Idx k →+* HahnSeries ℝ κ :=
    (MvPolynomial.aeval (R := k) (residueSectionCoord C)).toRingHom with hφ₀
  -- the lift of `G` to `k[X_z]`
  have hlift : G ∈ lifts φ := by
    refine (lifts_iff_coeff_lifts G).2 fun n => ?_
    have h := hGS n
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨P, hP⟩ := (AlgHom.mem_range _).1 h
    exact ⟨P, hP⟩
  obtain ⟨Gt, hGt, -, hGtm⟩ := lifts_and_natDegree_eq_and_monic hlift hGm
  set G₀ := Gt.map φ₀ with hG₀
  have hG₀m : G₀.Monic := hGtm.map φ₀
  have hS : ∀ m, C.coord m ∈ Algebra.adjoin k (Set.range C.coord) :=
    fun m => Algebra.subset_adjoin ⟨m, rfl⟩
  -- the root `θ₁` of `G₀` near `θ`
  set T₀ := Algebra.adjoin k (insert θ (Set.range C.coord))
  have hT₀ : ∀ m, C.coord m ∈ T₀ := fun m => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨m, rfl⟩)
  have hT₀1 : ∀ f ∈ T₀, absVal f ≤ 1 := fun f hf => absVal_le_one_of_mem_adjoin (by
    rintro x (hx | ⟨m, rfl⟩)
    · rw [hx]; exact hθ
    · exact hcoord m) hf
  obtain ⟨H, hH, hHe⟩ := eval_map_sub_eval_map C Gt hT₀ (Algebra.subset_adjoin (Set.mem_insert θ _))
  rw [hGt, hGθ, zero_sub] at hHe
  have hG₀θ : absVal (G₀.eval θ) < 1 := by
    rw [← Valuation.map_neg, hHe]
    exact absVal_sum_z_mul_lt_one C hz fun i => hT₀1 _ (hH i)
  have hev := (IsAlgClosed.splits G₀).eval_eq_prod_roots θ
  rw [hG₀m.leadingCoeff, one_mul] at hev
  obtain ⟨θ₁, hθ₁r, hθθ₁⟩ : ∃ β ∈ G₀.roots, absVal (θ - β) < 1 := by
    by_contra hcon
    push Not at hcon
    refine (not_lt.2 ?_) hG₀θ
    rw [hev, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_induction (1 ≤ ·) _ (fun a b ha hb => one_le_mul ha hb) le_rfl ?_
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
    exact hcon β hβ
  have hG₀θ₁ : G₀.eval θ₁ = 0 := (mem_roots'.1 hθ₁r).2
  have hθ₁ : absVal θ₁ ≤ 1 := by
    rw [show θ₁ = θ - (θ - θ₁) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hθ hθθ₁.le)
  -- the ring `T` and the Taylor expansion of `G` at `θ₁`
  set T := expansionRing C θ θ₁
  have hT : ∀ m, C.coord m ∈ T := coord_mem_expansionRing C θ θ₁
  have hT1 : ∀ f ∈ T, absVal f ≤ 1 :=
    fun f hf => absVal_le_one_of_mem_expansionRing C hcoord hθ hθ₁ hf
  have hθT : θ ∈ T := mem_expansionRing C (Set.mem_insert_of_mem _ (Set.mem_insert θ _))
  have hθ₁T : θ₁ ∈ T := mem_expansionRing C (Set.mem_insert θ₁ _)
  let f : T →+* HahnSeries ℝ κ := T.val.toRingHom
  have hliftT : G ∈ lifts f := (lifts_iff_coeff_lifts G).2 fun n =>
    ⟨⟨G.coeff n, adjoin_coord_le_expansionRing C θ θ₁ (hGS n)⟩, rfl⟩
  obtain ⟨GT, hGT⟩ := (mem_lifts G).1 hliftT
  have hevT : ∀ (P : T[X]) (a : T), ((P.eval a : T) : HahnSeries ℝ κ) = (P.map f).eval (a : HahnSeries ℝ κ) :=
    fun P a => by rw [eval_map]; exact (eval₂_at_apply (p := P) f a).symm
  let θ₁T : T := ⟨θ₁, hθ₁T⟩
  let dT : T := ⟨θ - θ₁, T.sub_mem hθT hθ₁T⟩
  obtain ⟨K, hK⟩ := binomExpansion GT θ₁T dT
  have hG'θ₁ : ((GT.derivative.eval θ₁T : T) : HahnSeries ℝ κ) = G.derivative.eval θ₁ := by
    rw [hevT, ← derivative_map, hGT]
  have htaylor : G.eval θ =
      G.eval θ₁ + G.derivative.eval θ₁ * (θ - θ₁) + (K : HahnSeries ℝ κ) * (θ - θ₁) ^ 2 := by
    have h1 : ((GT.eval (θ₁T + dT) : T) : HahnSeries ℝ κ) = G.eval θ := by
      rw [hevT, hGT]
      congr 1
      show θ₁ + (θ - θ₁) = θ
      ring
    have h2 : ((GT.eval θ₁T : T) : HahnSeries ℝ κ) = G.eval θ₁ := by rw [hevT, hGT]
    rw [← h1, hK]
    simp only [AddMemClass.coe_add, MulMemClass.coe_mul, SubmonoidClass.coe_pow, h2, hG'θ₁]
    rfl
  -- `|G'(θ₁)| = 1`
  obtain ⟨e, he⟩ := sub_dvd_eval_sub (⟨θ, hθT⟩ : T) θ₁T GT.derivative
  have hG'1 : absVal (G.derivative.eval θ₁) = 1 := by
    have he' : G.derivative.eval θ - G.derivative.eval θ₁ = (θ - θ₁) * (e : HahnSeries ℝ κ) := by
      have := congrArg (fun x : T => (x : HahnSeries ℝ κ)) he
      simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, hevT, ← derivative_map,
        hGT] at this
      exact this
    rw [← hG']
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [Valuation.map_sub_swap, he', hG', map_mul]
    exact (mul_le_of_le_one_right zero_le (hT1 _ e.2)).trans_lt hθθ₁
  -- `G(θ₁) ∈ I` and the unit `u = G'(θ₁) + K (θ - θ₁)`
  obtain ⟨H₁, hH₁, hH₁e⟩ := eval_map_sub_eval_map C Gt hT hθ₁T
  rw [hGt, ← hG₀, hG₀θ₁, sub_zero] at hH₁e
  set u := G.derivative.eval θ₁ + (K : HahnSeries ℝ κ) * (θ - θ₁) with hu
  have hu1 : absVal u = 1 := by
    rw [← hG'1, hu]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [add_sub_cancel_left, hG'1, map_mul]
    exact (mul_le_of_le_one_left zero_le (hT1 _ K.2)).trans_lt hθθ₁
  have huT : u ∈ T := T.add_mem (by rw [← hG'θ₁]; exact (GT.derivative.eval θ₁T).2)
    (T.mul_mem K.2 dT.2)
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  -- the coefficients of `G - G₀`, and the derivative of `G₀`
  obtain ⟨H₂, hH₂, hH₂e⟩ := eval_map_sub_eval_map C Gt.derivative hT hθ₁T
  rw [← derivative_map, ← derivative_map, hGt, ← hG₀] at hH₂e
  refine ⟨G₀, θ₁, fun n => ?_, hG₀m, fun n => ?_, hG₀θ₁, ?_, hθθ₁, ?_⟩
  · rw [hG₀, coeff_map]
    exact aeval_residueSectionCoord_mem C _
  · obtain ⟨h, hh, he⟩ := aeval_sub_aeval_residueSectionCoord C hS (Gt.coeff n)
    refine ⟨h, hh, ?_⟩
    rw [← hGt, hG₀, coeff_map, coeff_map]
    exact he
  · rw [← hG'1]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [Valuation.map_sub_swap, hH₂e, hG'1]
    exact absVal_sum_z_mul_lt_one C hz fun i => hT1 _ (hH₂ i)
  · refine ⟨fun i => -(H₁ i * u⁻¹), fun i => T.neg_mem (T.mul_mem (hH₁ i)
      (inv_mem_localRing huT hu1)), ?_⟩
    have hGθ₁ : G.eval θ₁ = -((θ - θ₁) * u) := by
      rw [hGθ] at htaylor
      rw [hu]
      linear_combination -htaylor
    rw [show ∑ i, C.z i * -(H₁ i * u⁻¹) = -((∑ i, C.z i * H₁ i) * u⁻¹) by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring, ← hH₁e, hGθ₁, neg_mul, neg_neg, mul_assoc,
      mul_inv_cancel₀ hu0, mul_one]
    ring

end Specialization

section Expansion

variable (C : Chart k κ) {θ θ₁ : HahnSeries ℝ κ}

/-- **The expansion to first order.** If `θ - θ₁ = ∑ x_i h_i` with `h_i ∈ T`, then every `g ∈ T`
is `g₀ + ∑ x_i h_i` with `g₀` in the residue section `B` and `h_i ∈ T`. -/
theorem exists_expansion_one (hz : ∀ i, absVal (C.z i) < 1)
    (hcoord : ∀ m, absVal (C.coord m) ≤ 1) (hθ : absVal θ ≤ 1) (hθ₁ : absVal θ₁ ≤ 1)
    (hθθ₁ : ∃ h : Fin C.r → HahnSeries ℝ κ, (∀ i, h i ∈ expansionRing C θ θ₁) ∧
      θ = θ₁ + ∑ i, C.z i * h i)
    {g : HahnSeries ℝ κ} (hg : g ∈ expansionRing C θ θ₁) :
    ∃ g₀ ∈ sectionRing C θ₁, ∃ h : Fin C.r → HahnSeries ℝ κ,
      (∀ i, h i ∈ expansionRing C θ θ₁) ∧ g = g₀ + ∑ i, C.z i * h i := by
  set T := expansionRing C θ θ₁ with hTdef
  set B := sectionRing C θ₁ with hBdef
  have hBT : B ≤ T := sectionRing_le_expansionRing C θ θ₁
  have hzT : ∀ i, C.z i ∈ T := z_mem_expansionRing C θ θ₁
  have hT1 : ∀ f ∈ T, absVal f ≤ 1 :=
    fun f hf => absVal_le_one_of_mem_expansionRing C hcoord hθ hθ₁ hf
  have hsumT : ∀ g₀ ∈ B, ∀ h : Fin C.r → HahnSeries ℝ κ, (∀ i, h i ∈ T) →
      g₀ + ∑ i, C.z i * h i ∈ T := fun g₀ hg₀ h hh =>
    T.add_mem (hBT hg₀) (T.sum_mem fun i _ => T.mul_mem (hzT i) (hh i))
  let Q : Subalgebra k (HahnSeries ℝ κ) :=
    { carrier := {g | ∃ g₀ ∈ B, ∃ h : Fin C.r → HahnSeries ℝ κ, (∀ i, h i ∈ T) ∧
        g = g₀ + ∑ i, C.z i * h i}
      mul_mem' := by
        rintro a b ⟨a₀, ha₀, h, hh, ha⟩ ⟨b₀, hb₀, h', hh', hb⟩
        have hbT : b ∈ T := hb ▸ hsumT b₀ hb₀ h' hh'
        refine ⟨a₀ * b₀, B.mul_mem ha₀ hb₀, fun i => a₀ * h' i + h i * b,
          fun i => T.add_mem (T.mul_mem (hBT ha₀) (hh' i)) (T.mul_mem (hh i) hbT), ?_⟩
        have e : ∑ i, C.z i * (a₀ * h' i + h i * b) =
            a₀ * ∑ i, C.z i * h' i + (∑ i, C.z i * h i) * b := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e, ha]
        rw [hb]
        ring
      add_mem' := by
        rintro a b ⟨a₀, ha₀, h, hh, ha⟩ ⟨b₀, hb₀, h', hh', hb⟩
        refine ⟨a₀ + b₀, B.add_mem ha₀ hb₀, h + h', fun i => T.add_mem (hh i) (hh' i), ?_⟩
        rw [ha, hb]
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      algebraMap_mem' := fun c => ⟨algebraMap k _ c, B.algebraMap_mem c, 0,
        fun _ => T.zero_mem, by simp⟩ }
  have hQ : ∀ x ∈ insert θ₁ (insert θ (Set.range C.coord)), x ∈ Q := by
    intro x hx
    rcases hx with hx | hx | ⟨m, rfl⟩
    · rw [hx]
      exact ⟨θ₁, mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _)), 0,
        fun _ => T.zero_mem, by simp⟩
    · rw [hx]
      obtain ⟨h, hh, he⟩ := hθθ₁
      exact ⟨θ₁, mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _)), h, hh, he⟩
    · rcases m with i | m
      · refine ⟨0, B.zero_mem, Pi.single i 1, fun j => ?_, ?_⟩
        · rw [Pi.single_apply]
          split_ifs
          exacts [T.one_mem, T.zero_mem]
        · show C.z i = 0 + _
          simp [Pi.single_apply]
      · exact ⟨C.coord (Sum.inr m), mem_localRing_of_mem (Algebra.subset_adjoin
          (Set.mem_insert_of_mem _ ⟨m, rfl⟩)), 0, fun _ => T.zero_mem, by simp⟩
  have hadj : Algebra.adjoin k (insert θ₁ (insert θ (Set.range C.coord))) ≤ Q :=
    Algebra.adjoin_le hQ
  have hinv : ∀ s ∈ Q, absVal s = 1 → s⁻¹ ∈ Q := by
    rintro s ⟨s₀, hs₀, h, hh, hs⟩ hs1
    have hsT : s ∈ T := hs ▸ hsumT s₀ hs₀ h hh
    have hlt : absVal (∑ i, C.z i * h i) < 1 :=
      absVal_sum_z_mul_lt_one C hz fun i => hT1 _ (hh i)
    have hs₀1 : absVal s₀ = 1 := by
      have hd : s₀ - s = -∑ i, C.z i * h i := by rw [hs]; ring
      rw [← hs1]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [hd, Valuation.map_neg, hs1]
      exact hlt
    have hs0 : s ≠ 0 := fun h0 => by rw [h0, map_zero] at hs1; exact zero_ne_one hs1
    have hs₀0 : s₀ ≠ 0 := fun h0 => by rw [h0, map_zero] at hs₀1; exact zero_ne_one hs₀1
    refine ⟨s₀⁻¹, inv_mem_localRing hs₀ hs₀1, fun i => -(h i * (s⁻¹ * s₀⁻¹)),
      fun i => T.neg_mem (T.mul_mem (hh i) (T.mul_mem (inv_mem_localRing hsT hs1)
        (hBT (inv_mem_localRing hs₀ hs₀1)))), ?_⟩
    rw [show ∑ i, C.z i * -(h i * (s⁻¹ * s₀⁻¹)) = -((∑ i, C.z i * h i) * (s⁻¹ * s₀⁻¹)) by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring,
      show ∑ i, C.z i * h i = s - s₀ by rw [hs]; ring]
    field_simp
    ring
  obtain ⟨a, ha, t, ht, ht1, rfl⟩ := hg
  rw [div_eq_mul_inv]
  exact Q.mul_mem (hadj ha) (hinv t (hadj ht) ht1)

/-- `x^α` as the evaluation of the monomial `X^α`, and `x^{α + e_i} = x^α x_i`. -/
theorem eval_monomial_add_single (α : Fin C.r →₀ ℕ) (i : Fin C.r) (a : HahnSeries ℝ κ) :
    MvPolynomial.eval C.z (MvPolynomial.monomial (α + Finsupp.single i 1) a) =
      MvPolynomial.eval C.z (MvPolynomial.monomial α a) * C.z i := by
  rw [MvPolynomial.monomial_add_single, map_mul, pow_one, MvPolynomial.eval_X]

theorem eval_monomial_eq_mul (α : Fin C.r →₀ ℕ) (a : HahnSeries ℝ κ) :
    MvPolynomial.eval C.z (MvPolynomial.monomial α a) =
      a * MvPolynomial.eval C.z (MvPolynomial.monomial α 1) := by
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]

/-- **The expansion to order `N`.** If `θ - θ₁ = ∑ x_i h_i` with `h_i ∈ T`, then every `g ∈ T`
is `c(x) + e(x)` with `c` a polynomial over the residue section `B` and `e` a polynomial over
`T` whose monomials have total degree at least `N`. -/
theorem exists_expansion (hz : ∀ i, absVal (C.z i) < 1)
    (hcoord : ∀ m, absVal (C.coord m) ≤ 1) (hθ : absVal θ ≤ 1) (hθ₁ : absVal θ₁ ≤ 1)
    (hθθ₁ : ∃ h : Fin C.r → HahnSeries ℝ κ, (∀ i, h i ∈ expansionRing C θ θ₁) ∧
      θ = θ₁ + ∑ i, C.z i * h i)
    {g : HahnSeries ℝ κ} (hg : g ∈ expansionRing C θ θ₁) (N : ℕ) :
    ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
      ∃ e : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, e.coeff α ∈ expansionRing C θ θ₁) ∧
        (∀ α, e.coeff α ≠ 0 → N ≤ ∑ i, α i) ∧
        g = MvPolynomial.eval C.z c + MvPolynomial.eval C.z e := by
  classical
  set T := expansionRing C θ θ₁
  set B := sectionRing C θ₁
  induction N with
  | zero =>
    refine ⟨0, fun _ => by simp [B.zero_mem], MvPolynomial.C g, fun α => ?_,
      fun _ _ => Nat.zero_le _, by simp⟩
    rw [MvPolynomial.coeff_C]
    split_ifs
    exacts [hg, T.zero_mem]
  | succ N ih =>
    obtain ⟨c, hc, e, he, hdeg, hge⟩ := ih
    choose d hd h hh hdh using fun α => exists_expansion_one C hz hcoord hθ hθ₁ hθθ₁ (he α)
    refine ⟨c + ∑ α ∈ e.support, MvPolynomial.monomial α (d α), fun β => ?_,
      ∑ α ∈ e.support, ∑ i, MvPolynomial.monomial (α + Finsupp.single i 1) (h α i),
      fun β => ?_, fun β hβ => ?_, ?_⟩
    · simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_sum]
      refine B.add_mem (hc β) (B.sum_mem fun α _ => ?_)
      rw [MvPolynomial.coeff_monomial]
      split_ifs
      exacts [hd α, B.zero_mem]
    · rw [MvPolynomial.coeff_sum]
      refine T.sum_mem fun α _ => ?_
      rw [MvPolynomial.coeff_sum]
      refine T.sum_mem fun i _ => ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs
      exacts [hh α i, T.zero_mem]
    · rw [MvPolynomial.coeff_sum] at hβ
      obtain ⟨α, hα, hα0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
      rw [MvPolynomial.coeff_sum] at hα0
      obtain ⟨i, -, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα0
      rw [MvPolynomial.coeff_monomial] at hi0
      split_ifs at hi0 with hαβ
      · subst hαβ
        have hN := hdeg α (MvPolynomial.mem_support_iff.1 hα)
        have hs : ∑ j, (α + Finsupp.single i 1 : Fin C.r →₀ ℕ) j = ∑ j, α j + 1 := by
          simp [Finset.sum_add_distrib, Finsupp.single_apply]
        omega
      · exact absurd rfl hi0
    · rw [hge, map_add, add_assoc]
      congr 1
      rw [map_sum, map_sum]
      conv_lhs => rw [e.as_sum, map_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_sum, hdh α, eval_monomial_eq_mul, eval_monomial_eq_mul C α (d α), add_mul,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_monomial_add_single, eval_monomial_eq_mul C α (h α i)]
      ring

/-- A polynomial over `T` whose monomials have total degree at least `N` takes a value of
absolute value at most `ρ^N` at `x`, where `|x_i| ≤ ρ ≤ 1`. -/
theorem absVal_eval_le_pow {ρ : ℝ≥0} (hρ : ∀ i, absVal (C.z i) ≤ ρ) (hρ1 : ρ ≤ 1) {N : ℕ}
    {e : MvPolynomial (Fin C.r) (HahnSeries ℝ κ)} (he : ∀ α, absVal (e.coeff α) ≤ 1)
    (hdeg : ∀ α, e.coeff α ≠ 0 → N ≤ ∑ i, α i) :
    absVal (MvPolynomial.eval C.z e) ≤ ρ ^ N := by
  rw [MvPolynomial.eval_eq']
  refine absVal.map_sum_le fun α hα => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left zero_le (he α)).trans ?_
  calc ∏ i, absVal (C.z i ^ α i) ≤ ∏ i, ρ ^ α i :=
        Finset.prod_le_prod fun i _ => by
          rw [map_pow]; exact pow_le_pow_left₀ zero_le (hρ i) _
    _ = ρ ^ ∑ i, α i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ ρ ^ N := pow_le_pow_of_le_one zero_le hρ1 (hdeg α (MvPolynomial.mem_support_iff.1 hα))

/-- **The expansion converges.** If `θ - θ₁ = ∑ x_i h_i` with `h_i ∈ T`, then every `g ∈ T` is
approximated to any precision by `c(x)` with `c` a polynomial over the residue section `B`. -/
theorem exists_absVal_sub_eval_lt (hz : ∀ i, absVal (C.z i) < 1)
    (hcoord : ∀ m, absVal (C.coord m) ≤ 1) (hθ : absVal θ ≤ 1) (hθ₁ : absVal θ₁ ≤ 1)
    (hθθ₁ : ∃ h : Fin C.r → HahnSeries ℝ κ, (∀ i, h i ∈ expansionRing C θ θ₁) ∧
      θ = θ₁ + ∑ i, C.z i * h i)
    {g : HahnSeries ℝ κ} (hg : g ∈ expansionRing C θ θ₁) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
      absVal (g - MvPolynomial.eval C.z c) < ε := by
  set ρ : ℝ≥0 := Finset.univ.sup fun i => absVal (C.z i)
  have hρ : ∀ i, absVal (C.z i) ≤ ρ := fun i => Finset.le_sup (f := fun i => absVal (C.z i))
    (Finset.mem_univ i)
  have hρ1 : ρ < 1 := (Finset.sup_lt_iff (by simp)).2 fun i _ => hz i
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hρ1
  obtain ⟨c, hc, e, he, hdeg, hge⟩ := exists_expansion C hz hcoord hθ hθ₁ hθθ₁ hg N
  refine ⟨c, hc, ?_⟩
  rw [hge, add_sub_cancel_left]
  exact (absVal_eval_le_pow C hρ hρ1.le
    (fun α => absVal_le_one_of_mem_expansionRing C hcoord hθ hθ₁ (he α)) hdeg).trans_lt hN

end Expansion

section Chart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **The residue section (first claim after Statement 16.5.6).** Let `C = (R; x; y; W)` be a
regular local chart of `L`. There is a standard étale presentation `(z, θ, G)` of `R`, and the
specialization `G₀` of `G` along `x_1 ⋯ x_r = 0`, with coefficients in `k[y, W]`, has a simple
root `θ₁` with `|θ - θ₁| < 1`, the specialization of `θ`. Every element `f` of `R` expands along
`x_1 ⋯ x_r = 0` with coefficients in the local ring `B` of `k[y, W, θ₁]`: it is approximated to
any precision by `c(x)` with `c` a polynomial over `B`. -/
theorem exists_residueSection [IsAlgClosed (HahnSeries ℝ κ)] (hC : IsRegularLocalChart L C) :
    ∃ θ ∈ C.ring, ∃ (G G₀ : (HahnSeries ℝ κ)[X]) (θ₁ : HahnSeries ℝ κ),
      (∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord)) ∧ G.Monic ∧ G.eval θ = 0 ∧
      absVal (G.derivative.eval θ) = 1 ∧
      C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) ∧
      (∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w))) ∧ G₀.Monic ∧
      (∀ n, ∃ h : Fin C.r → HahnSeries ℝ κ,
        (∀ i, h i ∈ Algebra.adjoin k (Set.range C.coord)) ∧
          G.coeff n - G₀.coeff n = ∑ i, C.z i * h i) ∧
      G₀.eval θ₁ = 0 ∧ absVal (G₀.derivative.eval θ₁) = 1 ∧ absVal (θ - θ₁) < 1 ∧
      ∀ f ∈ C.ring, ∀ ε : ℝ≥0, 0 < ε →
        ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
          absVal (f - MvPolynomial.eval C.z c) < ε := by
  obtain ⟨θ, hθR, hcoeff, hder, hR⟩ := IsRegularLocalChart.exists_minpoly_root hC
  set F := IntermediateField.adjoin k (Set.range C.coord)
  have hint : IsIntegral F θ := by
    by_contra h
    rw [minpoly.eq_zero h, derivative_zero, map_zero, map_zero] at hder
    exact zero_ne_one hder
  set G := (minpoly F θ).map (algebraMap F (HahnSeries ℝ κ))
  have hGS : ∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord) := fun n => by
    rw [coeff_map]; exact hcoeff n
  have hGm : G.Monic := (minpoly.monic hint).map _
  have hGθ : G.eval θ = 0 := by rw [eval_map_algebraMap, minpoly.aeval]
  have hG' : absVal (G.derivative.eval θ) = 1 := by
    rw [derivative_map, eval_map_algebraMap]; exact hder
  have hz := hC.absVal_z_lt_one
  have hcoord : ∀ m, absVal (C.coord m) ≤ 1 := fun m =>
    absVal_le_one_of_mem_localRing hC.model.2.2.2 (IsRegularLocalChart.coord_mem hC m)
  have hθ : absVal θ ≤ 1 := absVal_le_one_of_mem_localRing hC.model.2.2.2 hθR
  obtain ⟨G₀, θ₁, hG₀S, hG₀m, hdiff, hG₀θ₁, hG₀', hθθ₁, hexp⟩ :=
    exists_specialization C hz hcoord hθ hGS hGm hGθ hG'
  have hθ₁ : absVal θ₁ ≤ 1 := by
    rw [show θ₁ = θ - (θ - θ₁) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hθ hθθ₁.le)
  refine ⟨θ, hθR, G, G₀, θ₁, hGS, hGm, hGθ, hG', hR, hG₀S, hG₀m, hdiff, hG₀θ₁, hG₀', hθθ₁,
    fun f hf ε hε => exists_absVal_sub_eval_lt C hz hcoord hθ hθ₁ hexp ?_ hε⟩
  rw [hR] at hf
  exact localRing_mono (Algebra.adjoin_mono (Set.subset_insert _ _)) hf

/-- The étale generator and the residue section of a chart `C = (R; x; y; W)`, in the form used
by the charts up and down of the outside case (item O6h of the plan for Statement M): `θ ∈ R` is
a root of `G` with coefficients in `k[z]` and `|G'(θ)| = 1`, and `R` is the local ring of
`k[z, θ]`; `G₀` is monic with coefficients in `k[y, W] ⊆ R`, `G - G₀` has coefficients in
`(x_1, …, x_r) R`, and `θ₁` is a root of `G₀` with `|G₀'(θ₁)| = 1` and `|θ - θ₁| < 1`. The
field names are those of the hypotheses of the assembly. -/
structure IsEtaleResidueSection (C : Chart k κ) (θ : HahnSeries ℝ κ) (G : (HahnSeries ℝ κ)[X])
    (θ₁ : HahnSeries ℝ κ) (G₀ : (HahnSeries ℝ κ)[X]) : Prop where
  hθ : θ ∈ C.ring
  hGS : ∀ n, G.coeff n ∈ Algebra.adjoin k (Set.range C.coord)
  hGθ : G.eval θ = 0
  hG' : absVal (G.derivative.eval θ) = 1
  hring : C.ring = localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))
  hG₀m : G₀.Monic
  hG₀ : ∀ n, G₀.coeff n ∈ C.ring
  hdiff : ∀ n, ∃ h : Fin C.r → HahnSeries ℝ κ, (∀ i, h i ∈ C.ring) ∧
    G.coeff n - G₀.coeff n = ∑ i, C.z i * h i
  hG₀θ₁ : G₀.eval θ₁ = 0
  hG₀' : absVal (G₀.derivative.eval θ₁) = 1
  hθθ₁ : absVal (θ - θ₁) < 1
  hG₀yw : ∀ n, G₀.coeff n ∈ Algebra.adjoin k (Set.range (Sum.elim C.y C.w))

/-- **The étale generator and the residue section of a chart** (item O6h of the plan for
Statement M). Every regular local chart has an étale generator `(θ, G)` and a residue section
`(θ₁, G₀)` with the coefficients of `G₀` in `k[y, W]`. This is `exists_residueSection`, with
`k[z] ⊆ R` (`IsRegularLocalChart.adjoin_coord_le`). -/
theorem exists_isEtaleResidueSection [IsAlgClosed (HahnSeries ℝ κ)]
    (hC : IsRegularLocalChart L C) :
    ∃ (θ : HahnSeries ℝ κ) (G : (HahnSeries ℝ κ)[X]) (θ₁ : HahnSeries ℝ κ)
      (G₀ : (HahnSeries ℝ κ)[X]), IsEtaleResidueSection C θ G θ₁ G₀ := by
  obtain ⟨θ, hθ, G, G₀, θ₁, hGS, -, hGθ, hG', hring, hG₀yw, hG₀m, hdiff, hG₀θ₁, hG₀', hθθ₁, -⟩ :=
    exists_residueSection hC
  have hle := IsRegularLocalChart.adjoin_coord_le hC
  refine ⟨θ, G, θ₁, G₀, hθ, hGS, hGθ, hG', hring, hG₀m,
    fun n => hle (Algebra.adjoin_mono (range_residueCoord_subset C) (hG₀yw n)), fun n => ?_,
    hG₀θ₁, hG₀', hθθ₁, hG₀yw⟩
  obtain ⟨h, hh, hd⟩ := hdiff n
  exact ⟨h, fun i => hle (hh i), hd⟩

end Chart

end Singularity.Monomialization
