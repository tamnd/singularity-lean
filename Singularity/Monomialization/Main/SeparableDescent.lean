/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Krasner

/-!
# Separable descent of henselizations

Lemma 17.2.1 of Volume 10 of the handbook, in one big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed: let `K` and `M` be subfields of `Ω` finitely generated over `k`, let `M^s` be the separable closure of `M` in `Ω`, and let `T ∈ Ω`. If `M ⊆ K^h`, `T ∈ K^h` and `K ⊆ (M^s(T))^h`, then there is a field `l`, finitely generated over `k`, with `M ⊆ l ⊆ M^s ∩ K^h` and `(l(T))^h = K^h`.

## Main results

* `mem_of_mem_adjoin_simple`: an element of `H` that lies in `F(γ)`, where the minimal polynomial of `γ` over `F ⊆ H` has degree at most that over `H`, lies in `F`.
* `coeff_minpoly_mem_separableClosure`: the minimal polynomial over `H ⊇ M` of an element separable over `M` has its coefficients in `M^s`.
* `exists_finset_mem_henselizationIn`: an element of `(E(T))^h` lies in `(k(S)(T))^h` for a finite subset `S` of `E`.
* `henselizationIn_adjoinOne_inf_eq`: Steps 1 to 4 of the book's proof, `((M^s ∩ K^h)(T))^h = K^h`.
* `exists_separableDescent`: Lemma 17.2.1.

## The proof

Steps 1 to 4 are the book's. Put `H = K^h`, `E = M^s ∩ H` and `F = (E(T))^h`. Then `F ⊆ H` by (H2). The field `F(M^s)` is algebraic over `F`, so it is henselian by (H2) and contains `K`. An element `a ∈ K` lies in `F(γ)` for a primitive element `γ` of a finite separable extension of `M` inside `M^s`. The coefficients of the minimal polynomial `g` of `γ` over `H` lie in `M^s ∩ H ⊆ F`, so `g` is also the minimal polynomial of `γ` over `F`, and comparing coordinates in the basis `1, γ, …, γ^(m-1)` gives `a ∈ F`. So `K ⊆ F` and `F = K^h`.

Step 5 differs from the book. The book shows that the union of the fields `(M(S)(T))^h` over finite subsets `S ⊆ E` is henselian with (H3). Here each generator `b` of `K` is handled directly. By (H1), `b` is separable over `E(T)` and is a limit of elements of `E(T)`. Finitely many elements of `E` give a field `E₁ = k(S₁)(T)` that contains the coefficients of the minimal polynomial of `b` over `E(T)`, so `b` is separable over `E₁`. An element `c ∈ E(T)` closer to `b` than every other conjugate of `b` over `E₁` lies in `k(S₂)(T)` for a finite `S₂ ⊆ E`, and Krasner's lemma (H4) puts `b` in `(k(S₁ ∪ S₂)(T))^h`.
-/

open Polynomial
open scoped NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Let `F ⊆ H` be intermediate fields of `L/K` and `γ ∈ L` integral over `F`, with the minimal polynomial of `γ` over `F` of degree at most that over `H`. Then an element of `H` that lies in `F(γ)` lies in `F`. This is the comparison of coordinates in Step 3 of the proof of Lemma 17.2.1. -/
theorem mem_of_mem_adjoin_simple {K L : Type*} [Field K] [Field L] [Algebra K L]
    {F H : IntermediateField K L} (hFH : F ≤ H) {γ : L} (hγ : IsIntegral F γ)
    (hdeg : (minpoly F γ).natDegree ≤ (minpoly H γ).natDegree) {a : L} (haH : a ∈ H)
    (haF : a ∈ IntermediateField.adjoin F {γ}) : a ∈ F := by
  obtain ⟨p, hpdeg, hp⟩ := (IntermediateField.adjoin.powerBasis hγ).exists_eq_aeval ⟨a, haF⟩
  rw [IntermediateField.adjoin.powerBasis_dim] at hpdeg
  have ha : a = aeval γ p := by
    have h1 := congrArg (IntermediateField.val _) hp
    rw [← aeval_algHom_apply] at h1
    simpa using h1
  set ι := (IntermediateField.inclusion hFH).toRingHom
  have hq : aeval γ (p.map ι - C ⟨a, haH⟩) = 0 := by
    rw [map_sub, aeval_C, aeval_def, eval₂_map, sub_eq_zero]
    exact ha.symm
  have hq0 : p.map ι - C ⟨a, haH⟩ = 0 := by
    by_contra hne
    have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero H γ hne hq)
    rw [natDegree_sub_C, natDegree_map] at h1
    omega
  have h0 : (p.map ι - C (⟨a, haH⟩ : H)).coeff 0 = 0 := by rw [hq0, coeff_zero]
  rw [coeff_sub, coeff_map, coeff_C_zero, sub_eq_zero] at h0
  have h2 : ((p.coeff 0 : F) : L) = a := congrArg Subtype.val h0
  rw [← h2]
  exact (p.coeff 0).2

/-- Let `F` and `H` be intermediate fields of `L/K` and `γ ∈ L` integral over `H`. If the coefficients of the minimal polynomial of `γ` over `H` lie in `F`, then the minimal polynomial of `γ` over `F` has degree at most that over `H`. -/
theorem natDegree_minpoly_le_of_coeff_mem {K L : Type*} [Field K] [Field L] [Algebra K L]
    {F H : IntermediateField K L} {γ : L} (hγ : IsIntegral H γ)
    (h : ∀ n, ((minpoly H γ).coeff n : L) ∈ F) :
    (minpoly F γ).natDegree ≤ (minpoly H γ).natDegree := by
  have hl : (minpoly H γ).map (algebraMap H L) ∈ lifts (algebraMap F L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨q, hq, hdeg, hmon⟩ :=
    lifts_and_natDegree_eq_and_monic hl ((minpoly.monic hγ).map _)
  have hq0 : aeval γ q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hq, eval_map, ← aeval_def, minpoly.aeval]
  rw [natDegree_map] at hdeg
  exact hdeg ▸ natDegree_le_of_dvd (minpoly.dvd F γ hq0) hmon.ne_zero

/-- Let `E` and `E'` be intermediate fields of `L/K` and `b ∈ L` separable over `E`. If the coefficients of the minimal polynomial of `b` over `E` lie in `E'`, then `b` is separable over `E'`. -/
theorem isSeparable_of_minpoly_coeff_mem {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E E' : IntermediateField K L} {b : L} (hb : IsSeparable E b)
    (h : ∀ n, ((minpoly E b).coeff n : L) ∈ E') : IsSeparable E' b := by
  have hl : (minpoly E b).map (algebraMap E L) ∈ lifts (algebraMap E' L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hl
  have hsep : q.Separable := by
    rw [← separable_map (algebraMap E' L), hq, separable_map]
    exact hb
  have hq0 : aeval b q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hq, eval_map, ← aeval_def, minpoly.aeval]
  exact hsep.of_dvd (minpoly.dvd E' b hq0)

/-- Let `P S x` be a property of finite sets `S` and elements `x` that is monotone in `S`. If every `x` in a finite set `G` has some finite `S ⊆ E` with `P S x`, then one finite `S ⊆ E` works for all `x ∈ G`. -/
theorem exists_finset_forall_of_mono {α β : Type*} {E : Set α} {P : Finset α → β → Prop}
    (hP : ∀ S S' x, S ⊆ S' → P S x → P S' x) (G : Finset β)
    (h : ∀ x ∈ G, ∃ S : Finset α, ↑S ⊆ E ∧ P S x) :
    ∃ S : Finset α, ↑S ⊆ E ∧ ∀ x ∈ G, P S x := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert y G _ ih =>
    obtain ⟨S, hSE, hS⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨S', hS'E, hS'⟩ := h y (Finset.mem_insert_self y G)
    refine ⟨S ∪ S', by rw [Finset.coe_union]; exact Set.union_subset hSE hS'E, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hP _ _ _ Finset.subset_union_right hS'
    · exact hP _ _ _ Finset.subset_union_left (hS x hx)

/-- If `L ⊆ L'`, then `L(T) ⊆ L'(T)`. -/
theorem adjoinOne_le_adjoinOne_of_le {L L' : IntermediateField k (HahnSeries ℝ κ)} (h : L ≤ L')
    (T : HahnSeries ℝ κ) : adjoinOne L T ≤ adjoinOne L' T :=
  adjoinOne_le (h.trans (le_adjoinOne L' T)) mem_adjoinOne_self

/-- If `S ⊆ S'`, then `k(S)(T) ⊆ k(S')(T)`. -/
theorem adjoinOne_adjoin_mono {S S' : Finset (HahnSeries ℝ κ)} (h : S ⊆ S') (T : HahnSeries ℝ κ) :
    adjoinOne (IntermediateField.adjoin k (S : Set (HahnSeries ℝ κ))) T ≤
      adjoinOne (IntermediateField.adjoin k (S' : Set (HahnSeries ℝ κ))) T :=
  adjoinOne_le_adjoinOne_of_le (IntermediateField.adjoin.mono k _ _ (Finset.coe_subset.2 h)) T

/-- An element of `E(T)` lies in `k(S)(T)` for a finite subset `S` of `E`. -/
theorem exists_finset_mem_adjoinOne {E : IntermediateField k (HahnSeries ℝ κ)}
    {T x : HahnSeries ℝ κ} (hx : x ∈ adjoinOne E T) :
    ∃ S : Finset (HahnSeries ℝ κ), ↑S ⊆ (E : Set (HahnSeries ℝ κ)) ∧
      x ∈ adjoinOne (IntermediateField.adjoin k (S : Set (HahnSeries ℝ κ))) T := by
  classical
  have hx' : x ∈ IntermediateField.adjoin k
      ((E : Set (HahnSeries ℝ κ)) ∪ Set.range fun _ : Unit => T) := hx
  obtain ⟨U, hU, hxU⟩ := IntermediateField.exists_finset_of_mem_adjoin hx'
  refine ⟨U.filter (· ∈ E), fun y hy => (Finset.mem_filter.1 hy).2, ?_⟩
  refine IntermediateField.adjoin_le_iff.2 (fun y hy => ?_) hxU
  by_cases hyE : y ∈ E
  · exact le_adjoinOne _ T
      (IntermediateField.subset_adjoin k _ (Finset.mem_filter.2 ⟨hy, hyE⟩))
  · obtain ⟨_, rfl⟩ := (hU hy).resolve_left hyE
    exact mem_adjoinOne_self

/-- For a nonzero polynomial `p` over `Ω` and `a ∈ Ω`, there is `ρ > 0` with `ρ ≤ |a - b|` for every root `b ≠ a` of `p`. -/
theorem exists_pos_le_absVal_sub_of_isRoot {p : (HahnSeries ℝ κ)[X]} (hp : p ≠ 0)
    (a : HahnSeries ℝ κ) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ b, p.IsRoot b → b ≠ a → ρ ≤ absVal (a - b) := by
  classical
  set s : Finset ℝ≥0 :=
    insert 1 ((p.roots.toFinset.erase a).image fun b => absVal (a - b))
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.min' hs, (Finset.lt_min'_iff s hs).2 fun y hy => ?_, fun b hb hba => ?_⟩
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2
        (sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm))
  · exact s.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨b,
      Finset.mem_erase.2 ⟨hba, Multiset.mem_toFinset.2 ((mem_roots hp).2 hb)⟩, rfl⟩))

/-- Every element of `M` lies in the separable closure `M^s` of `M` in `Ω`. -/
theorem le_separableClosure_restrictScalars (M : IntermediateField k (HahnSeries ℝ κ)) :
    M ≤ (separableClosure M (HahnSeries ℝ κ)).restrictScalars k :=
  fun x hx => (separableClosure M (HahnSeries ℝ κ)).algebraMap_mem ⟨x, hx⟩

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- Let `Ω` be algebraically closed, `M ⊆ H` subfields of `Ω` and `γ` separable over `M`. Then the coefficients of the minimal polynomial of `γ` over `H` lie in the separable closure `M^s` of `M` in `Ω`: its roots are conjugates of `γ` over `M`. -/
theorem coeff_minpoly_mem_separableClosure {M H : IntermediateField k (HahnSeries ℝ κ)}
    (hMH : M ≤ H) {γ : HahnSeries ℝ κ} (hγ : IsSeparable M γ) (n : ℕ) :
    ((minpoly H γ).coeff n : HahnSeries ℝ κ) ∈ separableClosure M (HahnSeries ℝ κ) := by
  have hγH : IsIntegral H γ := (isAlgebraic_of_le hMH hγ.isIntegral.isAlgebraic).isIntegral
  have hmon : ((minpoly H γ).map (algebraMap H (HahnSeries ℝ κ))).Monic :=
    (minpoly.monic hγH).map _
  have hr : ∀ r ∈ ((minpoly H γ).map (algebraMap H (HahnSeries ℝ κ))).roots,
      r ∈ (separableClosure M (HahnSeries ℝ κ)).val.toRingHom.range := by
    intro r hr
    have hr0 : aeval r (minpoly H γ) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (mem_roots hmon.ne_zero).1 hr
    obtain ⟨g, hg⟩ := minpoly_dvd_map_inclusion hMH γ
    have h1 : aeval r ((minpoly M γ).map (IntermediateField.inclusion hMH).toRingHom) = 0 := by
      rw [hg, map_mul, hr0, zero_mul]
    rw [aeval_def, eval₂_map] at h1
    have heq : minpoly M γ = minpoly M r :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hγ.isIntegral) h1
        (minpoly.monic hγ.isIntegral)
    have hrs : IsSeparable M r := by
      rw [IsSeparable, ← heq]
      exact hγ
    exact ⟨⟨r, hrs⟩, rfl⟩
  have hl := Splits.mem_lift_of_roots_mem_range (IsAlgClosed.splits _) hmon _ hr
  obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 hl n
  rw [coeff_map] at hy
  have hy' : ((minpoly H γ).coeff n : HahnSeries ℝ κ) = y := hy.symm
  rw [hy']
  exact y.2

/-- Let `Ω` be algebraically closed. An element `b` of `(E(T))^h` lies in `(k(S)(T))^h` for a finite subset `S` of `E`. The proof uses (H1) and Krasner's lemma (H4). -/
theorem exists_finset_mem_henselizationIn {E : IntermediateField k (HahnSeries ℝ κ)}
    {T b : HahnSeries ℝ κ} (hb : b ∈ henselizationIn (adjoinOne E T)) :
    ∃ S : Finset (HahnSeries ℝ κ), ↑S ⊆ (E : Set (HahnSeries ℝ κ)) ∧
      b ∈ henselizationIn
        (adjoinOne (IntermediateField.adjoin k (S : Set (HahnSeries ℝ κ))) T) := by
  classical
  obtain ⟨hbs, hbc⟩ := mem_henselizationIn_iff.1 hb
  obtain ⟨S₁, hS₁E, hS₁⟩ := exists_finset_forall_of_mono (E := (E : Set (HahnSeries ℝ κ)))
    (P := fun S n => ((minpoly (adjoinOne E T) b).coeff n : HahnSeries ℝ κ) ∈
      adjoinOne (IntermediateField.adjoin k (S : Set (HahnSeries ℝ κ))) T)
    (fun _ _ _ h hn => adjoinOne_adjoin_mono h T hn)
    (Finset.range ((minpoly (adjoinOne E T) b).natDegree + 1))
    (fun n _ => exists_finset_mem_adjoinOne ((minpoly (adjoinOne E T) b).coeff n).2)
  have hb₁ : IsSeparable
      (adjoinOne (IntermediateField.adjoin k (S₁ : Set (HahnSeries ℝ κ))) T) b := by
    refine isSeparable_of_minpoly_coeff_mem hbs fun n => ?_
    by_cases hn : n < (minpoly (adjoinOne E T) b).natDegree + 1
    · exact hS₁ n (Finset.mem_range.2 hn)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact IntermediateField.zero_mem _
  obtain ⟨ρ, hρ, hρb⟩ := exists_pos_le_absVal_sub_of_isRoot
    (Polynomial.map_ne_zero (f := algebraMap _ (HahnSeries ℝ κ)) (minpoly.ne_zero hb₁.isIntegral)) b
  obtain ⟨c, hcE, hc⟩ := hbc ρ hρ
  obtain ⟨S₂, hS₂E, hS₂⟩ := exists_finset_mem_adjoinOne hcE
  refine ⟨S₁ ∪ S₂, by rw [Finset.coe_union]; exact Set.union_subset hS₁E hS₂E, ?_⟩
  have hle := le_henselizationIn
    (adjoinOne (IntermediateField.adjoin k ((S₁ ∪ S₂ : Finset _) : Set (HahnSeries ℝ κ))) T)
  refine mem_of_absVal_sub_lt (isHenselianIn_henselizationIn _)
    ((adjoinOne_adjoin_mono Finset.subset_union_left T).trans hle)
    (hle (adjoinOne_adjoin_mono Finset.subset_union_right T hS₂)) hb₁ fun α' hα' hne => ?_
  rw [Valuation.map_sub_swap]
  refine hc.trans_le (hρb α' ?_ hne)
  show eval α' _ = 0
  rw [eval_map, ← aeval_def]
  exact hα'

/-- **Step 3 of the proof of Lemma 17.2.1**: let `Ω` be algebraically closed, let `M ⊆ F ⊆ H` be subfields of `Ω`, let `M^s` be the separable closure of `M` in `Ω`, and assume `M^s ∩ H ⊆ F`. Then an element of `H` that lies in `F(M^s)` lies in `F`. -/
theorem mem_of_mem_adjoin_separableClosure {M F H : IntermediateField k (HahnSeries ℝ κ)}
    (hMF : M ≤ F) (hFH : F ≤ H) (hMH : M ≤ H)
    (hE : (separableClosure M (HahnSeries ℝ κ)).restrictScalars k ⊓ H ≤ F)
    {a : HahnSeries ℝ κ} (haH : a ∈ H)
    (ha : a ∈ IntermediateField.adjoin F
      (((separableClosure M (HahnSeries ℝ κ)).restrictScalars k : IntermediateField k _) :
        Set (HahnSeries ℝ κ))) : a ∈ F := by
  obtain ⟨U, hUMs, haU⟩ := IntermediateField.exists_finset_of_mem_adjoin ha
  have hUsep : ∀ x ∈ (U : Set (HahnSeries ℝ κ)), IsSeparable M x := fun x hx => hUMs hx
  have : FiniteDimensional M (IntermediateField.adjoin M (U : Set (HahnSeries ℝ κ))) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hUsep x hx).isIntegral
  have : Algebra.IsSeparable M (IntermediateField.adjoin M (U : Set (HahnSeries ℝ κ))) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable M _).2 hUsep
  obtain ⟨α, hα⟩ := Field.exists_primitive_element M
    (IntermediateField.adjoin M (U : Set (HahnSeries ℝ κ)))
  have hN := congrArg IntermediateField.lift hα
  rw [IntermediateField.lift_top, IntermediateField.lift_adjoin_simple] at hN
  have hγ : IsSeparable M (α : HahnSeries ℝ κ) :=
    (IntermediateField.adjoin_le_iff.2 (fun x hx => hUMs hx) :
      IntermediateField.adjoin M (U : Set (HahnSeries ℝ κ)) ≤
        separableClosure M (HahnSeries ℝ κ)) α.2
  have hU : (U : Set (HahnSeries ℝ κ)) ⊆ IntermediateField.adjoin F {(α : HahnSeries ℝ κ)} := by
    intro u hu
    have h1 : u ∈ adjoinOne M α := by
      rw [adjoinOne_eq_adjoin_restrictScalars, IntermediateField.mem_restrictScalars, hN]
      exact IntermediateField.subset_adjoin M _ hu
    have h2 := adjoinOne_le_adjoinOne_of_le hMF _ h1
    rwa [adjoinOne_eq_adjoin_restrictScalars] at h2
  have hcoeff : ∀ n, ((minpoly H (α : HahnSeries ℝ κ)).coeff n : HahnSeries ℝ κ) ∈ F := fun n =>
    hE (IntermediateField.mem_inf.2
      ⟨coeff_minpoly_mem_separableClosure hMH hγ n, ((minpoly H _).coeff n).2⟩)
  exact mem_of_mem_adjoin_simple hFH
    (isAlgebraic_of_le hMF hγ.isIntegral.isAlgebraic).isIntegral
    (natDegree_minpoly_le_of_coeff_mem
      (isAlgebraic_of_le hMH hγ.isIntegral.isAlgebraic).isIntegral hcoeff)
    haH (IntermediateField.adjoin_le_iff.2 hU haU)

/-- **Steps 1 to 4 of the proof of Lemma 17.2.1**: let `Ω` be algebraically closed, let `M^s` be the separable closure of `M` in `Ω`, and assume `M ⊆ K^h`, `T ∈ K^h` and `K ⊆ (M^s(T))^h`. Then `((M^s ∩ K^h)(T))^h = K^h`. -/
theorem henselizationIn_adjoinOne_inf_eq {K M : IntermediateField k (HahnSeries ℝ κ)}
    {T : HahnSeries ℝ κ} (hMK : M ≤ henselizationIn K) (hT : T ∈ henselizationIn K)
    (hKs : K ≤ henselizationIn
      (adjoinOne ((separableClosure M (HahnSeries ℝ κ)).restrictScalars k) T)) :
    henselizationIn (adjoinOne
      ((separableClosure M (HahnSeries ℝ κ)).restrictScalars k ⊓ henselizationIn K) T) =
        henselizationIn K := by
  set Ms := (separableClosure M (HahnSeries ℝ κ)).restrictScalars k
  set F := henselizationIn (adjoinOne (Ms ⊓ henselizationIn K) T)
  -- Step 1: `F ⊆ H` and `M ⊆ F`.
  have hFH : F ≤ henselizationIn K := henselizationIn_le_of_isHenselianIn
    (isHenselianIn_henselizationIn K) (adjoinOne_le inf_le_right hT)
  have hMF : M ≤ F := (le_inf (le_separableClosure_restrictScalars M) hMK).trans
    ((le_adjoinOne _ T).trans (le_henselizationIn _))
  have hTF : T ∈ F := le_henselizationIn _ mem_adjoinOne_self
  -- Step 2: `K ⊆ F(M^s)`.
  have hFR : F ≤ (IntermediateField.adjoin F (Ms : Set (HahnSeries ℝ κ))).restrictScalars k :=
    fun x hx => (IntermediateField.adjoin F (Ms : Set (HahnSeries ℝ κ))).algebraMap_mem ⟨x, hx⟩
  have hR : IsHenselianIn absVal
      ((IntermediateField.adjoin F (Ms : Set (HahnSeries ℝ κ))).restrictScalars k) := by
    refine isHenselianIn_of_isAlgebraic (isHenselianIn_henselizationIn _) hFR fun x hx => ?_
    have : Algebra.IsAlgebraic F (IntermediateField.adjoin F (Ms : Set (HahnSeries ℝ κ))) :=
      IntermediateField.isAlgebraic_adjoin fun y hy =>
        (isAlgebraic_of_le hMF (IsSeparable.isIntegral hy).isAlgebraic).isIntegral
    exact (isAlgebraic_algHom_iff (IntermediateField.adjoin F (Ms : Set (HahnSeries ℝ κ))).val
      Subtype.val_injective).2 (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ :
        IntermediateField.adjoin F (Ms : Set (HahnSeries ℝ κ))))
  have hKR := hKs.trans (henselizationIn_le_of_isHenselianIn hR
    (adjoinOne_le (fun x hx => IntermediateField.subset_adjoin F _ hx) (hFR hTF)))
  -- Step 3: `K ⊆ F`.
  have hKF : K ≤ F := fun a ha => mem_of_mem_adjoin_separableClosure hMF hFH hMK
    (fun x hx => le_henselizationIn _ (le_adjoinOne _ T hx)) (le_henselizationIn K ha)
    ((IntermediateField.mem_restrictScalars k).1 (hKR ha))
  -- Step 4: `K^h = F`.
  exact le_antisymm hFH (henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn _) hKF)

/-- **Lemma 17.2.1** (separable descent of henselizations): let `Ω` be algebraically closed, let `K` and `M` be subfields of `Ω` finitely generated over `k`, let `M^s` be the separable closure of `M` in `Ω`, and let `T ∈ Ω`. Assume `M ⊆ K^h`, `T ∈ K^h` and `K ⊆ (M^s(T))^h`. Then there is a field `l`, finitely generated over `k`, with `M ⊆ l ⊆ M^s ∩ K^h` and `(l(T))^h = K^h`. -/
theorem exists_separableDescent {K M : IntermediateField k (HahnSeries ℝ κ)}
    {T : HahnSeries ℝ κ} (hK : K.FG) (hM : M.FG) (hMK : M ≤ henselizationIn K)
    (hT : T ∈ henselizationIn K)
    (hKs : K ≤ henselizationIn
      (adjoinOne ((separableClosure M (HahnSeries ℝ κ)).restrictScalars k) T)) :
    ∃ l : IntermediateField k (HahnSeries ℝ κ), l.FG ∧ M ≤ l ∧
      l ≤ (separableClosure M (HahnSeries ℝ κ)).restrictScalars k ⊓ henselizationIn K ∧
      henselizationIn (adjoinOne l T) = henselizationIn K := by
  have hE := henselizationIn_adjoinOne_inf_eq hMK hT hKs
  obtain ⟨G, hG⟩ := hK
  obtain ⟨S, hSE, hS⟩ := exists_finset_forall_of_mono
    (E := (((separableClosure M (HahnSeries ℝ κ)).restrictScalars k ⊓ henselizationIn K :
      IntermediateField k (HahnSeries ℝ κ)) : Set (HahnSeries ℝ κ)))
    (P := fun S b => b ∈ henselizationIn
      (adjoinOne (IntermediateField.adjoin k (S : Set (HahnSeries ℝ κ))) T))
    (fun _ _ _ h hb => henselizationIn_mono (adjoinOne_adjoin_mono h T) hb) G
    (fun b hb => exists_finset_mem_henselizationIn (by
      rw [hE, ← hG]
      exact le_henselizationIn _ (IntermediateField.subset_adjoin k _ (Finset.mem_coe.2 hb))))
  have hl : M ⊔ IntermediateField.adjoin k (S : Set (HahnSeries ℝ κ)) ≤
      (separableClosure M (HahnSeries ℝ κ)).restrictScalars k ⊓ henselizationIn K :=
    sup_le (le_inf (le_separableClosure_restrictScalars M) hMK)
      (IntermediateField.adjoin_le_iff.2 hSE)
  refine ⟨_, IntermediateField.fg_sup hM (IntermediateField.fg_adjoin_finset S), le_sup_left, hl,
    le_antisymm (henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn K)
      (adjoinOne_le (hl.trans inf_le_right) hT)) ?_⟩
  refine henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn _) ?_
  rw [← hG]
  exact IntermediateField.adjoin_le_iff.2 fun b hb => henselizationIn_mono
    (adjoinOne_le_adjoinOne_of_le le_sup_right T) (hS b (Finset.mem_coe.1 hb))

end Singularity.Monomialization
