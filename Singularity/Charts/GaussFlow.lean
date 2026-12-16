/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussTower
import Singularity.Charts.Large
import Singularity.Charts.Stable
import Singularity.Monomialization.Chart.GaussInvariants
import Singularity.Monomialization.Induction.Relative

/-!
# Generic flows and stability

Lemma 21.1.7 of Volume 10 relates Gauss tuples, generic flows and stability. Part (a) is in `Singularity.Charts.GaussTower`. This file proves part (b), which extends generic flows over `F(b)` for a Gauss tuple `b`, part (c), which builds torus flows, and part (d), a criterion for stability on generators.

Lemma 21.1.7(b): let `Ω` be large over `k`, `F` a subfield with `trdeg_k F ≤ ℵ₀`, `a` a Gauss tuple of radius `1` over `F`, `g` a generic flow over `(F, a)`, `b` a Gauss tuple of positive radii over `F(a)` and `ε_i ∈ F(a)^h` with `|ε_i| = 1`. Then `a` is a Gauss tuple of radius `1` over `F(b)`, and some generic flow `g'` over `(F(b), a)` agrees with `g` on `F(a)^h` and has `g'(b_i) = ε_i b_i` (`Charts.IsGenericFlow.exists_extend`).

Lemma 21.1.7(c): torus flows `T_i ↦ T_i (1 + a_l)` over `K₀` for a Gauss tuple `T` over `K₀` (`Charts.exists_isTorusFlow_of_isGaussTuple`), extensions of generic flows that fix a Gauss tuple `u` (`Charts.IsGenericFlow.exists_extend_fixing`), and torus flows `u_b ↦ u_b (1 + a_l)` (`Charts.exists_isTorusFlow`).

Lemma 21.1.7(d): let `C` be a chart whose ring `R` is the localization of a subring `D ⊆ R` at `D ∩ 𝔪_R`, and let `g` be an isometric automorphism of `Ω` that fixes every `a_i`, with `g(D) ⊆ H(C, a)` and `g⁻¹(D) ⊆ H(C, a)`. Then `g(H(C, a)) = H(C, a)` (`Charts.image_chartHensel_eq_of_le_localRing`). For a chart with affine model `k[S]`, it is enough that `g` multiplies each `s ∈ S` by an element of `H(C, a)` of absolute value `1` that it fixes, and then `g` is stable at `C` when also `g(z_j) / z_j ∈ H(C, a)` (`Charts.isStableAt_of_model_eq_adjoin`).

Two consequences serve Lemma TR of Statement C♭. A flow that is stable at a chart `C` and multiplies a new element `v` by an element of `H(C', a)` of absolute value `1` is stable at the chart `C' = gaussChart C v` of Case 1 of Proposition 13.2.4 (`Charts.isStableAt_gaussChart`), and a Gauss tuple `u` over `F` followed by a Gauss element over `F(u)` is a Gauss tuple over `F` (`Charts.IsGaussTuple.snoc`).

## The proofs

For (b), the tower property (a) shows that `(b, a)` is a Gauss tuple over `F`, so `a` is a Gauss tuple over `F(b)` and `b` is a Gauss tuple over `E = F(a)^h`. The tuple `b'' = g⁻¹(ε b)` is again a Gauss tuple of radii `c` over `E` (`Charts.IsGaussTuple.of_comp`), so `P(b) ↦ P(b'')` is an isometric embedding of `E(b)` into `Ω`, built on the fraction field of the polynomial ring with `IsFractionRing.lift`. The field `E(b)` is algebraic over `F(a, b)`, so it has transcendence degree at most `ℵ₀` (`Charts.trdeg_adjoinTuple_le_aleph0`), and largeness extends the embedding to an isometric automorphism `τ`. Then `g' = g ∘ τ` maps `E(b)` onto itself, and `F(b)(a) ⊆ E(b) ⊆ F(b)(a)^h` gives `g'(F(b)(a)^h) = F(b)(a)^h` by Lemma 20.2.6(d). Part (c) is (b) with `ε = 1 + a_l` at one entry and `1` elsewhere, or with `ε = 1`.

For (d), for `h ∈ D` with `|h| = 1`, the element `g(h)` of the Hensel closed ring `H = H(C, a)` has absolute value `1`, so `g(h)⁻¹ ∈ H`. Hence `g(R) ⊆ H`, and `g(R[a]) ⊆ H` since `g` fixes `a`. By Lemma 20.2.6, `g(H) = Hens(g(R[a])) ⊆ H`, and the same argument for `g⁻¹` gives the other inclusion.

## The choices

The book states (b) and (c) for the generic flows of a datum. Here the class `G` of generic flows is a hypothesis: its members are isometric, and it is closed under `g ↦ g ∘ τ` for isometric automorphisms `τ` that fix `k`; for (c) it contains the identity. The classes `Charts.nearIdentityFlows` and `Charts.groundFixingFlows` of Statement C have these properties (`Charts.nearIdentityFlows_trans`, `Charts.groundFixingFlows_trans` and the `refl` lemmas). The radii of `b` are positive, as for a Gauss tuple in the book, so that `b` is algebraically independent. The first assertion of (c) is stated for any subfield `F` in `Charts.exists_isTorusFlow` and as in the book in `Charts.exists_isTorusFlow_of_isGaussTuple`.

For (d), the book asks that `C` is a monomial chart and that `a` is a Gauss tuple of radius `1` over `L`. The proof uses neither, so they are not hypotheses here. That `R` is the localization of `D` is stated as `R ⊆ R_D`, the local ring of `D` at its centre (`Charts.localRing`), which is all the proof uses.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {C : Chart k κ} {D : Subalgebra k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- One inclusion of Lemma 21.1.7(d): if `R ⊆ R_D` and the isometric automorphism `g` fixes every `a_i` and maps `D` into `H(C, a)`, then `g(H(C, a)) ⊆ H(C, a)`. -/
theorem image_chartHensel_subset_of_le_localRing (hD : C.ring ≤ localRing D) (hg : IsIsometric g)
    (ha : ∀ i, g (a i) = a i) (hgD : ∀ x ∈ D, g x ∈ chartHensel C a) :
    g '' chartHensel C a ⊆ chartHensel C a := by
  have hH := isHenselClosed_hensClosure
    (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))
  have hcl : Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a) ≤
      (hensClosure (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))).map
        (g.symm : HahnSeries ℝ κ →+* HahnSeries ℝ κ) := by
    refine Subring.closure_le.2 fun f hf => ?_
    rw [SetLike.mem_coe, Subring.mem_map_equiv, RingEquiv.symm_symm]
    rcases hf with hf | ⟨i, rfl⟩
    · exact map_mem_of_mem_localRing hg hH hgD (hD hf)
    · rw [ha i]
      exact le_hensClosure _ (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
  have hle := hensClosure_le hcl (hH.map hg.symm)
  rintro _ ⟨x, hx, rfl⟩
  have := hle hx
  rwa [Subring.mem_map_equiv, RingEquiv.symm_symm] at this

/-- **Lemma 21.1.7(d)** (Volume 10). Let `C` be a chart whose ring `R` is contained in the local ring `R_D` of a subring `D` at its centre, and let `g` be an isometric automorphism of `Ω` that fixes every `a_i`, with `g(D) ⊆ H(C, a)` and `g⁻¹(D) ⊆ H(C, a)`. Then `g(H(C, a)) = H(C, a)`. -/
theorem image_chartHensel_eq_of_le_localRing (hD : C.ring ≤ localRing D) (hg : IsIsometric g)
    (ha : ∀ i, g (a i) = a i) (hgD : ∀ x ∈ D, g x ∈ chartHensel C a)
    (hgD' : ∀ x ∈ D, g.symm x ∈ chartHensel C a) :
    g '' chartHensel C a = chartHensel C a := by
  refine subset_antisymm (image_chartHensel_subset_of_le_localRing hD hg ha hgD) fun x hx => ?_
  refine ⟨g.symm x, image_chartHensel_subset_of_le_localRing hD hg.symm
    (fun i => (RingEquiv.symm_apply_eq g).2 (ha i).symm) hgD' ⟨x, hx, rfl⟩, g.apply_symm_apply x⟩

/-- Lemma 21.1.7(d) for a chart whose affine model is `k[S]`, with `D = k[S]`. Let `g` be an isometric automorphism of `Ω` that fixes `k` and every `a_i`, and let each `s ∈ S` have `g(s) = s ε` for some `ε ∈ H(C, a)` with `|ε| = 1` and `g(ε) = ε`. If also `g(z_j) / z_j ∈ H(C, a)` for every monomial coordinate, then `g` is stable at `C`: `g⁻¹(s) = s ε⁻¹` with `ε⁻¹ ∈ H(C, a)`, so `g` and `g⁻¹` map `k[S]` into `H(C, a)`. -/
theorem isStableAt_of_model_eq_adjoin {S : Set (HahnSeries ℝ κ)}
    (hC : C.model = Algebra.adjoin k S) (hg : IsIsometric g) (hk : FixesGround k g)
    (ha : ∀ i, g (a i) = a i)
    (hS : ∀ s ∈ S, ∃ ε ∈ chartHensel C a, absVal ε = 1 ∧ g ε = ε ∧ g s = s * ε)
    (hz : ∀ j, g (C.z j) / C.z j ∈ chartHensel C a) : IsStableAt C a g := by
  set H := hensClosure (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))
  have hHc : IsHenselClosed H := isHenselClosed_hensClosure _
  have hH : ∀ f ∈ C.ring, f ∈ H := fun f hf =>
    le_hensClosure _ (Subring.subset_closure (Or.inl hf))
  have hmap : ∀ h : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, FixesGround k h →
      (∀ s ∈ S, ∃ η ∈ H, h s = s * η) → ∀ f ∈ C.model, h f ∈ chartHensel C a := by
    intro h hk hη f hf
    rw [hC] at hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨η, hηH, hfη⟩ := hη f hf
      rw [hfη]
      refine H.mul_mem (hH _ (Monomialization.mem_localRing_of_mem ?_)) hηH
      rw [hC]
      exact Algebra.subset_adjoin hf
    | algebraMap c =>
      rw [hk c]
      exact hH _ (Subalgebra.algebraMap_mem _ c)
    | add f f' _ _ hf hf' =>
      rw [map_add]
      exact H.add_mem hf hf'
    | mul f f' _ _ hf hf' =>
      rw [map_mul]
      exact H.mul_mem hf hf'
  refine ⟨image_chartHensel_eq_of_le_localRing le_rfl hg ha (hmap g hk fun s hs => ?_)
    (hmap g.symm hk.symm fun s hs => ?_), hz⟩
  · obtain ⟨ε, hε, -, -, hgs⟩ := hS s hs
    exact ⟨ε, hε, hgs⟩
  · obtain ⟨ε, hε, hε1, hgε, hgs⟩ := hS s hs
    have hε0 : ε ≠ 0 := fun h0 => by simp [h0] at hε1
    refine ⟨ε⁻¹, hHc.1 ε hε hε1, ?_⟩
    rw [RingEquiv.symm_apply_eq, map_mul, map_inv₀, hgs, hgε, mul_inv_cancel_right₀ hε0]

section GaussChart

open NNReal Monomialization

/-- An automorphism `h` of `Ω` maps the model `B[z']` of `C.refine z' w'` into a subring `H` when it maps the model `B` of `C` into `H` and each `z'_j` is a non-zero element of `H` with `h(z'_j) / z'_j ∈ H`. -/
theorem map_mem_of_mem_refine_model {z' : Fin C.r → HahnSeries ℝ κ}
    {w' : Fin C.s → HahnSeries ℝ κ} {h : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    {H : Subring (HahnSeries ℝ κ)} (hC : ∀ x ∈ C.model, h x ∈ H) (hz : ∀ j, z' j ∈ H)
    (hz0 : ∀ j, z' j ≠ 0) (hq : ∀ j, h (z' j) / z' j ∈ H) {x : HahnSeries ℝ κ}
    (hx : x ∈ (C.refine z' w').model) : h x ∈ H := by
  change x ∈ Algebra.adjoin k _ at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · exact hC x hx
    · rw [← div_mul_cancel₀ (h (z' j)) (hz0 j)]
      exact H.mul_mem (hq j) (hz j)
  | algebraMap c => exact hC _ (Subalgebra.algebraMap_mem _ c)
  | add x y _ _ hx hy => rw [map_add]; exact H.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact H.mul_mem hx hy

/-- **Stability at the chart of Case 1 of Proposition 13.2.4.** Let `g` be an isometric automorphism of `Ω` that fixes every `a_i` and is stable at the chart `C` with `z_i ≠ 0`, and let `v ≠ 0`. If `g(v) / v` and `g⁻¹(v) / v` lie in `H(C', a)` for the chart `C' = gaussChart C v = (R'; z, v; y; w)`, whose ring `R'` is the local ring of `R[v]`, then `g` is stable at `C'`. By Lemma 21.1.7(d) it suffices that `g` and `g⁻¹` map the model `B[z, v]` of `C'` into `H(C', a)`, which holds since they map `B` into `H(C, a) ⊆ H(C', a)`. -/
theorem isStableAt_gaussChart {v : HahnSeries ℝ κ} (h : IsStableAt C a g) (hg : IsIsometric g)
    (ha : ∀ i, g (a i) = a i) (hz : ∀ i, C.z i ≠ 0) (hv : v ≠ 0)
    (hgv : g v / v ∈ chartHensel (gaussChart C v) a)
    (hgv' : g.symm v / v ∈ chartHensel (gaussChart C v) a) :
    IsStableAt (gaussChart C v) a g := by
  set H := hensClosure (Subring.closure
    (((gaussChart C v).ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))
  have hsub : chartHensel C a ⊆ H := hensClosure_mono (Subring.closure_mono
    (Set.union_subset_union_left _ ring_le_gaussChart))
  have hz' : ∀ j, (snocChart C v).z j ≠ 0 := gaussChart_z_ne_zero hz hv
  have hzH : ∀ j, (snocChart C v).z j ∈ H := fun j => le_hensClosure _
    (Subring.subset_closure (Or.inl (mem_localRing_of_mem (z_mem_refine_model j))))
  have hq : ∀ f : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsStableAt C a f → f v / v ∈ H →
      ∀ j, f ((snocChart C v).z j) / (snocChart C v).z j ∈ H := by
    intro f hf hfv j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [snocChart_z_last]
      exact hfv
    · rw [snocChart_z_castSucc]
      exact hsub (hf.2 i)
  have hmodel : ∀ f : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsStableAt C a f → f v / v ∈ H →
      ∀ x ∈ (gaussChart C v).model, f x ∈ H := by
    intro f hf hfv x hx
    refine map_mem_of_mem_refine_model (fun y hy => hsub ?_) hzH hz' (hq f hf hfv) hx
    rw [← hf.1]
    exact Set.mem_image_of_mem _
      (le_hensClosure _ (Subring.subset_closure (Or.inl (mem_localRing_of_mem hy))))
  exact ⟨image_chartHensel_eq_of_le_localRing le_rfl hg ha (hmodel g h hgv)
    (hmodel g.symm (h.symm hg) hgv'), hq g h hgv⟩

end GaussChart

section Snoc

open NNReal

/-- Adjoining two tuples one after the other: `L(x)(y) = L(x, y)`. -/
theorem adjoinTuple_adjoinTuple (L : IntermediateField k (HahnSeries ℝ κ)) {ι ι' : Type*}
    (x : ι → HahnSeries ℝ κ) (y : ι' → HahnSeries ℝ κ) :
    adjoinTuple (adjoinTuple L x) y = adjoinTuple L (Sum.elim x y) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 (Set.union_subset
    (IntermediateField.adjoin_le_iff.2 (Set.union_subset (le_adjoinTuple L _)
      (Set.range_subset_iff.2 fun i => mem_adjoinTuple L (Sum.elim x y) (Sum.inl i))))
    (Set.range_subset_iff.2 fun j => mem_adjoinTuple L (Sum.elim x y) (Sum.inr j))))
    (IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun f hf => le_adjoinTuple _ y (le_adjoinTuple L x hf)) ?_))
  rintro _ ⟨i | j, rfl⟩
  · exact le_adjoinTuple _ y (mem_adjoinTuple L x i)
  · exact mem_adjoinTuple _ y j

/-- The field `L(x)` only depends on the set of entries of `x`. -/
theorem adjoinTuple_congr_range {L : IntermediateField k (HahnSeries ℝ κ)} {ι ι' : Type*}
    {x : ι → HahnSeries ℝ κ} {y : ι' → HahnSeries ℝ κ} (h : Set.range x = Set.range y) :
    adjoinTuple L x = adjoinTuple L y := by
  rw [adjoinTuple, adjoinTuple, h]

/-- The entries of `Fin.snoc u v` are those of `u` and `v`. -/
theorem range_snoc_eq_range_sumElim {α : Type*} {d : ℕ} (u : Fin d → α) (v : α) :
    Set.range (Fin.snoc (α := fun _ => α) u v) = Set.range (Sum.elim u fun _ : Unit => v) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact ⟨Sum.inr (), by simp⟩
    | cast j => exact ⟨Sum.inl j, by simp⟩
  · rintro ⟨j | j, rfl⟩
    · exact ⟨j.castSucc, by simp⟩
    · exact ⟨Fin.last d, by simp⟩

/-- Adjoining `Fin.snoc u v` is adjoining `u`, then `v`. -/
theorem adjoinTuple_snoc (L : IntermediateField k (HahnSeries ℝ κ)) {d : ℕ}
    (u : Fin d → HahnSeries ℝ κ) (v : HahnSeries ℝ κ) :
    adjoinTuple L (Fin.snoc (α := fun _ => HahnSeries ℝ κ) u v) =
      adjoinTuple (adjoinTuple L u) fun _ : Unit => v := by
  rw [adjoinTuple_adjoinTuple]
  exact adjoinTuple_congr_range (range_snoc_eq_range_sumElim u v)

/-- **Gauss tuples grow by one entry** (the tower property of Lemma 21.1.7(a), with one new entry at the end). If `u` is a Gauss tuple of radii `c` over `F` and `v` is a Gauss element of radius `c'` over `F(u)`, then `(u, v)` is a Gauss tuple of radii `(c, c')` over `F`. -/
theorem IsGaussTuple.snoc {F : IntermediateField k (HahnSeries ℝ κ)} {d : ℕ}
    {u : Fin d → HahnSeries ℝ κ} {c : Fin d → ℝ≥0} {v : HahnSeries ℝ κ} {c' : ℝ≥0}
    (hu : IsGaussTuple F u c)
    (hv : IsGaussTuple (adjoinTuple F u) (fun _ : Unit => v) fun _ => c') :
    IsGaussTuple F (Fin.snoc (α := fun _ => HahnSeries ℝ κ) u v)
      (Fin.snoc (α := fun _ => ℝ≥0) c c') := by
  have hinj : Function.Injective fun i : Fin (d + 1) =>
      (Fin.lastCases (Sum.inr ()) Sum.inl i : Fin d ⊕ Unit) := by
    intro i j hij
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp_all
  have h := (hu.sumElim hv).comp hinj
  convert h using 1 <;> funext i <;> induction i using Fin.lastCases <;> simp

end Snoc

section Extension

open NNReal Monomialization

variable {F E : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*}

/-- If a ring automorphism `g` of `Ω` maps `F` into `E`, then `g(P(x)) = P^g(g(x))` for every polynomial `P` over `F`, where `P^g` applies `g` to the coefficients. -/
theorem map_aeval_of_mapsTo (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (hgF : ∀ f ∈ F, g f ∈ E)
    (x : ι → HahnSeries ℝ κ) (P : MvPolynomial ι F) :
    g (MvPolynomial.aeval x P) = MvPolynomial.aeval (g ∘ x)
      (P.map (((g : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp (algebraMap F (HahnSeries ℝ κ))).codRestrict
        E fun f => hgF f f.2)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  exact MvPolynomial.hom_eval₂ P _ (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ) x

/-- If an isometric automorphism `g` of `Ω` maps `F` into `E` and `g(y)` is a Gauss tuple of radii `c` over `E`, then `y` is a Gauss tuple of radii `c` over `F`. -/
theorem IsGaussTuple.of_comp {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g)
    (hgF : ∀ f ∈ F, g f ∈ E) {y : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0}
    (h : IsGaussTuple E (g ∘ y) c) : IsGaussTuple F y c := by
  classical
  intro P
  rw [← hg (MvPolynomial.aeval y P), map_aeval_of_mapsTo g hgF y P, h,
    MvPolynomial.support_map_of_injective _ (RingHom.injective _)]
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_map]
  exact congrArg (· * _) (hg (P.coeff d : HahnSeries ℝ κ))

/-- A Gauss tuple with positive radii is algebraically independent: `P(x) ≠ 0` for every polynomial `P ≠ 0`. -/
theorem IsGaussTuple.aeval_ne_zero {x : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (h : IsGaussTuple F x c)
    (hc : ∀ i, 0 < c i) {P : MvPolynomial ι F} (hP : P ≠ 0) : MvPolynomial.aeval x P ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hP
  intro h0
  have hle := (Finset.le_sup (f := fun d => absVal (P.coeff d : HahnSeries ℝ κ) *
    d.prod fun i e => c i ^ e) (MvPolynomial.mem_support_iff.2 hd)).trans_eq (h P).symm
  rw [h0, map_zero, nonpos_iff_eq_zero, mul_eq_zero] at hle
  rcases hle with h1 | h1
  · exact hd (by exact_mod_cast (Valuation.zero_iff _).1 h1)
  · exact (Finsupp.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hc i).ne') h1

/-- `trdeg_k F(x) ≤ ℵ₀` if `trdeg_k F ≤ ℵ₀` and the tuple `x` is finite. -/
theorem trdeg_adjoinTuple_le_aleph0 (hF : Algebra.trdeg k F ≤ Cardinal.aleph0) [Finite ι]
    (x : ι → HahnSeries ℝ κ) : Algebra.trdeg k (adjoinTuple F x) ≤ Cardinal.aleph0 := by
  induction ι using Finite.induction_empty_option generalizing F with
  | @of_equiv ι₁ ι₂ e ih =>
    have h := ih hF (x ∘ e)
    rwa [show adjoinTuple F (x ∘ e) = adjoinTuple F x by
      simp only [adjoinTuple, e.surjective.range_comp]] at h
  | h_empty => rwa [adjoinTuple_of_isEmpty]
  | @h_option ι _ ih =>
    have h := ih hF (x ∘ some)
    rw [adjoinTuple_option]
    by_cases hx : IsAlgebraic (adjoinTuple F (x ∘ some)) (x none)
    · rwa [trdeg_adjoinOne_of_isAlgebraic hx]
    · rw [trdeg_adjoinOne_of_transcendental hx]
      exact Cardinal.add_le_aleph0.2 ⟨h, Cardinal.one_le_aleph0⟩

/-- If `F ⊆ F'`, then `F^h ⊆ F'^h`. -/
theorem henselizationField_mono (h : F ≤ E) : henselizationField F ≤ henselizationField E := by
  intro x hx
  rw [mem_henselizationField] at hx ⊢
  let _ : Algebra F E := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower F E (HahnSeries ℝ κ) := .of_algebraMap_eq fun _ => rfl
  exact ⟨hx.1.tower_top E, limitClosure_mono h hx.2⟩

/-- The class `Charts.nearIdentityFlows` contains the identity. -/
theorem nearIdentityFlows_refl : nearIdentityFlows k κ (RingEquiv.refl (HahnSeries ℝ κ)) := by
  show IsIsometric _ ∧ IsNearIdentityOn k _
  exact ⟨fun _ => rfl, 0, zero_lt_one, fun c => by simp⟩

/-- The class `Charts.nearIdentityFlows` is closed under `g ↦ g ∘ τ` for isometric automorphisms `τ` of `Ω` that fix `k`. -/
theorem nearIdentityFlows_trans {g τ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hg : nearIdentityFlows k κ g) (hτ : IsIsometric τ) (hτk : FixesGround k τ) :
    nearIdentityFlows k κ (τ.trans g) := by
  obtain ⟨hgi, ϑ, hϑ, h⟩ := hg
  show IsIsometric _ ∧ IsNearIdentityOn k _
  exact ⟨fun f => (hgi _).trans (hτ f), ϑ, hϑ, fun c => by rw [RingEquiv.trans_apply, hτk c]; exact h c⟩

/-- The class `Charts.groundFixingFlows` contains the identity. -/
theorem groundFixingFlows_refl : groundFixingFlows k κ (RingEquiv.refl (HahnSeries ℝ κ)) := by
  show IsIsometric _ ∧ FixesGround k _
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The class `Charts.groundFixingFlows` is closed under `g ↦ g ∘ τ` for isometric automorphisms `τ` of `Ω` that fix `k`. -/
theorem groundFixingFlows_trans {g τ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hg : groundFixingFlows k κ g) (hτ : IsIsometric τ) (hτk : FixesGround k τ) :
    groundFixingFlows k κ (τ.trans g) := by
  obtain ⟨hgi, hgk⟩ := hg
  show IsIsometric _ ∧ FixesGround k _
  exact ⟨fun f => (hgi _).trans (hτ f), fun c => by rw [RingEquiv.trans_apply, hτk c, hgk c]⟩

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}

/-- **Lemma 21.1.7(b)** (Volume 10). Let `Ω` be large over `k`, `F` a subfield with `trdeg_k F ≤ ℵ₀`, `a` a Gauss tuple of radius `1` over `F` and `g` a generic flow over `(F, a)`, for a class of isometric automorphisms closed under composition on the right with isometric automorphisms that fix `k`. Let `b` be a finite Gauss tuple of positive radii `c` over `F(a)`, and `ε_i ∈ F(a)^h` with `|ε_i| = 1`. Then `a` is a Gauss tuple of radius `1` over `F(b)`, and there is a generic flow `g'` over `(F(b), a)` that agrees with `g` on `F(a)^h` and has `g'(b_i) = ε_i b_i` for every `i`. -/
theorem IsGenericFlow.exists_extend (hk : IsLarge k κ) (hF : Algebra.trdeg k F ≤ Cardinal.aleph0)
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple F a fun _ => 1)
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsGenericFlow G F a g) [Finite ι]
    {b : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hc : ∀ i, 0 < c i)
    (hb : IsGaussTuple (adjoinTuple F a) b c) {ε : ι → HahnSeries ℝ κ}
    (hε : ∀ i, ε i ∈ henselization (adjoinTuple F a)) (hε1 : ∀ i, absVal (ε i) = 1) :
    IsGaussTuple (adjoinTuple F b) a (fun _ => 1) ∧
      ∃ g', IsGenericFlow G (adjoinTuple F b) a g' ∧
        (∀ x ∈ henselization (adjoinTuple F a), g' x = g x) ∧ ∀ i, g' (b i) = ε i * b i := by
  classical
  have hab := ha.sumElim hb
  refine ⟨?_, ?_⟩
  · have h := hab.comp Sum.swap_leftInverse.injective
    rw [Sum.elim_swap, Sum.elim_swap] at h
    exact h.of_sumElim
  set A := adjoinTuple F a
  set H := henselizationField A with hH
  have hgiso := hGiso g hg.1
  have hmemH : ∀ x, x ∈ H ↔ x ∈ henselization A := fun x => by
    rw [← SetLike.mem_coe, hH, coe_henselizationField]
  have hgH : g '' (H : Set (HahnSeries ℝ κ)) = H := by
    rw [hH, coe_henselizationField]
    exact hg.2.2
  have hgH' : ∀ x ∈ H, g x ∈ H := fun x hx => by
    rw [← SetLike.mem_coe, ← hgH]
    exact ⟨x, hx, rfl⟩
  have hgH'' : ∀ x ∈ H, g.symm x ∈ H := fun x hx => by
    rw [← SetLike.mem_coe, ← image_symm_eq_of_image_eq hgH]
    exact ⟨x, hx, rfl⟩
  have hεH : ∀ i, ε i ∈ H := fun i => (hmemH _).2 (hε i)
  have hε0 : ∀ i, ε i ≠ 0 := fun i h0 => by
    have := hε1 i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  -- `b` and `b'' = g⁻¹(ε b)` are Gauss tuples of radii `c` over `F(a)^h`
  have hbH : IsGaussTuple H b c := hab.of_sumElim_henselization
  set b'' : ι → HahnSeries ℝ κ := fun i => g.symm (ε i * b i) with hb''
  have hGb'' : IsGaussTuple H b'' c := by
    refine IsGaussTuple.of_comp hgiso hgH' ?_
    have h := hbH.mul_add (ε := fun i => ⟨ε i, hεH i⟩) (e := 0) hε1 fun i => by simp
    simpa [hb'', Function.comp_def] using h
  -- the field `K = F(a)^h(b)` and the isometric embedding `σ : K → Ω` with `σ(b) = b''`
  set K := adjoinTuple H b with hK
  have hHK : H ≤ K := le_adjoinTuple H b
  have hbK : ∀ i, b i ∈ K := mem_adjoinTuple H b
  let φ : MvPolynomial ι H →+* K :=
    (MvPolynomial.aeval b : MvPolynomial ι H →ₐ[H] HahnSeries ℝ κ).toRingHom.codRestrict K
      (aeval_mem_of_le hHK hbK)
  let _ : Algebra (MvPolynomial ι H) K := φ.toAlgebra
  have hφ : ∀ P, (algebraMap (MvPolynomial ι H) K P : HahnSeries ℝ κ) = MvPolynomial.aeval b P :=
    fun _ => rfl
  have hdiv : ∀ z : K, ∃ P Q : MvPolynomial ι H,
      z = algebraMap (MvPolynomial ι H) K P / algebraMap (MvPolynomial ι H) K Q := fun z => by
    obtain ⟨P, Q, -, hz⟩ := exists_eq_div_of_mem_adjoinTuple z.2
    exact ⟨P, Q, Subtype.ext (by rw [IntermediateField.coe_div, hφ, hφ, hz])⟩
  have : FaithfulSMul (MvPolynomial ι H) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 <| (injective_iff_map_eq_zero _).2 fun P hP =>
      by_contra fun h => hbH.aeval_ne_zero hc h (by rw [← hφ, hP]; rfl)
  have : IsFractionRing (MvPolynomial ι H) K := IsFractionRing.of_field _ _ hdiv
  have hinj : Function.Injective
      (MvPolynomial.aeval b'' : MvPolynomial ι H →ₐ[H] HahnSeries ℝ κ).toRingHom :=
    (injective_iff_map_eq_zero _).2 fun P hP => by_contra fun h => hGb''.aeval_ne_zero hc h hP
  have hσ : ∀ P, IsFractionRing.lift hinj (algebraMap (MvPolynomial ι H) K P) =
      MvPolynomial.aeval b'' P := IsFractionRing.lift_algebraMap hinj
  have hσiso : IsIsometricEmbedding (IsFractionRing.lift hinj) := fun z => by
    obtain ⟨P, Q, rfl⟩ := hdiv z
    rw [map_div₀, hσ, hσ, IntermediateField.coe_div, hφ, hφ, map_div₀, map_div₀, hGb'' P, hGb'' Q,
      hbH P, hbH Q]
  -- `K` has transcendence degree at most `ℵ₀`: it is algebraic over `F(a, b)`
  have hKtr : Algebra.trdeg k K ≤ Cardinal.aleph0 := by
    have hAab : A ≤ adjoinTuple F (Sum.elim a b) := IntermediateField.adjoin_le_iff.2
      (Set.union_subset (le_adjoinTuple F _) (Set.range_subset_iff.2 fun i =>
        mem_adjoinTuple F (Sum.elim a b) (Sum.inl i)))
    refine (trdeg_le_of_isAlgebraic (F := adjoinTuple F (Sum.elim a b)) (G := K) fun y hy =>
      isAlgebraic_of_mem_adjoin ?_ hy).trans (trdeg_adjoinTuple_le_aleph0 hF _)
    rintro t (ht | ⟨i, rfl⟩)
    · exact isAlgebraic_of_le hAab (mem_henselizationField.1 ht).1.isIntegral.isAlgebraic
    · exact isAlgebraic_algebraMap
        (⟨b i, mem_adjoinTuple F (Sum.elim a b) (Sum.inr i)⟩ : adjoinTuple F (Sum.elim a b))
  -- extend `σ` to an isometric automorphism `τ`, and put `g' = g ∘ τ`
  obtain ⟨τ, hτ, hτσ⟩ := (hk K hKtr).1 _ hσiso
  have hτH : ∀ x ∈ H, τ x = x := fun x hx => by
    have h := (hτσ (algebraMap (MvPolynomial ι H) K (MvPolynomial.C ⟨x, hx⟩))).trans (hσ _)
    rwa [hφ, MvPolynomial.aeval_C, MvPolynomial.aeval_C] at h
  have hτb : ∀ i, τ (b i) = b'' i := fun i => by
    have h := (hτσ (algebraMap (MvPolynomial ι H) K (MvPolynomial.X i))).trans (hσ _)
    rwa [hφ, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h
  have hg'H : ∀ x ∈ H, τ.trans g x = g x := fun x hx => by
    rw [RingEquiv.trans_apply, hτH x hx]
  have hg'b : ∀ i, τ.trans g (b i) = ε i * b i := fun i => by
    rw [RingEquiv.trans_apply, hτb i, hb'', g.apply_symm_apply]
  have hg'iso : IsIsometric (τ.trans g) := fun f => (hgiso _).trans (hτ f)
  -- `g'(K) = K`, as `K` is the subfield generated by `F(a)^h` and `b`
  have hKS : (K : Set (HahnSeries ℝ κ)) = Subfield.closure ((H : Set (HahnSeries ℝ κ)) ∪ Set.range b) := by
    rw [← IntermediateField.coe_toSubfield, hK, adjoinTuple, IntermediateField.adjoin_toSubfield,
      (Set.union_eq_right (s := Set.range (algebraMap k (HahnSeries ℝ κ)))).2]
    rintro _ ⟨r, rfl⟩
    exact Or.inl (IntermediateField.algebraMap_mem H r)
  have hHS : ∀ x ∈ H, x ∈ τ.trans g '' ((H : Set (HahnSeries ℝ κ)) ∪ Set.range b) := fun x hx =>
    ⟨g.symm x, Or.inl (hgH'' x hx), by rw [hg'H _ (hgH'' x hx), g.apply_symm_apply]⟩
  have hgK : τ.trans g '' (K : Set (HahnSeries ℝ κ)) = K := by
    rw [hKS, ← RingEquiv.coe_toRingHom, ← Subfield.coe_map, RingHom.map_field_closure]
    refine congrArg _ (le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_le.2 ?_))
    · rintro _ ⟨x, hx | ⟨i, rfl⟩, rfl⟩
      · rw [RingEquiv.coe_toRingHom, hg'H x hx]
        exact Subfield.subset_closure (Or.inl (hgH' x hx))
      · rw [RingEquiv.coe_toRingHom, hg'b i]
        exact mul_mem (Subfield.subset_closure (Or.inl (hεH i)))
          (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
    · rintro x (hx | ⟨i, rfl⟩)
      · exact Subfield.subset_closure (hHS x hx)
      · rw [← inv_mul_cancel_left₀ (hε0 i) (b i)]
        refine mul_mem (inv_mem (Subfield.subset_closure (hHS _ (hεH i)))) (Subfield.subset_closure ?_)
        exact ⟨b i, Or.inr ⟨i, rfl⟩, hg'b i⟩
  -- `F(b)(a) ⊆ K ⊆ F(b)(a)^h`, so `K^h = F(b)(a)^h`
  set B := adjoinTuple (adjoinTuple F b) a
  have hAB : A ≤ B := IntermediateField.adjoin_le_iff.2 (Set.union_subset
    ((le_adjoinTuple F b).trans (le_adjoinTuple _ a)) (Set.range_subset_iff.2 (mem_adjoinTuple _ a)))
  have hBK : B ≤ K := IntermediateField.adjoin_le_iff.2 (Set.union_subset
    (IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (((le_adjoinTuple F a).trans (le_henselizationField A)).trans hHK)
      (Set.range_subset_iff.2 hbK)))
    (Set.range_subset_iff.2 fun i => hHK (le_henselizationField A (mem_adjoinTuple F a i))))
  have hKB : K ≤ henselizationField B := IntermediateField.adjoin_le_iff.2 (Set.union_subset
    (henselizationField_mono hAB)
    (Set.range_subset_iff.2 fun i => le_henselizationField B
      (le_adjoinTuple _ a (mem_adjoinTuple F b i))))
  refine ⟨τ.trans g, ⟨hG g τ hg.1 hτ fun r => hτH _ (IntermediateField.algebraMap_mem H r),
    fun i => ?_, ?_⟩, fun x hx => hg'H x ((hmemH x).2 hx), hg'b⟩
  · rw [hg'H _ (le_henselizationField A (mem_adjoinTuple F a i)), hg.2.1 i]
  · rw [← henselization_eq_of_le hBK hKB]
    exact image_henselization hg'iso hgK

/-- **Lemma 21.1.7(c), a generic flow extends** (Volume 10). Under the hypotheses of `Charts.IsGenericFlow.exists_extend`, every generic flow `g` over `(F, a)` extends to a generic flow over `(F(b), a)` that agrees with `g` on `F(a)^h` and fixes every `b_i`. -/
theorem IsGenericFlow.exists_extend_fixing (hk : IsLarge k κ)
    (hF : Algebra.trdeg k F ≤ Cardinal.aleph0) (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple F a fun _ => 1)
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsGenericFlow G F a g) [Finite ι]
    {b : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hc : ∀ i, 0 < c i)
    (hb : IsGaussTuple (adjoinTuple F a) b c) :
    ∃ g', IsGenericFlow G (adjoinTuple F b) a g' ∧
      (∀ x ∈ henselization (adjoinTuple F a), g' x = g x) ∧ ∀ i, g' (b i) = b i := by
  obtain ⟨-, g', hg', hgg, hgb⟩ := hg.exists_extend hk hF hGiso hG ha hc hb (ε := 1)
    (fun _ => by rw [← coe_henselizationField]; exact le_henselizationField _ (one_mem _))
    fun _ => map_one _
  exact ⟨g', hg', hgg, fun i => by rw [hgb i, Pi.one_apply, one_mul]⟩

/-- **Lemma 21.1.7(c), torus flows** (Volume 10). Let `Ω` be large over `k`, `F` a subfield with `trdeg_k F ≤ ℵ₀`, `a` a Gauss tuple of radius `1` over `F` and `b` a Gauss tuple of positive radii over `F(a)`, for a class of isometric automorphisms that contains the identity and is closed under composition on the right with isometric automorphisms that fix `k`. Then for every `i` and `l` there is a generic flow over `(F(b), a)` that is a torus flow for `b_i` over `F` with `b_i ↦ b_i (1 + a_l)`. -/
theorem exists_isTorusFlow (hk : IsLarge k κ) (hF : Algebra.trdeg k F ≤ Cardinal.aleph0)
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    (ha : IsGaussTuple F a fun _ => 1) {j : ℕ} {b : Fin j → HahnSeries ℝ κ} {c : Fin j → ℝ≥0}
    (hc : ∀ i, 0 < c i) (hb : IsGaussTuple (adjoinTuple F a) b c) (i : Fin j) (l : Fin N) :
    ∃ g, IsGenericFlow G (adjoinTuple F b) a g ∧ IsTorusFlow F b i a g ∧
      g (b i) = b i * (1 + a l) := by
  classical
  have h1 : absVal (1 + a l) = 1 := by
    have h := (ha.mul_add (ε := 1) (e := 1) (fun _ => by simp) fun _ => by simp).absVal_eq l
    simpa [add_comm] using h
  have hA : ∀ x ∈ adjoinTuple F a, x ∈ henselization (adjoinTuple F a) := fun x hx => by
    rw [← coe_henselizationField]
    exact le_henselizationField _ hx
  have hid : IsGenericFlow G F a (RingEquiv.refl _) := ⟨hG1, fun _ => rfl, by simp⟩
  obtain ⟨-, g, hg, hgF, hgb⟩ := hid.exists_extend hk hF hGiso hG ha hc hb
    (ε := fun i' => if i' = i then 1 + a l else 1) (fun i' => by
      split_ifs
      exacts [hA _ (add_mem (one_mem _) (mem_adjoinTuple F a l)), hA _ (one_mem _)])
    fun i' => by
      split_ifs
      exacts [h1, map_one _]
  refine ⟨g, hg, ⟨fun f hf => hgF f (hA f (le_adjoinTuple F a hf)), ⟨l, ?_⟩, fun i' hi' => ?_⟩, ?_⟩
  · rw [hgb i, ite_eq_left rfl, mul_comm]
  · rw [hgb i', ite_eq_right hi', one_mul]
  · rw [hgb i, ite_eq_left rfl, mul_comm]

/-- **Lemma 21.1.7(c)** (Volume 10), as in the book. Let `Ω` be large over `k`, `K₀` a subfield with `trdeg_k K₀ ≤ ℵ₀`, `T` a Gauss tuple of positive radii over `K₀`, `K = K₀(T)` and `a` a Gauss tuple of radius `1` over `K`. Then for every `i` and `l` there is a generic flow over `(K, a)` that is a torus flow for `T_i` over `K₀` with `T_i ↦ T_i (1 + a_l)`. The other two assertions of (c) are `Charts.IsGenericFlow.exists_extend_fixing` and `Charts.exists_isTorusFlow` for `F = K` and `b = u`. -/
theorem exists_isTorusFlow_of_isGaussTuple (hk : IsLarge k κ)
    (hF : Algebra.trdeg k F ≤ Cardinal.aleph0) (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) {j : ℕ} {T : Fin j → HahnSeries ℝ κ} {c : Fin j → ℝ≥0}
    (hc : ∀ i, 0 < c i) (hT : IsGaussTuple F T c) {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    (ha : IsGaussTuple (adjoinTuple F T) a fun _ => 1) (i : Fin j) (l : Fin N) :
    ∃ g, IsGenericFlow G (adjoinTuple F T) a g ∧ IsTorusFlow F T i a g ∧
      g (T i) = T i * (1 + a l) := by
  have h := (hT.sumElim ha).comp Sum.swap_leftInverse.injective
  rw [Sum.elim_swap, Sum.elim_swap] at h
  have ha' := h.comp Sum.inl_injective
  rw [Sum.elim_comp_inl, Sum.elim_comp_inl] at ha'
  exact exists_isTorusFlow hk hF hGiso hG hG1 ha' hc h.of_sumElim i l

end Extension

end Charts

end Singularity
