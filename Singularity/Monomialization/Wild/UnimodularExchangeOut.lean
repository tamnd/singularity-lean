/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.ChartTransferOut

/-!
# The unimodular exchange of the outside case

Part of the fourth claim after Statement 16.5.6 of Volume 10 of the handbook, the charts up and
down of the outside case. Let `S` be a monomial chart of `l` with coordinates `x_1, …, x_r`, let
`u = U - c_0`, and let `e > 0` be least with `|u|^e = |x|^g`. In an adapted chart, where
`a_0` is a monomial of `S`, some `g_m` is prime to `e = p^i` (Lemma 16.5.2,
`exists_unitMonomial`), so a Bezout pair for `(g_m, e)` exists. But the exchange of the one
coordinate `x_m` by it can fail the sign conditions: the coordinates of `u` and the `x_i` along
the new variables need not be nonnegative, and `|x'| < 1` can fail. An example is `e = 2`,
`g = (1, 1, -1)`. Without the adapted hypothesis, all the `g_m` can also share a prime factor
with `e`. The exchange here is by a basis `B` of the lattice
`ℤ × ℤ^r` of exponents of the Laurent monomials `u^a x^β`, indexed by `Option (Fin r)`, with
`B none = (e, -g)`. The new variables are `w_o = (u, x)^{B o}`, so `w_none = ζ = u^e x^{-g}`,
and the matrix `A` of the exchange is `a ↦ B.repr a`: `(u, x)^a = ∏_o w_o^{(B.repr a) o}`
(`adjMonomial_basis`). When the coordinates of `u` and of the `x_i` along `w_1, …, w_r` are
nonnegative, `u` and the `x_i` are monomials in `w_1, …, w_r` with nonnegative exponents times
powers of `ζ`.

## Main definitions

* `basisCoordOut S u B`: the coordinates `w_1, …, w_r, y, W` of the exchanged field.
* `basisFieldOut S u B θ₁`: the exchanged field `l' = k(θ_1, w_1, …, w_r, y, W)`.
* `IsUnimodularExchange S u e g B`: the data of the exchange, the input O6x.

## Main results

* `adjoin_insert_basisCoordOut`: `k(ζ, w_1, …, w_r, y, W) = k(u, x, y, W)`.
* `adjoinOne_adjoinOne_basisFieldOut`: `l(U)(θ_1) = l'(ζ)(θ)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Defs

variable (S : Chart k κ) (u : HahnSeries ℝ κ)

/-- The coordinates `w_1, …, w_r, y, W` of the exchanged field of the unimodular exchange by the
basis `B`, with `w_j = (u, x)^{B j}`, indexed like those of `S`. -/
noncomputable def basisCoordOut (B : Module.Basis (Option (Fin S.r)) ℤ (ℤ × (Fin S.r → ℤ))) :
    S.Idx → HahnSeries ℝ κ :=
  Sum.elim (fun j : Fin S.r => adjMonomial S u (B (some j))) (Sum.elim S.y S.w)

/-- The exchanged field of the unimodular exchange, `l' = k(θ_1, w_1, …, w_r, y, W)`. -/
noncomputable def basisFieldOut (B : Module.Basis (Option (Fin S.r)) ℤ (ℤ × (Fin S.r → ℤ)))
    (θ₁ : HahnSeries ℝ κ) : IntermediateField k (HahnSeries ℝ κ) :=
  IntermediateField.adjoin k (insert θ₁ (Set.range (basisCoordOut S u B)))

/-- **The input O6x**, the data of a unimodular exchange at `u`: a basis `B` of `ℤ × ℤ^r` with
`B none = (e, -g)`, `|ζ| = |u^e x^{-g}| = 1`, `|w_j| < 1` for the other new variables
`w_j = (u, x)^{B j}`, and nonnegative coordinates of `u = (u, x)^{(1, 0)}` and of the
`x_i = (u, x)^{(0, e_i)}` along `w_1, …, w_r`. -/
structure IsUnimodularExchange (e : ℕ) (g : Fin S.r → ℤ)
    (B : Module.Basis (Option (Fin S.r)) ℤ (ℤ × (Fin S.r → ℤ))) : Prop where
  basis_none : B none = ((e : ℤ), -g)
  absVal_zeta : absVal (adjMonomial S u ((e : ℤ), -g)) = 1
  absVal_lt_one : ∀ j, absVal (adjMonomial S u (B (some j))) < 1
  repr_u_nonneg : ∀ j, 0 ≤ B.repr (1, 0) (some j)
  repr_z_nonneg : ∀ i j, 0 ≤ B.repr (0, Pi.single i 1) (some j)

end Defs

variable {S : Chart k κ} {u : HahnSeries ℝ κ}

/-- `(u, x)^{(1, 0)} = u`. -/
theorem adjMonomial_one_zero : adjMonomial S u (1, 0) = u := by
  rw [adjMonomial, zMonomial_zero, zpow_one, mul_one]

/-- `(u, x)^{(0, e_i)} = x_i`. -/
theorem adjMonomial_zero_single (i : Fin S.r) : adjMonomial S u (0, Pi.single i 1) = S.z i := by
  rw [adjMonomial, zpow_zero, one_mul, zMonomial, Fintype.prod_eq_single i fun j hj => by
    simp [hj]]
  simp

/-- The monomial `(u, x)^a` in the new variables: `ζ^{A_0(a)} ∏_j w_j^{A_j(a)}`. -/
theorem adjMonomial_eq_basis (hu : u ≠ 0) (hz : ∀ i, S.z i ≠ 0)
    (B : Module.Basis (Option (Fin S.r)) ℤ (ℤ × (Fin S.r → ℤ))) (a : ℤ × (Fin S.r → ℤ)) :
    adjMonomial S u a = adjMonomial S u (B none) ^ B.repr a none *
      ∏ j, adjMonomial S u (B (some j)) ^ B.repr a (some j) := by
  rw [adjMonomial_basis hu hz B a, Fintype.prod_option]

theorem basisCoordOut_mem_basisFieldOut
    (B : Module.Basis (Option (Fin S.r)) ℤ (ℤ × (Fin S.r → ℤ))) (θ₁ : HahnSeries ℝ κ)
    (i : S.Idx) : basisCoordOut S u B i ∈ basisFieldOut S u B θ₁ :=
  IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem self_mem_basisFieldOut (B : Module.Basis (Option (Fin S.r)) ℤ (ℤ × (Fin S.r → ℤ)))
    (θ₁ : HahnSeries ℝ κ) : θ₁ ∈ basisFieldOut S u B θ₁ :=
  IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)

/-- The Laurent monomials `(u, x)^a` lie in every field containing `u` and the `x_i`. -/
theorem adjMonomial_mem_of_mem {K : IntermediateField k (HahnSeries ℝ κ)} (huK : u ∈ K)
    (hzK : ∀ i, S.z i ∈ K) (a : ℤ × (Fin S.r → ℤ)) : adjMonomial S u a ∈ K :=
  mul_mem (zpow_mem huK _) (prod_mem fun i _ => zpow_mem (hzK i) _)

/-- **The field of the exchange**: `k(ζ, w_1, …, w_r, y, W) = k(u, x, y, W)`. -/
theorem adjoin_insert_basisCoordOut (hz : ∀ i, S.z i ≠ 0) (hu : u ≠ 0)
    (B : Module.Basis (Option (Fin S.r)) ℤ (ℤ × (Fin S.r → ℤ))) :
    IntermediateField.adjoin k
        (insert (adjMonomial S u (B none)) (Set.range (basisCoordOut S u B))) =
      IntermediateField.adjoin k (insert u (Set.range S.coord)) := by
  set K := IntermediateField.adjoin k (insert u (Set.range S.coord)) with hK
  set K' := IntermediateField.adjoin k
    (insert (adjMonomial S u (B none)) (Set.range (basisCoordOut S u B))) with hK'
  have huK : u ∈ K := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hzK : ∀ i, S.z i ∈ K := fun i =>
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨Sum.inl i, rfl⟩)
  have hwK' : ∀ o, adjMonomial S u (B o) ∈ K' := fun o => by
    rcases o with _ | j
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨Sum.inl j, rfl⟩)
  have haK' : ∀ a, adjMonomial S u a ∈ K' := fun a => by
    rw [adjMonomial_basis hu hz B a]
    exact prod_mem fun o _ => zpow_mem (hwK' o) _
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨?_, ?_⟩))
    (IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨?_, ?_⟩))
  · exact adjMonomial_mem_of_mem huK hzK _
  · rintro _ ⟨i | j | j, rfl⟩
    · exact adjMonomial_mem_of_mem huK hzK _
    · exact IntermediateField.subset_adjoin k _
        (Set.mem_insert_of_mem _ ⟨Sum.inr (Sum.inl j), rfl⟩)
    · exact IntermediateField.subset_adjoin k _
        (Set.mem_insert_of_mem _ ⟨Sum.inr (Sum.inr j), rfl⟩)
  · have h := haK' (1, 0)
    rwa [adjMonomial_one_zero] at h
  · rintro _ ⟨i | j | j, rfl⟩
    · have h := haK' (0, Pi.single i 1)
      rwa [adjMonomial_zero_single] at h
    · exact IntermediateField.subset_adjoin k _
        (Set.mem_insert_of_mem _ ⟨Sum.inr (Sum.inl j), rfl⟩)
    · exact IntermediateField.subset_adjoin k _
        (Set.mem_insert_of_mem _ ⟨Sum.inr (Sum.inr j), rfl⟩)

/-- **The field of the charts up and down** for the unimodular exchange: `l(U)(θ_1) = l'(ζ)(θ)`,
where `S` is a regular local chart of `l` whose ring is the local ring of `k[θ, x, y, W]`, `l'`
is the exchanged field and `ζ = (u, x)^{B none}`. -/
theorem adjoinOne_adjoinOne_basisFieldOut {l : IntermediateField k (HahnSeries ℝ κ)}
    {U c₀ θ θ₁ : HahnSeries ℝ κ} (B : Module.Basis (Option (Fin S.r)) ℤ (ℤ × (Fin S.r → ℤ)))
    (hS : IsRegularLocalChart l S) (hc₀ : c₀ ∈ l) (hu : U - c₀ ≠ 0) (hθR : θ ∈ S.ring)
    (hring : S.ring = localRing (Algebra.adjoin k (insert θ (Set.range S.coord)))) :
    adjoinOne (adjoinOne l U) θ₁ =
      adjoinOne (adjoinOne (basisFieldOut S (U - c₀) B θ₁) (adjMonomial S (U - c₀) (B none)))
        θ := by
  set v := U - c₀ with hv_def
  set ζ := adjMonomial S v (B none) with hζ
  set l' := basisFieldOut S v B θ₁ with hl'
  set M := adjoinOne (adjoinOne l U) θ₁ with hM
  set P := adjoinOne (adjoinOne l' ζ) θ with hP
  have hKeq := adjoin_insert_basisCoordOut hS.z_ne_zero hu B
  -- `l(U)(θ_1) ⊆ l'(ζ)(θ)`.
  have hl'P : adjoinOne l' ζ ≤ P := le_adjoinOne _ _
  have hθP : θ ∈ P := mem_adjoinOne_self
  have hKP : IntermediateField.adjoin k (insert v (Set.range S.coord)) ≤ P := by
    rw [← hKeq]
    refine IntermediateField.adjoin_le_iff.2
      (Set.insert_subset_iff.2 ⟨hl'P mem_adjoinOne_self, ?_⟩)
    rintro _ ⟨i, rfl⟩
    exact hl'P (le_adjoinOne l' ζ (basisCoordOut_mem_basisFieldOut B θ₁ i))
  have hvP : v ∈ P := hKP (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
  have hcoordP : ∀ i, S.coord i ∈ P := fun i =>
    hKP (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hB : Algebra.adjoin k (insert θ (Set.range S.coord)) ≤ P.toSubalgebra :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hθP, by
      rintro _ ⟨i, rfl⟩
      exact hcoordP i⟩)
  have hmodel : ∀ y ∈ S.model, y ∈ P := fun y hy => by
    have hy' : y ∈ S.ring := mem_localRing_of_mem hy
    rw [hring] at hy'
    obtain ⟨a, ha, s, hs, -, rfl⟩ := hy'
    exact div_mem (hB ha) (hB hs)
  have hlP : l ≤ P := fun x hx => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hS.model.2.2.1 x hx
    exact div_mem (hmodel a ha) (hmodel b hb)
  have hUP : U ∈ P := by
    rw [show U = v + c₀ by rw [hv_def, sub_add_cancel]]
    exact add_mem hvP (hlP hc₀)
  have hθ₁P : θ₁ ∈ P := hl'P (le_adjoinOne l' ζ (self_mem_basisFieldOut B θ₁))
  -- `l'(ζ)(θ) ⊆ l(U)(θ_1)`.
  have hlUM : adjoinOne l U ≤ M := le_adjoinOne _ _
  have hlM : l ≤ M := (le_adjoinOne l U).trans hlUM
  have hvM : v ∈ M := sub_mem (hlUM mem_adjoinOne_self) (hlM hc₀)
  have hKM : IntermediateField.adjoin k (insert v (Set.range S.coord)) ≤ M :=
    IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨hvM, by
      rintro _ ⟨i, rfl⟩
      exact hlM (hS.coord_mem i)⟩)
  rw [← hKeq] at hKM
  have hl'M : l' ≤ M := IntermediateField.adjoin_le_iff.2
    (Set.insert_subset_iff.2 ⟨mem_adjoinOne_self, by
      rintro _ ⟨i, rfl⟩
      exact hKM (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))⟩)
  have hθM : θ ∈ M := hlM (hS.model.localRing_subset hθR)
  exact le_antisymm (adjoinOne_le (adjoinOne_le hlP hUP) hθ₁P)
    (adjoinOne_le (adjoinOne_le hl'M
      (hKM (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)))) hθM)

end Singularity.Monomialization
