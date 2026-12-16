/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussTower
import Singularity.Charts.GenericFlow
import Singularity.Charts.ModelLarge

/-!
# A group law on a field mapped onto itself is nearness

Lemma GL0 of the Statement C plan (comment 7650046235 on issue #1435, item SC7). Let `g` be an isometric automorphism of `Ω` with a group law over `(L, a)` (Definition 20.2.7, `Charts.HasGroupLaw`), where `a` is a Gauss tuple of radius `1` over `L` and `g(L) = L`. Then `g` is near the identity on `L`: there is `ϑ < 1` with `|g(f) - f| ≤ ϑ |f|` for every `f ∈ L`. This is the converse of Lemma 20.2.8(b) (`Charts.hasGroupLaw_of_near`).

## Main results

* `Charts.exists_isGaussTuple_sumElim`: a Gauss pair `(a', a'')` of radius `1` over `L` exists in the model.
* `Charts.IsGaussTuple.groupLaw`: for a Gauss pair `(a', a'')` of radius `1` over `L` and `c` in `L` with `|c_i| ≤ 1`, the tuple `(a'_i + a''_i + c_i a'_i a''_i)_i` is a Gauss tuple of radius `1` over `L`.
* `Charts.HasGroupLaw.exists_near_of_image_eq`: Lemma GL0.
* `Charts.hasGroupLaw_iff_exists_near`: with Lemma 20.2.8(b), the group law on such `L` is equivalent to nearness on `L`.

## The proof

Take a Gauss pair `(a', a'')` of radius `1` over `L` and put `b = a' + a'' + c a' a''`, with `c` the constants of the group law. Write `b_i = (1 + c_i a'_i) a''_i + a'_i`. The tuple `a''` is a Gauss tuple of radius `1` over `L(a')` by (G2), and `|1 + c_i a'_i| = 1`: if `|c_i| < 1` by the ultrametric inequality, and if `|c_i| = 1` because `a' + c_i⁻¹` is again a Gauss tuple of radius `1` over `L` by (G1). So `b` is a Gauss tuple of radius `1` over `L(a')` by (G1), hence over `L`.

Proposition 20.2.4(c) (`Charts.exists_isIsometric_of_isGaussTuple`) gives isometric automorphisms `j_1` and `j_3` of `Ω` that fix `L` and send `a` to `a'` and to `b`, and `j_2` that agrees with `g` on `L` and sends `a` to `a''`. For `j_2` the tuple `a''` is Gauss over `g(L) = L`, and `g` keeps the absolute values of the coefficients. Since `g(L) ⊆ L`, the moves are `Q_1 = g`, `Q_2 = g ∘ g` and `Q_3 = g` on `L`. The group law gives `|g(g f) - g f| ≤ ϑ |g f|` for `f ∈ L`, and `h = g f` runs over `g(L) = L`.

## The choices

The plan states the lemma for a generic flow over `(K, a)`. The proof does not use that `g` is a generic flow, only the group law, that `g` is isometric and that `g(L) = L`. It needs that `a` is a Gauss tuple of radius `1` over `L` and that `trdeg_k L ≤ ℵ₀`, for Proposition 20.2.4(c). The largeness of the model enters through the hypotheses of `Charts.exists_isIsometric_of_isGaussTuple`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- A Gauss tuple of `N + N` entries with constant radius splits into a Gauss pair. -/
theorem IsGaussTuple.sumElim_finSumFinEquiv {N : ℕ} {x : Fin (N + N) → HahnSeries ℝ κ} {c : ℝ≥0}
    (h : IsGaussTuple L x fun _ => c) :
    IsGaussTuple L (Sum.elim (fun i => x (finSumFinEquiv (Sum.inl i)))
      fun i => x (finSumFinEquiv (Sum.inr i))) fun _ => c := by
  have h' := h.comp (finSumFinEquiv (m := N) (n := N)).injective
  have hx : (Sum.elim (fun i => x (finSumFinEquiv (Sum.inl i)))
      fun i => x (finSumFinEquiv (Sum.inr i))) = x ∘ finSumFinEquiv := by
    funext i
    cases i <;> rfl
  rw [hx]
  exact h'

/-- A Gauss pair `(a', a'')` of radius `1` over a subfield `L` with `trdeg_k L ≤ ℵ₀` exists in the model, when `trdeg_k κ` exceeds `ℵ₀` and `#k` (Theorem 5.2.6 of Volume 10, `Charts.exists_isGaussTuple`). -/
theorem exists_isGaussTuple_sumElim (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hL : Algebra.trdeg k L ≤ ℵ₀) (N : ℕ) :
    ∃ a' a'' : Fin N → HahnSeries ℝ κ, IsGaussTuple L (Sum.elim a' a'') fun _ => 1 := by
  obtain ⟨ω, hω⟩ := exists_isGaussTuple h0 h1 hL (fun _ : Fin (N + N) => (1 : ℝ≥0))
    fun _ => one_pos
  exact ⟨_, _, hω.sumElim_finSumFinEquiv⟩

/-- The radii of a Gauss pair of radius `1`, split along the two halves. -/
theorem IsGaussTuple.sumElim_one {ι : Type*} {a' a'' : ι → HahnSeries ℝ κ}
    (h : IsGaussTuple L (Sum.elim a' a'') fun _ => 1) :
    IsGaussTuple L (Sum.elim a' a'') (Sum.elim (fun _ => 1) fun _ => 1) := by
  have hr : (Sum.elim (fun _ : ι => (1 : ℝ≥0)) fun _ : ι => (1 : ℝ≥0)) = fun _ => 1 := by
    funext i
    cases i <;> rfl
  rw [hr]
  exact h

/-- The first half of a Gauss pair of radius `1` is a Gauss tuple of radius `1`. -/
theorem IsGaussTuple.inl_of_sumElim_one {ι : Type*} {a' a'' : ι → HahnSeries ℝ κ}
    (h : IsGaussTuple L (Sum.elim a' a'') fun _ => 1) : IsGaussTuple L a' fun _ => 1 := by
  have := h.sumElim_one.comp Sum.inl_injective
  rwa [Sum.elim_comp_inl, Sum.elim_comp_inl] at this

/-- The second half of a Gauss pair of radius `1` is a Gauss tuple of radius `1`. -/
theorem IsGaussTuple.inr_of_sumElim_one {ι : Type*} {a' a'' : ι → HahnSeries ℝ κ}
    (h : IsGaussTuple L (Sum.elim a' a'') fun _ => 1) : IsGaussTuple L a'' fun _ => 1 := by
  have := h.sumElim_one.comp Sum.inr_injective
  rwa [Sum.elim_comp_inr, Sum.elim_comp_inr] at this

/-- If `a'` is a Gauss tuple of radius `1` over `L` and `c ∈ L` has `|c| ≤ 1`, then `|1 + c a'_i| = 1`. If `|c| < 1` this is the ultrametric inequality. If `|c| = 1`, then `1 + c a'_i = c (a'_i + c⁻¹)`, and `a' + c⁻¹` is a Gauss tuple of radius `1` over `L` by (G1). -/
theorem IsGaussTuple.absVal_one_add_mul {ι : Type*} {a' : ι → HahnSeries ℝ κ}
    (h : IsGaussTuple L a' fun _ => 1) {c : HahnSeries ℝ κ} (hc : c ∈ L) (hc1 : absVal c ≤ 1)
    (i : ι) : absVal (1 + c * a' i) = 1 := by
  have ha1 : absVal (a' i) = 1 := h.absVal_eq i
  rcases hc1.lt_or_eq with hlt | heq
  · have hlt' : absVal (c * a' i) < absVal (1 : HahnSeries ℝ κ) := by
      rw [map_mul, ha1, mul_one, map_one]
      exact hlt
    rw [absVal.map_add_eq_of_lt_left hlt', map_one]
  · have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at heq
      exact zero_ne_one heq
    have hG := h.mul_add (ε := fun _ => 1) (e := fun _ => ⟨c⁻¹, L.inv_mem hc⟩)
      (fun _ => by simp) (fun _ => by simp [map_inv₀, heq])
    have hi := hG.absVal_eq i
    simp only [OneMemClass.coe_one, one_mul] at hi
    have he : 1 + c * a' i = c * (a' i + c⁻¹) := by
      rw [_root_.mul_add, mul_inv_cancel₀ hc0, add_comm]
    rw [he, map_mul, heq, one_mul]
    exact hi

/-- For a Gauss pair `(a', a'')` of radius `1` over `L` and `c ∈ L^N` with `|c_i| ≤ 1`, the tuple `(a'_i + a''_i + c_i a'_i a''_i)_i` of the group law (Definition 20.2.7) is a Gauss tuple of radius `1` over `L`. It is `((1 + c_i a'_i) a''_i + a'_i)_i`, a unit multiple of `a''` translated by `a'` over `L(a')`, where `a''` is a Gauss tuple of radius `1` by (G2). -/
theorem IsGaussTuple.groupLaw {N : ℕ} {a' a'' c : Fin N → HahnSeries ℝ κ}
    (h : IsGaussTuple L (Sum.elim a' a'') fun _ => 1) (hc : ∀ i, c i ∈ L)
    (hc1 : ∀ i, absVal (c i) ≤ 1) :
    IsGaussTuple L (fun i => a' i + a'' i + c i * a' i * a'' i) fun _ => 1 := by
  have ha' := h.inl_of_sumElim_one
  have ha'' : IsGaussTuple (adjoinTuple L a') a'' fun _ => 1 := h.sumElim_one.of_sumElim
  have hmem : ∀ i, 1 + c i * a' i ∈ adjoinTuple L a' := fun i =>
    add_mem (one_mem _) (mul_mem (le_adjoinTuple L a' (hc i)) (mem_adjoinTuple L a' i))
  have hG := ha''.mul_add (ε := fun i => ⟨1 + c i * a' i, hmem i⟩)
    (e := fun i => ⟨a' i, mem_adjoinTuple L a' i⟩)
    (fun i => ha'.absVal_one_add_mul (hc i) (hc1 i) i) fun i => (ha'.absVal_eq i).le
  have hL := hG.of_limit (F' := L) fun f hf ε hε =>
    ⟨f, le_adjoinTuple L a' hf, by rw [sub_self, map_zero]; exact hε⟩
  have hb : (fun i => a' i + a'' i + c i * a' i * a'' i) =
      fun i => (1 + c i * a' i) * a'' i + a' i := funext fun i => by ring
  rw [hb]
  exact hL

/-- **Lemma GL0** (comment 7650046235 on issue #1435, item SC7). Let `k` have characteristic `p` and `κ ⊇ k` be algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Let `L` be a subfield of `Ω` with `trdeg_k L ≤ ℵ₀`, `a` a Gauss tuple of radius `1` over `L`, and `g` an isometric automorphism of `Ω` with `g(L) = L` and a group law over `(L, a)` (Definition 20.2.7). Then `g` is near the identity on `L`: `|g(f) - f| ≤ ϑ |f|` for some `ϑ < 1` and all `f ∈ L`. -/
theorem HasGroupLaw.exists_near_of_image_eq {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ) (hL : Algebra.trdeg k L ≤ ℵ₀)
    {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple L a fun _ => 1)
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hgl : HasGroupLaw L a g) (hg : IsIsometric g)
    (hgL : g '' (L : Set (HahnSeries ℝ κ)) = L) :
    ∃ ϑ : ℝ≥0, ϑ < 1 ∧ ∀ f ∈ L, absVal (g f - f) ≤ ϑ * absVal f := by
  obtain ⟨c, hc, hc1, hlaw⟩ := hgl
  obtain ⟨a', a'', hpair⟩ := exists_isGaussTuple_sumElim h0 h1 hL N
  have hmaps : ∀ f ∈ L, g f ∈ L := fun f hf => by
    have h := Set.mem_image_of_mem g (show f ∈ (L : Set (HahnSeries ℝ κ)) from hf)
    rw [hgL] at h
    exact h
  have hpos : ∀ _ : Fin N, (0 : ℝ≥0) < 1 := fun _ => one_pos
  have hincl : ∀ {x : Fin N → HahnSeries ℝ κ}, IsGaussTuple L x (fun _ => 1) →
      ∀ P : MvPolynomial (Fin N) L, absVal (MvPolynomial.eval₂ (algebraMap L (HahnSeries ℝ κ)) x P) =
        gaussNorm P fun _ => 1 := fun hx P => by
    rw [← MvPolynomial.aeval_def]
    exact hx P
  -- The move `j_1`: the identity on `L`, `a ↦ a'`.
  obtain ⟨j₁, hj₁, hj₁L, hj₁a⟩ := exists_isIsometric_of_isGaussTuple (p := p) h0 h1 hL ha hpos
    (hincl hpair.inl_of_sumElim_one)
  -- The move `j_3`: the identity on `L`, `a ↦ b`.
  obtain ⟨j₃, hj₃, hj₃L, hj₃a⟩ := exists_isIsometric_of_isGaussTuple (p := p) h0 h1 hL ha hpos
    (hincl (hpair.groupLaw hc hc1))
  -- The move `j_2`: `g` on `L`, `a ↦ a''`.
  set σ : L →+* HahnSeries ℝ κ := (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp
    (algebraMap L (HahnSeries ℝ κ))
  set φ : L →+* L := σ.codRestrict L fun f => hmaps f f.2
  have hσ : ∀ P : MvPolynomial (Fin N) L, absVal (MvPolynomial.eval₂ σ a'' P) =
      gaussNorm P fun _ => 1 := by
    classical
    intro P
    have hP := hpair.inr_of_sumElim_one (P.map φ)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at hP
    have hφσ : (algebraMap L (HahnSeries ℝ κ)).comp φ = σ := RingHom.ext fun _ => rfl
    rw [hφσ] at hP
    rw [hP, MvPolynomial.support_map_of_injective _ (RingHom.injective _)]
    unfold gaussNorm
    refine Finset.sup_congr rfl fun d _ => ?_
    rw [MvPolynomial.coeff_map]
    exact congrArg (· * _) (hg _)
  obtain ⟨j₂, hj₂, hj₂L, hj₂a⟩ := exists_isIsometric_of_isGaussTuple (p := p) h0 h1 hL ha hpos hσ
  -- The group law for the moves `Q_1 = g`, `Q_2 = g ∘ g` and `Q_3 = g`.
  obtain ⟨ϑ, hϑ, hnear⟩ := hlaw a' a'' hpair g (fun x => g (g x)) g
    ⟨j₁, hj₁, fun f hf => hj₁L ⟨f, hf⟩, hj₁a, fun f hf => (hj₁L ⟨g f, hmaps f hf⟩).symm⟩
    ⟨j₂, hj₂, fun f hf => hj₂L ⟨f, hf⟩, hj₂a, fun f hf => (hj₂L ⟨g f, hmaps f hf⟩).symm⟩
    ⟨j₃, hj₃, fun f hf => hj₃L ⟨f, hf⟩, hj₃a, fun f hf => (hj₃L ⟨g f, hmaps f hf⟩).symm⟩
  refine ⟨ϑ, hϑ, fun h hh => ?_⟩
  have hh' : h ∈ g '' (L : Set (HahnSeries ℝ κ)) := by
    rw [hgL]
    exact hh
  obtain ⟨f, hf, rfl⟩ := hh'
  exact hnear f hf

/-- **Lemma GL0 with Lemma 20.2.8(b).** Under the hypotheses of `Charts.HasGroupLaw.exists_near_of_image_eq`, an isometric automorphism `g` of `Ω` with `g(L) = L` has a group law over `(L, a)` exactly when it is near the identity on `L`: `|g(f) - f| ≤ ϑ |f|` for some `ϑ < 1` and all `f ∈ L`. -/
theorem hasGroupLaw_iff_exists_near {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ) (hL : Algebra.trdeg k L ≤ ℵ₀)
    {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple L a fun _ => 1)
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g)
    (hgL : g '' (L : Set (HahnSeries ℝ κ)) = L) :
    HasGroupLaw L a g ↔ ∃ ϑ : ℝ≥0, ϑ < 1 ∧ ∀ f ∈ L, absVal (g f - f) ≤ ϑ * absVal f :=
  ⟨fun h => h.exists_near_of_image_eq (p := p) h0 h1 hL ha hg hgL,
    fun ⟨_, hϑ, h⟩ => hasGroupLaw_of_near hϑ h⟩

end Singularity.Charts
