/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Singularity.Frames.FramePatching

/-!
# The rational rank bound for the patching system of a frame

This file proves Proposition 11.3.3: the patching system `G(A)` of a link frame `A` satisfies P3 of Definition 10.1.9 on `L_∅`, with the bound `D = trdeg_k K`, where `K` is the function field of `A`.

## The proof

Let `w` be a point of the link with centre `z` and seminorm `v` on `𝒪_{X,z}`. Since `v ≤ 1`, the seminorm is nonarchimedean: `v(a + b)^m ≤ (m + 1) max(v a, v b)^m` for every `m` by the binomial formula, and `(m + 1)^{1/m}` tends to `1` (`Singularity.seminorm_add_le_max`). So the norm of a finitely generated ideal is the seminorm of one of its elements (`Singularity.exists_seminormIdeal_eq`). The local ring `𝒪_{X,z}` is noetherian, so every value `log |J|_w` is a value `log v(g)` with `v(g) > 0`, and the values at `w` of the PL functions on `L_∅` lie in the `ℚ`-span of these logarithms.

Let `g_1, ..., g_N` be elements of `𝒪_{X,z}` with `v(g_i) > 0` whose logarithms `log v(g_i)` are linearly independent over `ℚ`. Then the `g_i` are algebraically independent over `k` (`Singularity.algebraicIndependent_of_linearIndependent_log`). The seminorm is `1` on the nonzero elements of `k`, so the monomials of a nonzero polynomial take pairwise distinct seminorms at `g`, and the largest one dominates the sum. The map `𝒪_{X,z} → K` is an injective map of `k`-algebras, so `N ≤ trdeg_k K`. This is finite, since `K` is the fraction field of a `k`-algebra of finite type (`Singularity.LinkFrame.trdeg_lt_aleph0`). A linear algebra step finishes the proof (`Singularity.card_le_of_linearIndependent_mem_span`).

## Main results

* `Singularity.seminorm_add_le_max`: a multiplicative seminorm bounded by `1` is nonarchimedean.
* `Singularity.algebraicIndependent_of_linearIndependent_log`: elements whose log seminorms are independent over `ℚ` are algebraically independent.
* `Singularity.LinkFrame.FrameSystem.rationalRank`: P3 for the patching system of a frame (Proposition 11.3.3).
-/

open AlgebraicGeometry CategoryTheory Cardinal

universe u

namespace Singularity

section Seminorm

variable {R : Type*} [CommRing R] (v : MulRingSeminorm R)

/-- The binomial bound `v(a + b)^m ≤ (m + 1) max(v a, v b)^m` for a multiplicative seminorm bounded by `1`. -/
theorem seminorm_add_pow_le (hv : ∀ x, v x ≤ 1) (a b : R) (m : ℕ) :
    v (a + b) ^ m ≤ (m + 1) * max (v a) (v b) ^ m := by
  rw [← map_pow, add_pow]
  calc v (∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m - i) * (m.choose i : R))
      ≤ ∑ i ∈ Finset.range (m + 1), v (a ^ i * b ^ (m - i) * (m.choose i : R)) :=
        Finset.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) _ _
    _ ≤ ∑ _i ∈ Finset.range (m + 1), max (v a) (v b) ^ m := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [map_mul, map_mul, map_pow, map_pow]
        calc v a ^ i * v b ^ (m - i) * v (m.choose i : R)
            ≤ max (v a) (v b) ^ i * max (v a) (v b) ^ (m - i) * 1 := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
              · exact hv _
          _ = max (v a) (v b) ^ m := by rw [mul_one, ← pow_add, Nat.add_sub_cancel' hi]
    _ = (m + 1) * max (v a) (v b) ^ m := by simp

/-- A multiplicative seminorm bounded by `1` is nonarchimedean. -/
theorem seminorm_add_le_max (hv : ∀ x, v x ≤ 1) (a b : R) : v (a + b) ≤ max (v a) (v b) := by
  have hM : 0 ≤ max (v a) (v b) := le_max_of_le_left (apply_nonneg v a)
  rcases hM.eq_or_lt with h0 | hpos
  · have h := seminorm_add_pow_le v hv a b 1
    rw [← h0] at h
    simpa [← h0] using h
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨m, hm⟩ := Real.exists_natCast_add_one_lt_pow_of_one_lt ((one_lt_div hpos).mpr hc)
  rw [div_pow, lt_div_iff₀ (pow_pos hpos m)] at hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  exact le_of_pow_le_pow_left₀ hm0 (hpos.trans hc).le ((seminorm_add_pow_le v hv a b m).trans hm.le)

/-- The norm of a finitely generated ideal for a multiplicative seminorm bounded by `1` is the seminorm of one of its elements. -/
theorem exists_seminormIdeal_eq (hv : ∀ x, v x ≤ 1) {I : Ideal R} (hI : I.FG) :
    ∃ g ∈ I, seminormIdeal v I = v g := by
  classical
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨g, hg, hmax⟩ := (insert 0 s).exists_max_image v (Finset.insert_nonempty 0 s)
  have hgI : g ∈ Ideal.span (s : Set R) := by
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact zero_mem _
    · exact Ideal.subset_span hg
  have hle : ∀ f ∈ Ideal.span (s : Set R), v f ≤ v g := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hmax x (Finset.mem_insert_of_mem hx)
    | zero => simp
    | add x y _ _ hx hy => exact (seminorm_add_le_max v hv x y).trans (max_le hx hy)
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg v x) (hv r)).trans hx
  refine ⟨g, hgI, le_antisymm (ciSup_le fun f => hle f f.2) ?_⟩
  exact le_ciSup (f := fun f : Ideal.span (s : Set R) => v f)
    ⟨v g, by rintro _ ⟨f, rfl⟩; exact hle f f.2⟩ ⟨g, hgI⟩

/-- Let `v` be a multiplicative seminorm bounded by `1` on a `k`-algebra `R`. Elements `g_i` of `R` with `v(g_i) > 0` whose logarithms `log v(g_i)` are linearly independent over `ℚ` are algebraically independent over `k`. -/
theorem algebraicIndependent_of_linearIndependent_log {k : Type*} [Field k] [Algebra k R]
    (hv : ∀ x, v x ≤ 1) {ι : Type*} [Finite ι] {g : ι → R} (hg : ∀ i, 0 < v (g i))
    (hlin : LinearIndependent ℚ (fun i => Real.log (v (g i)))) : AlgebraicIndependent k g := by
  classical
  have := Fintype.ofFinite ι
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  have hc : ∀ c : k, c ≠ 0 → v (algebraMap k R c) = 1 := by
    intro c hc
    refine le_antisymm (hv _) ?_
    calc (1 : ℝ) = v (algebraMap k R c) * v (algebraMap k R c⁻¹) := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      _ ≤ v (algebraMap k R c) * 1 :=
          mul_le_mul_of_nonneg_left (hv _) (apply_nonneg v _)
      _ = v (algebraMap k R c) := mul_one _
  let t : (ι →₀ ℕ) → ℝ := fun e => ∑ i, (e i : ℝ) * Real.log (v (g i))
  have hinj : Function.Injective t := by
    intro e e' h
    have h0 := (Fintype.linearIndependent_iff.mp hlin) (fun i => (e i : ℚ) - e' i) (by
      simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h)
    ext i
    exact_mod_cast sub_eq_zero.mp (h0 i)
  let term : (ι →₀ ℕ) → R := fun e => algebraMap k R (P.coeff e) * ∏ i, g i ^ e i
  have hterm : ∀ e ∈ P.support, v (term e) = Real.exp (t e) := by
    intro e he
    simp only [term, t, map_mul, map_prod, map_pow, hc _ (MvPolynomial.mem_support_iff.mp he),
      one_mul, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (hg i)]
  obtain ⟨e₀, he₀, hmax⟩ := P.support.exists_max_image t
    (Finset.nonempty_iff_ne_empty.mpr (by simpa [MvPolynomial.support_eq_empty] using hP0))
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← Finset.add_sum_erase _ _ he₀] at hP
  have hrest : v (∑ e ∈ P.support.erase e₀, term e) < Real.exp (t e₀) := by
    refine Finset.sum_induction _ (fun x => v x < Real.exp (t e₀))
      (fun a b ha hb => (seminorm_add_le_max v hv a b).trans_lt (max_lt ha hb))
      (by simpa using Real.exp_pos _) fun e he => ?_
    obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
    rw [hterm e he]
    exact Real.exp_lt_exp.mpr (lt_of_le_of_ne (hmax e he) fun h => hne (hinj h))
  have h := seminorm_add_le_max v hv (term e₀ + ∑ e ∈ P.support.erase e₀, term e)
    (-∑ e ∈ P.support.erase e₀, term e)
  rw [add_neg_cancel_right, hP, map_zero, map_neg_eq_map, hterm e₀ he₀] at h
  rcases le_max_iff.mp h with h | h
  · exact (Real.exp_pos _).not_ge h
  · exact hrest.not_ge h

end Seminorm

/-- Let `T` be a set of reals such that every finite subset of `T` that is linearly independent over `ℚ` has at most `D` elements. Then every family of reals in the `ℚ`-span of `T` that is linearly independent over `ℚ` has at most `D` members. -/
theorem card_le_of_linearIndependent_mem_span {T : Set ℝ} {D : ℕ}
    (hT : ∀ s : Finset ℝ, ↑s ⊆ T → LinearIndepOn ℚ id (s : Set ℝ) → s.card ≤ D)
    {n : ℕ} {x : Fin n → ℝ} (hx : LinearIndependent ℚ x)
    (hxT : ∀ j, x j ∈ Submodule.span ℚ T) : n ≤ D := by
  obtain ⟨b, hbT, hspan, hb⟩ := exists_linearIndependent ℚ T
  have hb' : LinearIndepOn ℚ id b := hb
  have hfin : b.Finite := by
    by_contra hinf
    obtain ⟨s, hsb, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (D + 1)
    have := hT s (hsb.trans hbT) (hb'.mono hsb)
    omega
  have := hfin.fintype
  have hbD : b.toFinset.card ≤ D := hT b.toFinset (by simpa using hbT) (by simpa using hb')
  let y : Fin n → Submodule.span ℚ b := fun j => ⟨x j, hspan ▸ hxT j⟩
  have hy : LinearIndependent ℚ y := LinearIndependent.of_comp (Submodule.span ℚ b).subtype hx
  have := FiniteDimensional.span_of_finite ℚ hfin
  have h := hy.fintype_card_le_finrank
  rw [finrank_span_set_eq_card hb'] at h
  simpa using h.trans hbD

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- The map `k → 𝒪_{X,z} → K` is the map `k → K` of the frame. -/
theorem algebraMap_comp_toStalk (z : A.X) :
    (algebraMap (A.X.presheaf.stalk z) A.X.functionField).comp (A.toStalk z) =
      toFunctionField A.toBase := by
  simp only [toStalk, toFunctionField, RingHom.algebraMap_toAlgebra]
  rw [← CommRingCat.hom_comp]
  congr 1
  simp only [Category.assoc]
  exact congrArg (fun φ => (Scheme.ΓSpecIso (.of k)).inv ≫ A.toBase.appTop ≫ φ)
    (A.X.presheaf.germ_stalkSpecializes (U := ⊤) (TopologicalSpace.Opens.mem_top z)
      ((genericPoint_spec A.X).specializes trivial))

/-- The function field `K` of a link frame has finite transcendence degree over `k`: it is the fraction field of the ring of sections of a nonempty affine open set, a `k`-algebra of finite type. -/
theorem trdeg_lt_aleph0 :
    letI := A.algebraFunctionField
    Algebra.trdeg k A.X.functionField < ℵ₀ := by
  let _ := A.algebraFunctionField
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  let V : A.X.Opens := A.stableOpen (genericPoint A.X)
  have hV : IsAffineOpen V := (A.stableOpen (genericPoint A.X)).2
  have : Nonempty V := ⟨⟨_, A.mem_stableOpen (genericPoint A.X)⟩⟩
  let φ : k →+* Γ(A.X, V) :=
    (A.toBase.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hφ : φ.FiniteType := by
    refine RingHom.FiniteType.comp (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) A.toBase
      ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top) ?_
    exact RingHom.FiniteType.of_surjective _ fun y => ⟨(Scheme.ΓSpecIso (.of k)).hom y, by simp⟩
  let _ : Algebra k Γ(A.X, V) := φ.toAlgebra
  have : Algebra.FiniteType k Γ(A.X, V) := hφ
  have hg : genericPoint A.X ∈ V := A.mem_stableOpen (genericPoint A.X)
  have e : A.toBase.appTop ≫ A.X.presheaf.germ ⊤ (genericPoint A.X) (TopologicalSpace.Opens.mem_top _) =
      A.toBase.appLE ⊤ V le_top ≫ A.X.presheaf.germ V (genericPoint A.X) hg := by
    have h := TopCat.Presheaf.germ_res A.X.presheaf (homOfLE (le_top : V ≤ A.toBase ⁻¹ᵁ ⊤))
      (genericPoint A.X) hg
    exact (congrArg (A.toBase.app ⊤ ≫ ·) h).symm.trans (Category.assoc _ _ _).symm
  have : IsScalarTower k Γ(A.X, V) A.X.functionField := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    show toFunctionField A.toBase = (A.X.germToFunctionField V).hom.comp
        ((A.toBase.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
    rw [toFunctionField, ← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    exact congrArg (fun φ => ((Scheme.ΓSpecIso (.of k)).inv ≫ φ).hom) e
  have : IsFractionRing Γ(A.X, V) A.X.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.X V hV
  have : FaithfulSMul k Γ(A.X, V) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have : FaithfulSMul Γ(A.X, V) A.X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have : Algebra.IsAlgebraic Γ(A.X, V) A.X.functionField :=
    IsLocalization.isAlgebraic (R := Γ(A.X, V)) (S := A.X.functionField)
      (M := nonZeroDivisors Γ(A.X, V))
  have h := lift_trdeg_add_eq k Γ(A.X, V) A.X.functionField
  rw [trdeg_eq_zero (R := Γ(A.X, V)) (A := A.X.functionField), Cardinal.lift_zero, add_zero,
    Cardinal.lift_inj] at h
  rw [← h]
  exact trdeg_lt_aleph0_of_finiteType

/-- Let `w` be a point of the link with centre `z`. Elements `g_i` of `𝒪_{X,z}` with `|g_i|_w > 0` whose logarithms `log |g_i|_w` are linearly independent over `ℚ` number at most `trdeg_k K`. -/
theorem card_le_trdeg (w : A.Link) {s : Finset ℝ}
    (hs : ∀ x ∈ s, ∃ g : A.X.presheaf.stalk w.centre, 0 < w.seminorm g ∧
      Real.log (w.seminorm g) = x)
    (hlin : LinearIndepOn ℚ id (s : Set ℝ)) :
    s.card ≤ (letI := A.algebraFunctionField; (Algebra.trdeg k A.X.functionField).toNat) := by
  let _ := A.algebraFunctionField
  let _ : Algebra k (A.X.presheaf.stalk w.centre) := (A.toStalk w.centre).toAlgebra
  choose g hg hlog using hs
  let g' : ↥(s : Set ℝ) → A.X.presheaf.stalk w.centre := fun x => g x.1 x.2
  have hind : AlgebraicIndependent k g' := by
    refine algebraicIndependent_of_linearIndependent_log w.seminorm w.le_one (fun x => hg x.1 x.2) ?_
    have h : (fun x : ↥(s : Set ℝ) => Real.log (w.seminorm (g' x))) =
        fun x : ↥(s : Set ℝ) => id (x : ℝ) :=
      funext fun x : ↥(s : Set ℝ) => hlog x.1 x.2
    rw [h]
    exact hlin
  let φ : A.X.presheaf.stalk w.centre →ₐ[k] A.X.functionField :=
    { algebraMap (A.X.presheaf.stalk w.centre) A.X.functionField with
      commutes' := fun c => RingHom.congr_fun (A.algebraMap_comp_toStalk w.centre) c }
  have hmk := (hind.map' (f := φ) (IsFractionRing.injective _ _)).lift_cardinalMk_le_trdeg
  have hcard : Cardinal.lift.{u} #↥(s : Set ℝ) = (s.card : Cardinal) := by
    rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset, Cardinal.lift_natCast]
  rw [hcard, Cardinal.lift_uzero] at hmk
  simpa using Cardinal.toNat_le_toNat hmk A.trdeg_lt_aleph0

namespace FrameSystem

variable {A} {p : ℕ} (G : A.FrameSystem p)

/-- The value at `w` of a log function on `L_∅` is a rational multiple of `log |g|_w` for an element `g` of the local ring at the centre with `|g|_w > 0`. -/
theorem apply_mem_span {f : G.sys.L ∅ → ℝ} (hf : f ∈ G.sys.Φ ∅) (w : G.sys.L ∅) :
    f w ∈ Submodule.span ℚ {x | ∃ g : A.X.presheaf.stalk (G.link w).centre,
      0 < (G.link w).seminorm g ∧ Real.log ((G.link w).seminorm g) = x} := by
  obtain ⟨q, J, -, hJ, rfl⟩ := (G.mem_Φ_iff f).mp hf
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  obtain ⟨g, -, hg⟩ := exists_seminormIdeal_eq (G.link w).seminorm (G.link w).le_one
    (IsNoetherian.noetherian (stalkIdeal J (G.link w).centre))
  have hpos := idealNorm_pos hJ (G.link w)
  change 0 < seminormIdeal _ _ at hpos
  rw [hg] at hpos
  change (q : ℝ) * Real.log (seminormIdeal _ _) ∈ _
  rw [hg, ← Rat.smul_def]
  exact Submodule.smul_mem _ q (Submodule.subset_span ⟨g, hpos, rfl⟩)

/-- Proposition 11.3.3: the patching system of a frame satisfies P3 on `L_∅` with the bound `D = trdeg_k K`. -/
theorem rationalRank : ∀ (w : G.sys.L ∅) (n : ℕ) (ψ : Fin n → G.sys.PLFun ∅),
    LinearIndependent ℚ (fun j => (ψ j).eval w) →
      n ≤ (letI := A.algebraFunctionField; (Algebra.trdeg k A.X.functionField).toNat) := by
  intro w n ψ hψ
  refine card_le_of_linearIndependent_mem_span
    (fun s hsT hs => A.card_le_trdeg (G.link w) (fun x hx => hsT hx) hs) hψ fun j => ?_
  exact Submodule.sub_mem _ (G.apply_mem_span (ψ j).pos_mem w) (G.apply_mem_span (ψ j).neg_mem w)

end FrameSystem

end LinkFrame

end Singularity
