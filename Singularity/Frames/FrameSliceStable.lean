/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameCoords
import Singularity.Frames.FrameSliceCoeff
import Singularity.Frames.FrameSliceGauss
import Singularity.Link.Restrict

/-!
# Slice gluing in the patching system of a frame: stability of the cleared substitution

This file proves the third step of the proof of P2 (slice gluing, Question 11.3.5 of Volume 10 of the handbook) for the patching system `G(A)` of a link frame `A`. Let `S` be a finite set of variables, `v ∉ S`, `q : X_{S ⊔ {v}} ⟶ X_S` the map of cube frames, `Ξ` a stable ideal of `X_{S ⊔ {v}}` and `Ξ_i = (Ξ : t_v^i) ∩ 𝒪_{X_S}` its coefficient ideals, so that `Ξ = ∑_{i ≤ K} Ξ_i 𝒪 t_v^i` (`Singularity.Frames.FrameSliceCoeff`). For stable ideals `a` and `b` of `A_S` we show that the cleared substitution

  `r = ∑_{i ≤ K} Ξ_i^N a^{M i} b'^{M (K - i)}`,  `b' = a + b`,

is stable on `A_S` (`LinkFrame.CubeFrame.Restricts.isStable_sliceIdeal`). The ideals `Ξ_i` need not be stable themselves, so Proposition 11.1.5(3) (`LinkFrame.isStable_sliceIdeal`) does not apply directly. The ideal `b' = a + b` replaces `b`: it is stable, `|b'|_w = max(|a|_w, |b|_w)` (Proposition 7.1.6), and on the slice `log |t_v| = (M / N) (log |a|_w - log |b|_w) < 0` we have `|a|_w < |b|_w`, so `|b'|_w = |b|_w` there (`BethPoint.idealNorm_sup_of_le`). The point of `b'` is that `|a|_w ≤ |b'|_w` everywhere.

## The proof

The ideals `Ξ_i` are invariant under the torus: the weight `(ℓ, a)` part of `K_S` is sent to the weight `(ℓ, a + i e_v)` part of `K_{S ⊔ {v}}` by `g ↦ q^* g t_v^i`, and an element `g` of the sections of `X_S` on `U_x × 𝔸^S` lies in `Ξ_i` exactly when `q^* g t_v^i` lies in `Ξ`, which is graded (`Singularity.isGradedBy_inf_comap`). Their support lies in the boundary, since `Ξ 𝒪 ⊆ Ξ_i` and `Ξ` has its support in the boundary. Sums, products and powers keep both properties, so `r` has them.

For the bound, let `w` be a point of the link of `A_S`, `θ_j` a flow of `A_S` with radius `Λ`, and `0 < σ ≤ 1`. There is a point `u` over `w` with `|t_v|_u = σ`, the Gauss point (`LinkFrame.CubeFrame.Restricts.exists_liesOver_coordNorm_eq`), and a flow `θ'` of `A_{S ⊔ {v}}` with the same radius that restricts to `θ_j` on `K_S` and fixes `t_v`. For a germ `g` of `Ξ_i` at the centre of `w`, the germ `q^* g t_v^i` lies in `Ξ`, so stability of `Ξ` at `u` gives `|θ_{j,m}(g)|_w σ^i Λ^m ≤ |Ξ|_u = max_l |Ξ_l|_w σ^l`. So `Ξ_i` satisfies the bound of a stable ideal with the constant `S(σ) / σ^i` in place of `|Ξ_i|_w`, where `S(σ) = max_l |Ξ_l|_w σ^l`. Bounds of this kind multiply and add like norms. Choose `σ` with `σ^N |b'|_w^M = |a|_w^M`, which is possible with `σ ≤ 1` because `|a|_w ≤ |b'|_w`. Then the `i`-th term of `r` gets the constant `(S(σ) / σ^i)^N |a|_w^{M i} |b'|_w^{M (K - i)} = |b'|_w^{M K} S(σ)^N = |r|_w` by the substitution (`Singularity.sup'_substitution`). When `|a|_w = 0` we take `σ = 0` for `i = 0`, and `σ = 1` for `i > 0`, where the constant is `0`.

## Main definitions

* `Singularity.LinkFrame.CoeffBound`: the bound `|θ_{i,m}(f)|_w Λ_i^m ≤ c` for every germ `f` of `J` at the centre of `w` and every `m ≥ 0`.

## Main results

* `Singularity.exists_slice_radius`: the choice of the radius `σ` of the Gauss point for each term of `r`.
* `Singularity.isGradedBy_inf_comap`: the elements of a graded subgroup that a weight preserving map sends into a graded subgroup form a graded subgroup.
* `Singularity.BethPoint.NormLE.of_comap_mul`: a bound at a point `u` over `w` for `κ(y) s` gives a bound at `w` for `y`.
* `Singularity.LinkFrame.CubeFrame.Restricts.exists_flow_eq`: each flow of `A_S` is the restriction of a flow of `A_T` with the same radius that fixes `t_v` for `v ∈ T \ S`.
* `Singularity.LinkFrame.CubeFrame.Restricts.isInvariant_coeffIdeal`: the coefficient ideals of an invariant ideal are invariant.
* `Singularity.LinkFrame.CubeFrame.Restricts.support_coeffIdeal_subset`: the coefficient ideals have their support in the boundary.
* `Singularity.LinkFrame.CubeFrame.Restricts.coeffBound_coeffIdeal`: the bound of the coefficient ideals at the Gauss points.
* `Singularity.LinkFrame.CubeFrame.Restricts.isStable_sliceIdeal`: `r` is stable on `A_S`.
* `Singularity.LinkFrame.FrameSystem.isStable_sliceIdeal`: the same for the cube frames of `G(A)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

section Real

/-- The terms of the substitution: on the slice `σ^N β^M = α^M`, the `i`-th term `(S(σ) / σ^i)^N α^{M i} β^{M (K - i)}` is `max_l x_l^N α^{M l} β^{M (K - l)}`, where `S(σ) = max_l x_l σ^l`, if `σ > 0` or `i = 0`. -/
theorem slice_term_eq {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {σ α β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    {M N K i : ℕ} (hi : i ≤ K) (h : σ ^ N * β ^ M = α ^ M) (hσi : 0 < σ ∨ i = 0) :
    ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun l => x l * σ ^ l) / σ ^ i) ^ N *
        α ^ (M * i) * β ^ (M * (K - i)) =
      (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        (fun l => x l ^ N * α ^ (M * l) * β ^ (M * (K - l))) := by
  rw [sup'_substitution hx hσ hβ h]
  set s := (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun l => x l * σ ^ l)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left]
  rcases hσi with hσ' | rfl
  · have hσi : σ ^ i ≠ 0 := pow_ne_zero _ hσ'.ne'
    calc (s / σ ^ i) ^ N * α ^ (M * i) * β ^ (M * j)
        = (s / σ ^ i) ^ N * (σ ^ N * β ^ M) ^ i * β ^ (M * j) := by rw [h, ← pow_mul, mul_comm M]
      _ = (s / σ ^ i * σ ^ i) ^ N * β ^ (M * i) * β ^ (M * j) := by ring
      _ = β ^ (M * (i + j)) * s ^ N := by rw [div_mul_cancel₀ _ hσi]; ring
  · simp only [pow_zero, div_one, mul_zero, mul_one, zero_add]
    ring

/-- The radius of the Gauss point for the `i`-th term of the cleared substitution: for `0 ≤ α ≤ β` there is `0 ≤ σ ≤ 1`, positive unless `i = 0`, with `(S(σ) / σ^i)^N α^{M i} β^{M (K - i)} ≤ max_l x_l^N α^{M l} β^{M (K - l)}`, where `S(σ) = max_l x_l σ^l`. -/
theorem exists_slice_radius {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α ≤ β) {M N K i : ℕ} (hi : i ≤ K) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ (0 < σ ∨ i = 0) ∧
      ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun l => x l * σ ^ l) / σ ^ i) ^ N *
          α ^ (M * i) * β ^ (M * (K - i)) ≤
        (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
          (fun l => x l ^ N * α ^ (M * l) * β ^ (M * (K - l))) := by
  have hβ := hα.trans hαβ
  have hmem : i ∈ Finset.range (K + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  have hterm (l : ℕ) : 0 ≤ x l ^ N * α ^ (M * l) * β ^ (M * (K - l)) :=
    mul_nonneg (mul_nonneg (pow_nonneg (hx l) _) (pow_nonneg hα _)) (pow_nonneg hβ _)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, zero_le_one, le_rfl, .inl one_pos, le_trans (le_of_eq ?_) (Finset.le_sup' _ hmem)⟩
    simp only [pow_zero, one_mul]
  by_cases h0 : α = 0 ∧ 0 < M ∧ 0 < i
  · refine ⟨1, zero_le_one, le_rfl, .inl one_pos, ?_⟩
    rw [show α ^ (M * i) = 0 by rw [h0.1]; exact zero_pow (Nat.mul_ne_zero h0.2.1.ne' h0.2.2.ne'),
      mul_zero, zero_mul]
    exact (hterm i).trans
      (Finset.le_sup' (fun l => x l ^ N * α ^ (M * l) * β ^ (M * (K - l))) hmem)
  obtain ⟨σ, hσ₀, hσ₁, hσi, h⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ (0 < σ ∨ i = 0) ∧
      σ ^ N * β ^ M = α ^ M := by
    rcases hβ.eq_or_lt with hβ0 | hβ0
    · have hα0 : α = 0 := le_antisymm (hαβ.trans hβ0.ge) hα
      exact ⟨1, zero_le_one, le_rfl, .inl one_pos, by rw [one_pow, one_mul, ← hβ0, hα0]⟩
    have hq₀ : 0 ≤ (α / β) ^ M := pow_nonneg (div_nonneg hα hβ) M
    refine ⟨((α / β) ^ M) ^ ((N : ℝ)⁻¹), Real.rpow_nonneg hq₀ _,
      Real.rpow_le_one hq₀ (pow_le_one₀ (div_nonneg hα hβ) (div_le_one_of_le₀ hαβ hβ))
        (inv_nonneg.2 (Nat.cast_nonneg N)), ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · exact .inr hi0
      refine .inl (Real.rpow_pos_of_pos ?_ _)
      rcases Nat.eq_zero_or_pos M with hM | hM
      · rw [hM, pow_zero]
        exact one_pos
      · have hα0 : α ≠ 0 := fun hα0 => h0 ⟨hα0, hM, hi0⟩
        exact pow_pos (div_pos (lt_of_le_of_ne hα (Ne.symm hα0)) hβ0) M
    · rw [Real.rpow_inv_natCast_pow hq₀ hN.ne', div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hβ0.ne')]
  exact ⟨σ, hσ₀, hσ₁, hσi, (slice_term_eq hx hσ₀ hβ hi h hσi).le⟩

end Real

section Graded

/-- Let `R` be graded by `W`, `S'` graded by independent weights `W'`, and `ψ` a map that sends `W_μ` into `W'_{e μ}` for an injective `e`. Then the elements of `R` that `ψ` sends into `S'` form a subgroup graded by `W`: the homogeneous parts of an element of `R` are sent to the homogeneous parts of its image, which lie in `S'`. -/
theorem isGradedBy_inf_comap {ι ι' L L' : Type*} [AddCommGroup L] [AddCommGroup L']
    {W : ι → AddSubgroup L} {W' : ι' → AddSubgroup L'} (hind : iSupIndep W')
    {R : AddSubgroup L} (hR : IsGradedBy W R) {S' : AddSubgroup L'} (hS : IsGradedBy W' S')
    (ψ : L →+ L') (e : ι → ι') (he : Function.Injective e)
    (hψ : ∀ μ, ∀ y ∈ W μ, ψ y ∈ W' (e μ)) : IsGradedBy W (R ⊓ S'.comap ψ) := by
  classical
  refine le_antisymm (fun y hy => ?_) (iSup_le fun _ => inf_le_left)
  obtain ⟨hyR, hyS⟩ := AddSubgroup.mem_inf.1 hy
  obtain ⟨c, hc, rfl⟩ : ∃ c : ι →₀ L, (∀ μ, c μ ∈ (R ⊓ W μ).toIntSubmodule) ∧
      (c.sum fun _ z => z) = y := by
    have hy' := hyR
    rw [hR] at hy'
    refine (Submodule.mem_iSup_iff_exists_finsupp _ y).1 ?_
    rw [← AddSubgroup.toIntSubmodule.map_iSup]
    exact hy'
  rw [AddSubgroup.mem_comap, Finsupp.sum, map_sum] at hyS
  have hcS (μ : ι) : ψ (c μ) ∈ S' := by
    by_cases hμ : μ ∈ c.support
    · rw [← Finset.add_sum_erase _ _ hμ] at hyS
      refine mem_of_isGradedBy_fibre hind hS id (e μ) ?_ ?_ hyS
      · exact AddSubgroup.mem_iSup_of_mem (e μ) (AddSubgroup.mem_iSup_of_mem rfl
          (hψ μ _ (AddSubgroup.mem_inf.1 (hc μ)).2))
      · refine sum_mem fun ν hν => AddSubgroup.mem_iSup_of_mem (e ν)
          (AddSubgroup.mem_iSup_of_mem (he.ne (Finset.ne_of_mem_erase hν)) ?_)
        exact hψ ν _ (AddSubgroup.mem_inf.1 (hc ν)).2
    · rw [Finsupp.notMem_support_iff.1 hμ, map_zero]
      exact zero_mem _
  refine sum_mem fun μ _ => AddSubgroup.mem_iSup_of_mem μ ?_
  exact AddSubgroup.mem_inf.2 ⟨AddSubgroup.mem_inf.2 ⟨(AddSubgroup.mem_inf.1 (hc μ)).1, hcS μ⟩,
    (AddSubgroup.mem_inf.1 (hc μ)).2⟩

end Graded

/-- A germ `g` of the coefficient ideal `Ξ_n` at `q(z)` gives the germ `q^* g t^n` of `Ξ` at `z`. -/
theorem mul_pow_mem_stalkIdeal_of_mem_coeffIdeal {X Y : Scheme.{u}} (q : X ⟶ Y) (t : Γ(X, ⊤))
    (Ξ : X.IdealSheafData) (n : ℕ) (z : X) {g : Y.presheaf.stalk (q z)}
    (hg : g ∈ stalkIdeal (coeffIdeal q t Ξ n) (q z)) :
    (q.stalkMap z).hom g * X.presheaf.germ ⊤ z trivial t ^ n ∈ stalkIdeal Ξ z := by
  refine stalkIdeal_mono (comap_coeffIdeal_mul_le q t Ξ n) z ?_
  rw [stalkIdeal_mul, stalkIdeal_pow, stalkIdeal_comap, stalkIdeal_ofIdealTop_span_singleton,
    pullbackIdealAt]
  exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hg)
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)

namespace BethPoint

variable {X Y : Scheme.{u}}

/-- `|a + b|_w = |b|_w` when `|a|_w ≤ |b|_w`. On the slice `log |t_v| = (M / N) (log |a|_w - log |b|_w) < 0` this gives `|a + b|_w = |b|_w`. -/
theorem idealNorm_sup_of_le (w : BethPoint X) {a b : X.IdealSheafData}
    (h : w.idealNorm a ≤ w.idealNorm b) : w.idealNorm (a ⊔ b) = w.idealNorm b := by
  rw [w.idealNorm_sup, max_eq_right h]

/-- Division by a germ at a point over `w`: let `w'` lie over `w` along `f`, with a map `κ` of function fields that extends the map of local rings. If `|κ(y) s|_{w'} ≤ c` for a germ `s` with `|s|_{w'} > 0`, then `|y|_w ≤ c / |s|_{w'}`, provided `y` has some bound at `w`. -/
theorem NormLE.of_comap_mul [IsIntegral X] [IsIntegral Y] {f : Y ⟶ X} {w : BethPoint Y}
    {κ : X.functionField →+* Y.functionField}
    (hκ : κ.comp (algebraMap (X.presheaf.stalk (f w.centre)) X.functionField) =
      (algebraMap (Y.presheaf.stalk w.centre) Y.functionField).comp (f.stalkMap w.centre).hom)
    {y : X.functionField} {c₀ : ℝ} (h₀ : (w.comap f).NormLE y c₀)
    {s : Y.presheaf.stalk w.centre} (hs : 0 < w.seminorm s) {c : ℝ}
    (h : w.NormLE (κ y * algebraMap _ _ s) c) : (w.comap f).NormLE y (c / w.seminorm s) := by
  obtain ⟨a', b', hb', hy, -⟩ : ∃ a' b' : X.presheaf.stalk (f w.centre),
      0 < (w.comap f).seminorm b' ∧ y * algebraMap _ X.functionField b' = algebraMap _ _ a' ∧
        (w.comap f).seminorm a' ≤ c₀ * (w.comap f).seminorm b' := h₀
  obtain ⟨A', B', hB', hyA, hA'⟩ := h
  refine ⟨a', b', hb', hy, ?_⟩
  have hκ' (x : X.presheaf.stalk (f w.centre)) : κ (algebraMap _ _ x) =
      algebraMap _ Y.functionField ((f.stalkMap w.centre).hom x) := DFunLike.congr_fun hκ x
  have heq : (f.stalkMap w.centre).hom a' * s * B' = (f.stalkMap w.centre).hom b' * A' := by
    refine IsFractionRing.injective (Y.presheaf.stalk w.centre) Y.functionField ?_
    simp only [map_mul]
    rw [← hκ', ← hκ', ← hy, ← hyA, map_mul]
    ring
  have hn := congrArg w.seminorm heq
  simp only [map_mul] at hn
  change w.seminorm ((f.stalkMap w.centre).hom a') ≤
    c / w.seminorm s * w.seminorm ((f.stalkMap w.centre).hom b')
  have hs' := hs.ne'
  refine le_of_mul_le_mul_right ?_ (mul_pos hs hB')
  calc w.seminorm ((f.stalkMap w.centre).hom a') * (w.seminorm s * w.seminorm B')
      = w.seminorm ((f.stalkMap w.centre).hom b') * w.seminorm A' := by rw [← hn]; ring
    _ ≤ w.seminorm ((f.stalkMap w.centre).hom b') * (c * w.seminorm B') :=
        mul_le_mul_of_nonneg_left hA' (apply_nonneg _ _)
    _ = c / w.seminorm s * w.seminorm ((f.stalkMap w.centre).hom b') *
          (w.seminorm s * w.seminorm B') := by field_simp

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- Proposition 11.1.5(3) for invariance: the sum of two invariant ideals is invariant. -/
theorem IsInvariant.sup {I J : A.X.IdealSheafData} (hI : A.IsInvariant I) (hJ : A.IsInvariant J) :
    A.IsInvariant (I ⊔ J) := fun x => by
  change IsGradedBy _ ((I.ideal _ ⊔ J.ideal _).toAddSubgroup.map _)
  rw [Submodule.sup_toAddSubgroup, AddSubgroup.map_sup]
  exact (hI x).sup (hJ x)

/-- Proposition 11.1.5(3) for invariance: the product of two invariant ideals is invariant. -/
theorem IsInvariant.mul {I J : A.X.IdealSheafData} (hI : A.IsInvariant I) (hJ : A.IsInvariant J) :
    A.IsInvariant (I * J) := fun x => by
  change IsGradedBy _ ((I.ideal _ * J.ideal _).toAddSubgroup.map _)
  exact isGradedBy_map_mul A.mul_mem_weight _ (hI x) (hJ x)

/-- Proposition 11.1.5(3) for invariance: every power of an invariant ideal is invariant. -/
theorem IsInvariant.pow {J : A.X.IdealSheafData} (hJ : A.IsInvariant J) :
    ∀ n : ℕ, A.IsInvariant (J ^ n)
  | 0 => by
    rw [pow_zero]
    exact A.isStable_top.1
  | n + 1 => by
    rw [pow_succ]
    exact (hJ.pow n).mul hJ

variable (A) in
/-- The bound of a stable ideal with the constant `c` in place of `|J|_w`: `|θ_{i,m}(f)|_w Λ_i^m ≤ c` for every germ `f` of `J` at the centre of `w` and every `m ≥ 0`. -/
def CoeffBound (i : Fin A.chainLength) (w : A.Link) (J : A.X.IdealSheafData) (c : ℝ) : Prop :=
  ∀ f ∈ stalkIdeal J w.centre, ∀ m : ℕ,
    w.NormLE (coeff m (A.flow i (algebraMap _ _ f))) (c / A.radius i ^ m)

/-- A stable ideal `J` has the bound with the constant `|J|_w`. -/
theorem IsStable.coeffBound {J : A.X.IdealSheafData} (hJ : A.IsStable J) (i : Fin A.chainLength)
    (w : A.Link) (hw : w.centre ∈ A.Dom i) : A.CoeffBound i w J (w.idealNorm J) :=
  fun _ hf m => hJ.normLE_coeff i w hw hf m

/-- The unit ideal has the bound with the constant `1`, by condition (C2). -/
theorem coeffBound_top (i : Fin A.chainLength) (w : A.Link) (hw : w.centre ∈ A.Dom i) :
    A.CoeffBound i w ⊤ 1 :=
  fun f _ m => A.flow_bounded i w hw f m

namespace CoeffBound

variable {i : Fin A.chainLength} {w : A.Link} {I J : A.X.IdealSheafData} {c c' : ℝ}

theorem nonneg (h : A.CoeffBound i w J c) : 0 ≤ c := by
  have h0 := (h 0 (zero_mem _) 0).nonneg
  rwa [pow_zero, div_one] at h0

theorem mono (h : A.CoeffBound i w J c) (hc : c ≤ c') : A.CoeffBound i w J c' :=
  fun f hf m => (h f hf m).mono (div_le_div_of_nonneg_right hc (pow_nonneg (A.radius_pos i).le m))

theorem sup (hI : A.CoeffBound i w I c) (hJ : A.CoeffBound i w J c) :
    A.CoeffBound i w (I ⊔ J) c := by
  intro f hf m
  rw [stalkIdeal_sup, Submodule.mem_sup] at hf
  obtain ⟨g, hg, h, hh, rfl⟩ := hf
  simpa only [map_add] using (hI g hg m).add (hJ h hh m)

theorem mul (hI : A.CoeffBound i w I c) (hJ : A.CoeffBound i w J c') :
    A.CoeffBound i w (I * J) (c * c') := by
  intro f hf m
  rw [stalkIdeal_mul] at hf
  have hc := mul_nonneg hI.nonneg hJ.nonneg
  refine Submodule.mul_induction_on hf
    (C := fun f => w.NormLE (coeff m (A.flow i (algebraMap _ _ f))) (c * c' / A.radius i ^ m))
    (fun g hg h hh => ?_) (fun x y hx hy => by simpa only [map_add] using hx.add hy)
  simp only [map_mul]
  rw [coeff_mul]
  refine BethPoint.NormLE.sum (div_nonneg hc (pow_nonneg (A.radius_pos i).le _)) fun p hp => ?_
  convert (hI g hg p.1).mul (hJ h hh p.2) using 1
  have hp' : p.1 + p.2 = m := by simpa using hp
  rw [← hp', pow_add]
  ring

theorem pow (h : A.CoeffBound i w J c) (hw : w.centre ∈ A.Dom i) :
    ∀ n : ℕ, A.CoeffBound i w (J ^ n) (c ^ n)
  | 0 => by
    rw [pow_zero, pow_zero]
    exact coeffBound_top i w hw
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (h.pow hw n).mul h

theorem sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {J : ι → A.X.IdealSheafData}
    (h : ∀ l ∈ s, A.CoeffBound i w (J l) c) : A.CoeffBound i w (s.sup' hs J) c :=
  Finset.sup'_induction hs J (p := fun J => A.CoeffBound i w J c)
    (fun _ h₁ _ h₂ => h₁.sup h₂) h

end CoeffBound

namespace CubeFrame

variable {S T : Finset Patching.Var} {C' : A.CubeFrame T} {C : A.CubeFrame S}
  {q : C'.frame.X ⟶ C.frame.X} {κ : C.frame.X.functionField →+* C'.frame.X.functionField}

/-- Each flow of `A_S` is, on the image of `K_S`, a flow of `A_T` with the same radius that fixes the coordinate `t_v` for `v ∈ T \ S`: the flows of the chain of `A` and the translations of `t_u` for `u ∈ S`. Two maps of fields that agree on `K` and the `t_u`, `u ∈ S`, agree on `K_S`. -/
theorem Restricts.exists_flow_eq (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) C.frame.X.functionField) =
      (algebraMap (C'.frame.X.presheaf.stalk z) C'.frame.X.functionField).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (i : Fin C.frame.chainLength) :
    ∃ j, C'.frame.radius j = C.frame.radius i ∧
      (∀ x, C'.frame.flow j (κ x) = PowerSeries.map κ (C.frame.flow i x)) ∧
      C'.frame.flow j (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord v)) =
        PowerSeries.C (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord v)) ∧
      ∀ z, InDom C.frame.flowDomain i (q z) → InDom C'.frame.flowDomain j z := by
  have hι := hq.comp_ι hκ
  have hιg (g : A.X.functionField) : κ (C.ι g) = C'.ι g := DFunLike.congr_fun hι g
  have hcoord := hq.map_coord hκ
  obtain ⟨h, hproj, -, -⟩ := hq
  obtain ⟨i, rfl⟩ : ∃ i', Fin.cast C.chainLength_eq.symm i' = i :=
    ⟨Fin.cast C.chainLength_eq i, by simp⟩
  induction i using Fin.addCases with
  | left i =>
    refine ⟨Fin.cast C'.chainLength_eq.symm (Fin.castAdd T.card i), by
      rw [C.radius_eq, C'.radius_eq], fun x => DFunLike.congr_fun
        (RingHom.eq_of_eqOn_of_field_closure_eq_top C.closure_eq_top
          (f := (C'.frame.flow _).comp κ) (g := (PowerSeries.map κ).comp (C.frame.flow _)) ?_) x,
      C'.flow_coord i v,
      fun z hz => (C'.inDom_castAdd_iff i z).2 (by
        rw [← hproj, Scheme.Hom.comp_apply]; exact (C.inDom_castAdd_iff i (q z)).1 hz)⟩
    rintro _ (⟨g, rfl⟩ | ⟨u, rfl⟩) <;> simp only [RingHom.comp_apply]
    · rw [hιg, C'.flow_map, C.flow_map, ← RingHom.comp_apply (PowerSeries.map κ),
        ← PowerSeries.map_comp, hι]
    · rw [hcoord u (h u.2), C'.flow_coord i ⟨u, h u.2⟩, C.flow_coord, PowerSeries.map_C,
        hcoord u (h u.2)]
  | right l =>
    obtain ⟨s, rfl⟩ := C.order.surjective l
    refine ⟨Fin.cast C'.chainLength_eq.symm (Fin.natAdd A.chainLength (C'.order ⟨s, h s.2⟩)),
      by rw [C.translation_radius, C'.translation_radius], fun x => DFunLike.congr_fun
        (RingHom.eq_of_eqOn_of_field_closure_eq_top C.closure_eq_top
          (f := (C'.frame.flow _).comp κ) (g := (PowerSeries.map κ).comp (C.frame.flow _)) ?_) x,
      ?_, fun z _ => C'.inDom_translation _ z⟩
    · rintro _ (⟨g, rfl⟩ | ⟨u, rfl⟩) <;> simp only [RingHom.comp_apply]
      · rw [hιg, C'.translation_map, C.translation_map, PowerSeries.map_C, hιg]
      · rw [hcoord u (h u.2), C'.translation_coord, C.translation_coord, map_add,
          PowerSeries.map_C, hcoord u (h u.2)]
        by_cases hus : (u : Patching.Var) = s
        · simp [Subtype.ext_iff, hus]
        · simp [Subtype.ext_iff, hus]
    · rw [C'.translation_coord, ite_eq_right fun hvs => hv (by rw [hvs]; exact s.2), add_zero]

/-- The coefficient ideals `Ξ_n = (Ξ : t_v^n) ∩ 𝒪_{X_S}` of an invariant ideal `Ξ` of `X_T` are invariant. On the torus stable affine open set `U = U_x × 𝔸^S` of `A_S`, whose preimage under `q` is the torus stable affine open set `V` of `A_T` at a point over `x`, a section `g` lies in `Ξ_n` exactly when `q^* g t_v^n` lies in `Ξ`. The map `F ↦ κ(F) t_v^n` sends the weight `(ℓ, a)` of `K_S` to the weight `(ℓ, a' + n e_v)` of `K_T`, where `a'` extends `a` by `0`, and the sections of `Ξ` on `V` are graded. -/
theorem Restricts.isInvariant_coeffIdeal (hq : C'.Restricts C q) (v : T)
    {Ξ : C'.frame.X.IdealSheafData} (hΞ : C'.frame.IsInvariant Ξ) (n : ℕ) :
    C.frame.IsInvariant (coeffIdeal q (C'.coord v) Ξ n) := by
  classical
  have : IsAffineHom q := hq.isAffineHom
  obtain ⟨hST, hproj, -, κ, hκ⟩ := id hq
  intro x
  have hz : C'.proj (C'.lift C.proj (fun _ => 0) x) = C.proj x := by
    rw [← Scheme.Hom.comp_apply, C'.lift_proj]
  set z := C'.lift C.proj (fun _ => 0) x
  have hVU : (C'.frame.stableOpen z : C'.frame.X.Opens) =
      q ⁻¹ᵁ (C.frame.stableOpen x : C.frame.X.Opens) := by
    rw [C'.stableOpen_eq, C.stableOpen_eq, hz, ← Scheme.Hom.comp_preimage, hproj]
  have hzV : z ∈ (C'.frame.stableOpen z : C'.frame.X.Opens) := C'.frame.mem_stableOpen z
  have hqz : q z ∈ (C.frame.stableOpen x : C.frame.X.Opens) := hVU.le hzV
  have hgerm (r : Γ(C.frame.X, (C.frame.stableOpen x : C.frame.X.Opens))) :
      C'.frame.X.presheaf.germ _ z hzV ((q.appLE _ _ hVU.le).hom r) =
        (q.stalkMap z).hom (C.frame.X.presheaf.germ _ (q z) hqz r) :=
    (C'.frame.X.presheaf.germ_res_apply (homOfLE hVU.le) z hzV _).trans
      (Scheme.Hom.germ_stalkMap_apply q _ z hqz r).symm
  have hs (r : Γ(C.frame.X, (C.frame.stableOpen x : C.frame.X.Opens))) :
      sectionsToFunctionField _ z hzV ((q.appLE _ _ hVU.le).hom r) =
        κ (sectionsToFunctionField _ x (C.frame.mem_stableOpen x) r) := by
    have : Nonempty (C.frame.stableOpen x : C.frame.X.Opens) := ⟨⟨x, C.frame.mem_stableOpen x⟩⟩
    rw [sectionsToFunctionField_apply _ x, ← sectionsToFunctionField_apply _ (q z) hqz]
    simp only [sectionsToFunctionField, RingHom.comp_apply]
    rw [hgerm]
    exact (DFunLike.congr_fun (hκ z) _).symm
  have hτ : sectionsToFunctionField _ z hzV
      (C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord v)) =
        C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord v) := by
    simp only [sectionsToFunctionField, RingHom.comp_apply]
    rw [TopCat.Presheaf.germ_res_apply]
    have : Nonempty (⊤ : C'.frame.X.Opens) := ⟨⟨z, trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField _ _ _
  have hτn : C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord v) ^ n ∈
      C'.frame.weight (C'.weightEquiv.symm (0, fun u => if u = v then (n : ℤ) else 0)) := by
    refine (C'.mem_weight_iff _ _ _).2 ⟨1, A.one_mem_weight, ?_⟩
    rw [map_one, one_mul, Finset.prod_eq_single v (fun u _ hu => by simp [hu]) (by simp)]
    simp
  let ψ : C.frame.X.functionField →+ C'.frame.X.functionField :=
    (AddMonoidHom.mulRight
      (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord v) ^ n)).comp
        κ.toAddMonoidHom
  have hψ (y : C.frame.X.functionField) : ψ y =
      κ y * C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord v) ^ n := rfl
  obtain ⟨e, he, heψ⟩ : ∃ e : (Fin C.frame.rank → ℤ) → (Fin C'.frame.rank → ℤ),
      Function.Injective e ∧ ∀ μ, ∀ y ∈ C.frame.weight μ, ψ y ∈ C'.frame.weight (e μ) := by
    refine ⟨fun μ => C'.weightEquiv.symm ((C.weightEquiv μ).1,
        fun u => if hu : (u : Patching.Var) ∈ S then (C.weightEquiv μ).2 ⟨u, hu⟩ else 0) +
      C'.weightEquiv.symm (0, fun u => if u = v then (n : ℤ) else 0), fun μ₁ μ₂ h => ?_,
      fun μ y hy => ?_⟩
    · have h' := C'.weightEquiv.symm.injective (add_right_cancel h)
      have h1 : (C.weightEquiv μ₁).1 = (C.weightEquiv μ₂).1 := by simpa using congrArg Prod.fst h'
      refine C.weightEquiv.injective (Prod.ext h1 (funext fun s => ?_))
      have := congrFun (congrArg Prod.snd h') ⟨s, hST s.2⟩
      simpa using this
    · rw [← C.weightEquiv.symm_apply_apply μ] at hy
      rw [hψ]
      exact C'.frame.mul_mem_weight _ _ _ _ (hq.map_mem_weight hκ _ _ hy) hτn
  have hEq : ((coeffIdeal q (C'.coord v) Ξ n).ideal (C.frame.stableOpen x)).toAddSubgroup.map
      (sectionsToFunctionField _ x (C.frame.mem_stableOpen x)).toAddMonoidHom =
        (sectionsToFunctionField _ x (C.frame.mem_stableOpen x)).range.toAddSubgroup ⊓
          ((Ξ.ideal (C'.frame.stableOpen z)).toAddSubgroup.map
            (sectionsToFunctionField _ z hzV).toAddMonoidHom).comap ψ := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨⟨g, rfl⟩, _, (mem_coeffIdeal q (C'.coord v) Ξ n hVU).1 hg, ?_⟩
      change sectionsToFunctionField _ z hzV (_ * _) = ψ _
      rw [map_mul, map_pow, hτ, hs, hψ]
      rfl
    · rintro ⟨⟨g, rfl⟩, h, hh, hhg⟩
      refine ⟨g, (mem_coeffIdeal q (C'.coord v) Ξ n hVU).2 ?_, rfl⟩
      have hh' : sectionsToFunctionField _ z hzV h = sectionsToFunctionField _ z hzV
          ((q.appLE _ _ hVU.le).hom g *
            C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord v) ^ n) := by
        rw [map_mul, map_pow, hτ, hs]
        exact hhg
      rw [← sectionsToFunctionField_injective _ z hzV hh']
      exact hh
  change IsGradedBy _ _
  rw [hEq]
  exact isGradedBy_inf_comap C'.frame.independent (C.frame.graded x) (hΞ z) ψ e he heψ

/-- The coefficient ideals `Ξ_n` have their support in the boundary of `A_S` if `Ξ` has its support in the boundary of `A_T`: `Ξ 𝒪_{X_S} ⊆ Ξ_n`, the support of the push forward `Ξ 𝒪_{X_S}` is the closure of the image of the support of `Ξ`, and `q` maps the boundary of `A_T` into the boundary of `A_S`. -/
theorem Restricts.support_coeffIdeal_subset (hq : C'.Restricts C q) (v : T)
    {Ξ : C'.frame.X.IdealSheafData}
    (hΞ : (Ξ.support : Set C'.frame.X) ⊆ C'.frame.boundary.support) (n : ℕ) :
    ((coeffIdeal q (C'.coord v) Ξ n).support : Set C.frame.X) ⊆ C.frame.boundary.support := by
  have : IsAffineHom q := hq.isAffineHom
  have hle : Ξ.map q ≤ coeffIdeal q (C'.coord v) Ξ n :=
    Scheme.IdealSheafData.map_mono q (Scheme.IdealSheafData.le_def.2 fun U g hg =>
      mem_colonIdeal.2 (Ideal.mul_mem_right _ _ hg))
  intro y hy
  have hy' : y ∈ (Ξ.map q).support := Scheme.IdealSheafData.support_antitone hle hy
  rw [Scheme.IdealSheafData.support_map, ← SetLike.mem_coe,
    TopologicalSpace.Closeds.coe_closure] at hy'
  refine closure_minimal ?_ C.frame.boundary.support.isClosed hy'
  rintro _ ⟨z, hz, rfl⟩
  have hz' := hΞ hz
  rw [SetLike.mem_coe, ← stalkIdeal_ne_top_iff, hq.stalkIdeal_boundary] at hz'
  rw [SetLike.mem_coe, ← stalkIdeal_ne_top_iff]
  intro h
  exact hz' (by rw [pullbackIdealAt, h, Ideal.map_top])

/-- The bound of the coefficient ideal `Ξ_n` at a point `u` over `w` with `|t_v|_u = σ`: for a germ `g` of `Ξ_n` at the centre of `w`, `|θ_{i,m}(g)|_w Λ_i^m ≤ |Ξ|_u / σ^n`, if `σ > 0` or `n = 0`. The germ `q^* g t_v^n` lies in `Ξ`, a flow `θ'` of `A_T` with the same radius restricts to `θ_i` and fixes `t_v`, so `θ'_m(q^* g t_v^n) = κ(θ_{i,m}(g)) t_v^n`, and stability of `Ξ` at `u` bounds it by `|Ξ|_u Λ_i^{-m}`. -/
theorem Restricts.normLE_coeff_coeffIdeal (hq : C'.Restricts C q) {v : T}
    (hv : (v : Patching.Var) ∉ S) {Ξ : C'.frame.X.IdealSheafData} (hΞ : C'.frame.IsStable Ξ)
    (n : ℕ) (i : Fin C.frame.chainLength) {u : C'.frame.Link} {w : BethPoint C.frame.X}
    (hw : u.toBethPoint.LiesOver q w) (hu : 0 < C'.coordNorm v u ∨ n = 0)
    (hwd : w.centre ∈ C.frame.Dom i) {g : C.frame.X.presheaf.stalk w.centre}
    (hg : g ∈ stalkIdeal (coeffIdeal q (C'.coord v) Ξ n) w.centre) (m : ℕ) :
    w.NormLE (coeff m (C.frame.flow i (algebraMap _ _ g)))
      (u.idealNorm Ξ / C'.coordNorm v u ^ n / C.frame.radius i ^ m) := by
  obtain rfl := hw.eq_comap
  obtain ⟨-, -, -, κ, hκ⟩ := id hq
  obtain ⟨j, hr, hflow, hτ, hdom⟩ := hq.exists_flow_eq hκ hv i
  have hσ : 0 < u.seminorm (C'.frame.X.presheaf.germ ⊤ u.centre trivial (C'.coord v) ^ n) := by
    rw [map_pow]
    rcases hu with h | rfl
    · exact pow_pos h n
    · rw [pow_zero]
      exact one_pos
  have ht : algebraMap _ C'.frame.X.functionField
      (C'.frame.X.presheaf.germ ⊤ u.centre trivial (C'.coord v)) =
        C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord v) := by
    have : Nonempty (⊤ : C'.frame.X.Opens) := ⟨⟨u.centre, trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField _ _ _
  have hg' : algebraMap _ C'.frame.X.functionField ((q.stalkMap u.centre).hom g) =
      κ (algebraMap _ _ g) := (DFunLike.congr_fun (hκ u.centre) g).symm
  have hb := hΞ.normLE_coeff j u (hdom u.centre hwd)
    (mul_pow_mem_stalkIdeal_of_mem_coeffIdeal q (C'.coord v) Ξ n u.centre hg) m
  rw [map_mul, hg', map_pow, ht, map_mul, map_pow, hflow, hτ, ← map_pow, coeff_mul_C,
    coeff_map, hr] at hb
  have h₀ : (u.toBethPoint.comap q).NormLE (coeff m (C.frame.flow i (algebraMap _ _ g)))
      (1 / C.frame.radius i ^ m) := C.frame.flow_bounded i (restrictLink hq u) hwd g m
  have := BethPoint.NormLE.of_comap_mul (hκ u.centre) h₀ hσ (c := u.idealNorm Ξ / C.frame.radius i ^ m)
    (by rwa [map_pow, ht])
  convert this using 1
  rw [map_pow, div_right_comm]
  rfl

/-- The coefficient ideal `Ξ_n` has the bound with the constant `|Ξ|_u / |t_v|_u^n` at every point `u` over `w`, if `|t_v|_u > 0` or `n = 0`. -/
theorem Restricts.coeffBound_coeffIdeal (hq : C'.Restricts C q) {v : T}
    (hv : (v : Patching.Var) ∉ S) {Ξ : C'.frame.X.IdealSheafData} (hΞ : C'.frame.IsStable Ξ)
    (n : ℕ) (i : Fin C.frame.chainLength) {u : C'.frame.Link} {w : C.frame.Link}
    (hw : u.toBethPoint.LiesOver q w.toBethPoint) (hu : 0 < C'.coordNorm v u ∨ n = 0)
    (hwd : w.centre ∈ C.frame.Dom i) :
    C.frame.CoeffBound i w (coeffIdeal q (C'.coord v) Ξ n) (u.idealNorm Ξ / C'.coordNorm v u ^ n) :=
  fun _ hg m => hq.normLE_coeff_coeffIdeal hv hΞ n i hw hu hwd hg m

/-- The third step of P2 (slice gluing, Question 11.3.5): for `T = S ⊔ {v}` with `v ∉ S`, a stable ideal `Ξ = ∑_{i ≤ K} Ξ_i 𝒪 t_v^i` of `X_T` and stable ideals `a`, `b` of `A_S`, the cleared substitution `r = ∑_{i ≤ K} Ξ_i^N a^{M i} b'^{M (K - i)}` with `b' = a + b` is stable on `A_S`. The coefficient ideals `Ξ_i` need not be stable. On the slice `|a|_w ≤ |b|_w`, where `|b'|_w = |b|_w` (`BethPoint.idealNorm_sup_of_le`). -/
theorem Restricts.isStable_sliceIdeal (hq : C'.Restricts C q) {v : T}
    (hv : (v : Patching.Var) ∉ S) {Ξ : C'.frame.X.IdealSheafData} (hΞ : C'.frame.IsStable Ξ)
    {a b : C.frame.X.IdealSheafData} (ha : C.frame.IsStable a) (hb : C.frame.IsStable b)
    (M N : ℕ) {K : ℕ} (hK : Ξ = C'.reesIdeal q v (coeffIdeal q (C'.coord v) Ξ) K) :
    C.frame.IsStable (sliceIdeal (coeffIdeal q (C'.coord v) Ξ) a (a ⊔ b) M N K) := by
  have hab := ha.sup hb
  have hmul {I J : C.frame.X.IdealSheafData} (hI : (I.support : Set C.frame.X) ⊆
      C.frame.boundary.support) (hJ : (J.support : Set C.frame.X) ⊆ C.frame.boundary.support) :
      ((I * J).support : Set C.frame.X) ⊆ C.frame.boundary.support := by
    simp only [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup,
      Set.union_subset_iff]
    exact ⟨hI, hJ⟩
  have hpow {J : C.frame.X.IdealSheafData} (hJ : (J.support : Set C.frame.X) ⊆
      C.frame.boundary.support) : ∀ p : ℕ,
      ((J ^ p).support : Set C.frame.X) ⊆ C.frame.boundary.support := by
    intro p
    induction p with
    | zero =>
      rw [pow_zero]
      exact C.frame.isStable_top.2.1
    | succ p ih =>
      rw [pow_succ]
      exact hmul ih hJ
  refine ⟨Finset.sup'_induction _ _ (fun _ h₁ _ h₂ => h₁.sup h₂) fun l _ =>
      (((hq.isInvariant_coeffIdeal v hΞ.1 l).pow N).mul (ha.1.pow _)).mul (hab.1.pow _),
    Finset.sup'_induction _ _ (p := fun J : C.frame.X.IdealSheafData => (J.support : Set C.frame.X) ⊆ C.frame.boundary.support)
      (fun _ h₁ _ h₂ y hy => h₁ (Scheme.IdealSheafData.support_antitone le_sup_left hy))
      fun l _ => hmul (hmul (hpow (hq.support_coeffIdeal_subset v hΞ.2.1 l) N)
        (hpow ha.2.1 _)) (hpow hab.2.1 _),
    OnDomain.of_mem fun i w hwd f hf m _ => ?_⟩
  refine CoeffBound.sup' _ (fun l hl => ?_) f hf m
  have hlK : l ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  obtain ⟨σ, hσ₀, hσ₁, hσl, hle⟩ := exists_slice_radius
    (fun j => w.idealNorm_nonneg (coeffIdeal q (C'.coord v) Ξ j)) (w.idealNorm_nonneg a)
    (w.idealNorm_mono le_sup_left : w.idealNorm a ≤ w.idealNorm (a ⊔ b)) (M := M) (N := N) hlK
  obtain ⟨u, hu, rfl⟩ := hq.exists_liesOver_coordNorm_eq w hv hσ₀ hσ₁
  have hΞu : u.idealNorm Ξ = (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
      fun j => w.idealNorm (coeffIdeal q (C'.coord v) Ξ j) * C'.coordNorm v u ^ j := by
    conv_lhs => rw [hK]
    exact C'.idealNorm_reesIdeal v _ K hu
  refine ((((hq.coeffBound_coeffIdeal hv hΞ l i hu hσl hwd).pow hwd N).mul
    ((ha.coeffBound i w hwd).pow hwd _)).mul ((hab.coeffBound i w hwd).pow hwd _)).mono ?_
  rw [hΞu, w.idealNorm_sliceIdeal]
  exact hle

end CubeFrame

namespace FrameSystem

open Patching

variable {p : ℕ} (G : A.FrameSystem p)

/-- The stability step of P2 on the cube frames of `G(A)`: for `v ∉ S`, a stable ideal `Ξ = ∑_{i ≤ K} Ξ_i 𝒪 t_v^i` of `X_{S ⊔ {v}}` and stable ideals `a`, `b` of `A_S`, the cleared substitution `r = ∑_{i ≤ K} Ξ_i^N a^{M i} b'^{M (K - i)}` with `b' = a + b` is stable on `A_S`. -/
theorem isStable_sliceIdeal {S : Finset Var} {v : Var} (hv : v ∉ S)
    {Ξ : (G.cube (insert v S)).frame.X.IdealSheafData}
    (hΞ : (G.cube (insert v S)).frame.IsStable Ξ) {a b : (G.cube S).frame.X.IdealSheafData}
    (ha : (G.cube S).frame.IsStable a) (hb : (G.cube S).frame.IsStable b) (M N : ℕ) {K : ℕ}
    (hK : Ξ = (G.cube (insert v S)).reesIdeal (G.cubeMap (Finset.subset_insert v S))
      ⟨v, Finset.mem_insert_self v S⟩ (coeffIdeal (G.cubeMap (Finset.subset_insert v S))
        ((G.cube (insert v S)).coord ⟨v, Finset.mem_insert_self v S⟩) Ξ) K) :
    (G.cube S).frame.IsStable (sliceIdeal (coeffIdeal (G.cubeMap (Finset.subset_insert v S))
      ((G.cube (insert v S)).coord ⟨v, Finset.mem_insert_self v S⟩) Ξ) a (a ⊔ b) M N K) :=
  (G.restricts_cubeMap (Finset.subset_insert v S)).isStable_sliceIdeal hv hΞ ha hb M N hK

end FrameSystem

end LinkFrame

end Singularity
