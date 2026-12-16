/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Singularity.Algebra.RegularLocalization
import Singularity.Control.BoundaryValuation
import Singularity.Control.LogChartFlat
import Singularity.Control.LogChartLocalize

/-!
# Log regularity of a local ring of a polynomial ring

Let `R` be a Noetherian local ring with a log chart `C` for an ideal `P`: a toric monoid `Q ⊆ ℤ^r` and monomials `e^a ∈ R`. Suppose `R` contains a field `𝕜` with only one ring map to each ring, as `𝔽_p` or `ℚ`. Let `B = R[X_w : w ∈ W][X_1, …, X_m]` with `W` finite, and let `R'` be the localization of `B` at a prime `𝔓` that lies over the maximal ideal of `R` and contains `X_1, …, X_m`. This file shows that `R'` is log regular for every ideal `P'` with `√P' = √(P R' · X_1 ⋯ X_m)`, with the monoid `Q × ℕ^m ⊆ ℤ^(r + m)` and the monomials `e^(a, b) = e^a X^b` (`LogChart.cubeChart`).

This is the algebraic core of Statement P(a2) of Volume 10 of the handbook (the paragraph after Proposition 11.3.2): the smooth base change `Y_T → Y` of a cube frame preserves log regularity, with the coordinates `t_v`, `v ∈ T \ S`, through the point added to the boundary.

The chart comes from `LogChart.ofFlat`.

* `Q × ℕ^m` is a toric monoid, with interior element `(a₀, 1, …, 1)` for an interior element `a₀` of `Q` (`isToricMonoid_prodOrthant`, `isInteriorElement_prodOrthant`).
* The map `𝕜[Q × ℕ^m] → B` is `𝕜[Q][X_1, …, X_m] → R[X_W][X_1, …, X_m]`, the polynomial map of the flat map `𝕜[Q] → R → R[X_W]` (`LogChart.flat_monoMap`). It is flat as a base change (`LogChart.flat_cubeMonoMap`), and so is its composite with the localization `B → R'`.
* The monomials `e^(a, b)`, `(a, b) ≠ 0`, generate the ideal `I_Q B + (X_1, …, X_m)` (`LogChart.span_cubeMonoMap_eq`), and `B / (I_Q B + (X)) ≅ (R / I_Q)[X_W]` (`LogChart.cubeQuotientEquiv`), a regular ring since `R / I_Q` is regular local. So the boundary quotient of `R'` is a local ring of a regular ring.

## Main definitions

* `Singularity.prodOrthant Q m`: the monoid `Q × ℕ^m ⊆ ℤ^(r + m)`.
* `LogChart.cubeMonoMap`: the ring map `𝕜[Q × ℕ^m] → R[X_W][X_1, …, X_m]`, `e^(a, b) ↦ e^a X^b`.
* `LogChart.cubeChart`: the log chart of `R'`.

## Main results

* `Singularity.isToricMonoid_prodOrthant`: `Q × ℕ^m` is a toric monoid.
* `LogChart.flat_cubeMonoMap`: `R[X_W][X_1, …, X_m]` is flat over `𝕜[Q × ℕ^m]`.
* `LogChart.isRegularLocalRing_cubeQuotient`: the boundary quotient of `R'` is a regular local ring.
* `LogChart.cubeChart_mono_inl`: the chart of `R'` has the monomials `e^a` of `C` on `Q × 0`.
* `LogChart.exists_logChart_localization_mvPolynomial`: such a localization has a log chart whose monomials are the images of the products `e^c G` of a monomial of `C` and a monomial `G` in the `X_v`.
* `LogChart.isLogRegular_localization_mvPolynomial`: the localization of `R[X_v : v ∈ n]`, `n` finite, at a prime over the maximal ideal of `R` is log regular for every ideal with the radical of `P R' · ∏_v X_v`. The variables in the prime are the `X_1, …, X_m` of `LogChart.cubeChart`, and the others are units.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

universe u

open IsLocalRing AddMonoidAlgebra

section Monoid

variable {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (m : ℕ)

/-- The monoid `Q × ℕ^m ⊆ ℤ^(r + m)`: the vectors whose first `r` entries form an element of `Q` and whose last `m` entries are non-negative. -/
def prodOrthant : AddSubmonoid (Fin (r + m) → ℤ) where
  carrier := {x | (fun i => x (Fin.castAdd m i)) ∈ Q ∧ ∀ j, 0 ≤ x (Fin.natAdd r j)}
  add_mem' hx hy := ⟨Q.add_mem hx.1 hy.1, fun j => add_nonneg (hx.2 j) (hy.2 j)⟩
  zero_mem' := ⟨Q.zero_mem, fun _ => le_rfl⟩

variable {Q m}

theorem mem_prodOrthant {x : Fin (r + m) → ℤ} :
    x ∈ prodOrthant Q m ↔ (fun i => x (Fin.castAdd m i)) ∈ Q ∧ ∀ j, 0 ≤ x (Fin.natAdd r j) :=
  Iff.rfl

theorem append_mem_prodOrthant {a : Fin r → ℤ} {b : Fin m → ℤ} :
    Fin.append a b ∈ prodOrthant Q m ↔ a ∈ Q ∧ ∀ j, 0 ≤ b j := by
  simp [mem_prodOrthant]

/-- The isomorphism `Q × ℕ^m ≅ ℕ^m × Q`, with `ℕ^m` written as the exponents `Fin m →₀ ℕ` of monomials. -/
noncomputable def prodOrthantEquiv : prodOrthant Q m ≃+ (Fin m →₀ ℕ) × Q where
  toFun x := (Finsupp.equivFunOnFinite.symm fun j => (x.1 (Fin.natAdd r j)).toNat,
    ⟨fun i => x.1 (Fin.castAdd m i), (mem_prodOrthant.1 x.2).1⟩)
  invFun p := ⟨Fin.append p.2.1 fun j => (p.1 j : ℤ),
    append_mem_prodOrthant.2 ⟨p.2.2, fun _ => Int.natCast_nonneg _⟩⟩
  left_inv x := by
    refine Subtype.ext (funext fun i => ?_)
    induction i using Fin.addCases with
    | left i => simp
    | right j => simp [(mem_prodOrthant.1 x.2).2 j]
  right_inv p := Prod.ext (Finsupp.ext fun j => by simp) (Subtype.ext (funext fun i => by simp))
  map_add' x y := Prod.ext (Finsupp.ext fun j => by simp [Int.toNat_add ((mem_prodOrthant.1 x.2).2 j) ((mem_prodOrthant.1 y.2).2 j)])
    (Subtype.ext rfl)

theorem prodOrthantEquiv_symm_apply_coe (p : (Fin m →₀ ℕ) × Q) :
    ((prodOrthantEquiv.symm p : prodOrthant Q m) : Fin (r + m) → ℤ) =
      Fin.append (p.2 : Fin r → ℤ) fun j => (p.1 j : ℤ) :=
  rfl

/-- The map `ℤ^r × ℤ^m → ℤ^(r + m)`, `(a, b) ↦ (a, b)`. -/
def appendHom : (Fin r → ℤ) × (Fin m → ℤ) →+ (Fin (r + m) → ℤ) where
  toFun p := Fin.append p.1 p.2
  map_zero' := funext fun i => by induction i using Fin.addCases <;> simp
  map_add' p q := funext fun i => by induction i using Fin.addCases <;> simp

/-- **`Q × ℕ^m` is a toric monoid** when `Q` is: it is isomorphic to `ℕ^m × Q`, so finitely generated; the group it generates contains `(a, 0)` for `a ∈ ℤ^r` and the unit vectors `(0, e_j)`; and it is saturated, since `Q` and `ℕ^m` are. -/
theorem isToricMonoid_prodOrthant (hQ : IsToricMonoid Q) : IsToricMonoid (prodOrthant Q m) where
  fg := by
    have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg _).2 hQ.fg
    have : AddMonoid.FG ((Fin m →₀ ℕ) × Q) := Module.Finite.iff_addMonoid_fg.1 inferInstance
    exact (AddMonoid.fg_iff_addSubmonoid_fg _).1
      (AddMonoid.fg_of_surjective prodOrthantEquiv.symm.toAddMonoidHom
        prodOrthantEquiv.symm.surjective)
  closure_eq_top := by
    classical
    set G := AddSubgroup.closure (prodOrthant Q m : Set (Fin (r + m) → ℤ))
    have h1 : ∀ a, appendHom (a, (0 : Fin m → ℤ)) ∈ G := by
      have hle : (AddSubgroup.closure (Q : Set (Fin r → ℤ))).map
          ((appendHom (m := m)).comp (AddMonoidHom.inl _ _)) ≤ G := by
        rw [AddMonoidHom.map_closure]
        refine AddSubgroup.closure_mono ?_
        rintro _ ⟨a, ha, rfl⟩
        exact append_mem_prodOrthant.2 ⟨ha, fun _ => le_rfl⟩
      intro a
      exact hle (AddSubgroup.mem_map.2 ⟨a, by rw [hQ.closure_eq_top]; exact AddSubgroup.mem_top a, rfl⟩)
    have h2 : ∀ j, appendHom ((0 : Fin r → ℤ), (Pi.single j 1 : Fin m → ℤ)) ∈ G := fun j =>
      AddSubgroup.subset_closure (append_mem_prodOrthant.2 ⟨Q.zero_mem, fun k => by
        dsimp only
        rw [Pi.single_apply]
        split_ifs <;> norm_num⟩)
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x = appendHom ((fun i => x (Fin.castAdd m i)), (0 : Fin m → ℤ)) +
        ∑ j, x (Fin.natAdd r j) • appendHom ((0 : Fin r → ℤ), (Pi.single j 1 : Fin m → ℤ)) := by
      funext i
      induction i using Fin.addCases <;> simp [appendHom, Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact G.add_mem (h1 _) (G.sum_mem fun j _ => G.zsmul_mem (h2 j) _)
  saturated n x hn hx := by
    refine mem_prodOrthant.2
      ⟨hQ.saturated n (fun i => x (Fin.castAdd m i)) hn (mem_prodOrthant.1 hx).1, fun j => ?_⟩
    have h : (0 : ℤ) ≤ n * x (Fin.natAdd r j) := by
      simpa [nsmul_eq_mul] using (mem_prodOrthant.1 hx).2 j
    by_contra hneg
    have : (n : ℤ) * x (Fin.natAdd r j) < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast hn) (not_le.mp hneg)
    exact absurd h (not_le.mpr this)

/-- For an interior element `a₀` of `Q`, the vector `(a₀, 1, …, 1)` is an interior element of `Q × ℕ^m`. -/
theorem isInteriorElement_prodOrthant {a₀ : Fin r → ℤ} (h : IsInteriorElement Q a₀) :
    IsInteriorElement (prodOrthant Q m) (Fin.append a₀ fun _ => 1) := by
  refine ⟨append_mem_prodOrthant.2 ⟨h.1, fun _ => zero_le_one⟩, fun b hb => ?_⟩
  obtain ⟨n₁, hn₁⟩ := h.2 _ (mem_prodOrthant.1 hb).1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j, (b (Fin.natAdd r j)).toNat ≤ N :=
    ⟨∑ j, (b (Fin.natAdd r j)).toNat, fun j =>
      Finset.single_le_sum (f := fun j => (b (Fin.natAdd r j)).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)⟩
  refine ⟨n₁ + N, mem_prodOrthant.2 ⟨?_, fun j => ?_⟩⟩
  · have he : (fun i => ((n₁ + N) • Fin.append a₀ (fun _ => (1 : ℤ)) - b : Fin (r + m) → ℤ)
        (Fin.castAdd m i)) =
        (n₁ • a₀ - fun i => b (Fin.castAdd m i)) + N • a₀ := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Fin.append_left, add_nsmul]
      abel
    rw [he]
    exact Q.add_mem hn₁ (Q.nsmul_mem h.1 _)
  · have h1 := hN j
    have h2 := Int.toNat_of_nonneg ((mem_prodOrthant.1 hb).2 j)
    rw [Pi.sub_apply, Pi.smul_apply, Fin.append_right]
    simp only [nsmul_eq_mul, mul_one, Nat.cast_add]
    omega

end Monoid

namespace LogChart

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P)
  (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R] (W : Type*) (m : ℕ)

/-- **The monomial map of the polynomial ring.** The ring map `𝕜[Q × ℕ^m] → R[X_W][X_1, …, X_m]`, `e^(a, b) ↦ e^a X^b`: the polynomial map of `𝕜[Q] → R → R[X_W]` on `𝕜[Q][X_1, …, X_m] ≅ 𝕜[Q × ℕ^m]`. -/
noncomputable def cubeMonoMap : AddMonoidAlgebra 𝕜 (prodOrthant C.monoid m) →+* (MvPolynomial (Fin m) (MvPolynomial W R)) :=
  (MvPolynomial.map (MvPolynomial.C.comp (C.monoMap 𝕜))).comp
    ((curryAlgEquiv 𝕜 (A := 𝕜) (M := Fin m →₀ ℕ) (N := C.monoid)).toRingHom.comp
      (domCongr 𝕜 𝕜 prodOrthantEquiv).toRingHom)

theorem cubeMonoMap_single_symm (b : Fin m →₀ ℕ) (a : C.monoid) :
    C.cubeMonoMap 𝕜 W m (single (prodOrthantEquiv.symm (b, a)) 1) =
      MvPolynomial.monomial b (MvPolynomial.C (C.mono a)) := by
  have h : C.cubeMonoMap 𝕜 W m (single (prodOrthantEquiv.symm (b, a)) 1) =
      MvPolynomial.map (MvPolynomial.C.comp (C.monoMap 𝕜)) (single b (single a 1)) := by
    simp [cubeMonoMap]
  rw [h]
  exact (MvPolynomial.map_monomial _ b _).trans (by rw [RingHom.comp_apply, monoMap_single_one])

/-- The map `cubeMonoMap` sends `e^x` to `e^a X^b` for `x ↦ (b, a)` under `Q × ℕ^m ≅ ℕ^m × Q`. -/
theorem cubeMonoMap_single (x : prodOrthant C.monoid m) :
    C.cubeMonoMap 𝕜 W m (single x 1) = MvPolynomial.monomial (prodOrthantEquiv x).1
      (MvPolynomial.C (C.mono (prodOrthantEquiv x).2)) := by
  obtain ⟨⟨b, a⟩, rfl⟩ := prodOrthantEquiv.symm.surjective x
  rw [cubeMonoMap_single_symm, AddEquiv.apply_symm_apply]

/-- **`R[X_W][X_1, …, X_m]` is flat over `𝕜[Q × ℕ^m]`.** The map `𝕜[Q] → R → R[X_W]` is flat by Step 1 of Theorem 9.1.4 (`LogChart.flat_monoMap`), so its polynomial map is flat as a base change, and `𝕜[Q × ℕ^m] ≅ 𝕜[Q][X_1, …, X_m]`. -/
theorem flat_cubeMonoMap [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    [IsNoetherianRing R] : (C.cubeMonoMap 𝕜 W m).Flat := by
  have hf : (MvPolynomial.C.comp (C.monoMap 𝕜) :
      AddMonoidAlgebra 𝕜 C.monoid →+* MvPolynomial W R).Flat :=
    (C.flat_monoMap 𝕜).comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let _ : Algebra (AddMonoidAlgebra 𝕜 C.monoid) (MvPolynomial W R) :=
    (MvPolynomial.C.comp (C.monoMap 𝕜)).toAlgebra
  have : Module.Flat (AddMonoidAlgebra 𝕜 C.monoid) (MvPolynomial W R) :=
    RingHom.flat_algebraMap_iff.mp hf
  let _ := MvPolynomial.algebraMvPolynomial (σ := Fin m) (R := AddMonoidAlgebra 𝕜 C.monoid)
    (S := MvPolynomial W R)
  have : Module.Flat (MvPolynomial (Fin m) (AddMonoidAlgebra 𝕜 C.monoid)) (MvPolynomial (Fin m) (MvPolynomial W R)) :=
    Module.Flat.isBaseChange (R := AddMonoidAlgebra 𝕜 C.monoid)
      (S := MvPolynomial (Fin m) (AddMonoidAlgebra 𝕜 C.monoid)) (M := MvPolynomial W R)
      (N := (MvPolynomial (Fin m) (MvPolynomial W R))) (h := Algebra.IsPushout.out)
  have h1 : (MvPolynomial.map (MvPolynomial.C.comp (C.monoMap 𝕜)) :
      MvPolynomial (Fin m) (AddMonoidAlgebra 𝕜 C.monoid) →+* (MvPolynomial (Fin m) (MvPolynomial W R))).Flat :=
    RingHom.flat_algebraMap_iff.mpr this
  exact ((RingHom.Flat.of_bijective (domCongr 𝕜 𝕜 prodOrthantEquiv).bijective).comp
    (RingHom.Flat.of_bijective (curryAlgEquiv 𝕜 (A := 𝕜) (M := Fin m →₀ ℕ)
      (N := C.monoid)).bijective)).comp h1

/-- The ideal `I_Q B + (X_1, …, X_m)` of `B = R[X_W][X_1, …, X_m]`. -/
noncomputable def cubeIdeal : Ideal (MvPolynomial (Fin m) (MvPolynomial W R)) :=
  C.boundaryIdeal.map (MvPolynomial.C.comp MvPolynomial.C) ⊔ Ideal.span (Set.range MvPolynomial.X)

/-- A polynomial minus its constant term lies in the ideal of the variables. -/
theorem sub_C_constantCoeff_mem_span_X {σ S : Type*} [CommRing S] (f : MvPolynomial σ S) :
    f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ S)) := by
  classical
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
  intro s hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact MvPolynomial.mem_support_iff.mp hs (by simp [MvPolynomial.constantCoeff_eq])
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs0
  exact ⟨i, Set.mem_univ _, hi⟩

/-- **The monomials generate `I_Q B + (X)`.** The `e^a X^b`, `(a, b) ≠ 0`, generate the ideal `I_Q B + (X_1, …, X_m)` of `B`: for `b ≠ 0` the monomial lies in `(X)`, for `b = 0` it is `e^a` with `a ≠ 0`, and `X_j = e^(0, e_j)`. -/
theorem span_cubeMonoMap_eq :
    Ideal.span (Set.range fun x : {x : prodOrthant C.monoid m // x ≠ 0} =>
      C.cubeMonoMap 𝕜 W m (single (x : prodOrthant C.monoid m) 1)) = C.cubeIdeal W m := by
  classical
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨⟨b, a⟩, rfl⟩ := prodOrthantEquiv.symm.surjective x
    simp only [cubeMonoMap_single_symm]
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := by
        rintro rfl
        exact hx (by rw [← map_zero prodOrthantEquiv.symm]; rfl)
      refine Ideal.mem_sup_left ?_
      rw [MvPolynomial.monomial_zero', ← RingHom.comp_apply]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩)
    · refine Ideal.mem_sup_right ?_
      rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
      intro s hs
      rw [MvPolynomial.support_monomial] at hs
      split_ifs at hs
      · exact absurd hs (Finset.notMem_empty _)
      · rw [Finset.mem_singleton.mp hs]
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hb
        exact ⟨i, Set.mem_univ _, hi⟩
  · refine sup_le ?_ ?_
    · rw [boundaryIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      refine Ideal.subset_span ⟨⟨prodOrthantEquiv.symm (0, a), fun h => a.2 ?_⟩, ?_⟩
      · have := congrArg (fun x => (prodOrthantEquiv x).2) h
        simpa using this
      · simp only [cubeMonoMap_single_symm, MvPolynomial.monomial_zero', RingHom.comp_apply]
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      refine Ideal.subset_span ⟨⟨prodOrthantEquiv.symm (Finsupp.single j 1, 0), fun h => ?_⟩, ?_⟩
      · have := congrArg (fun x => (prodOrthantEquiv x).1 j) h
        simp at this
      · simp only [cubeMonoMap_single_symm, C.mono_zero, map_one]
        rfl

/-- The map `B → (R / I_Q)[X_W]` that kills `I_Q` and the variables `X_1, …, X_m`. -/
noncomputable def cubeQuotientHom : (MvPolynomial (Fin m) (MvPolynomial W R)) →+* MvPolynomial W (R ⧸ C.boundaryIdeal) :=
  MvPolynomial.eval₂Hom (MvPolynomial.map (Ideal.Quotient.mk C.boundaryIdeal)) fun _ => 0

theorem cubeQuotientHom_surjective : Function.Surjective (C.cubeQuotientHom W m) := by
  intro y
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective y
  exact ⟨MvPolynomial.C p, MvPolynomial.eval₂Hom_C _ _ _⟩

theorem ker_cubeQuotientHom : RingHom.ker (C.cubeQuotientHom W m) = C.cubeIdeal W m := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hX : Ideal.span (Set.range MvPolynomial.X) ≤ RingHom.ker (C.cubeQuotientHom W m) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact MvPolynomial.eval₂Hom_X' _ _ _
    have hsub := sub_C_constantCoeff_mem_span_X f
    have h0 : MvPolynomial.map (Ideal.Quotient.mk C.boundaryIdeal) (MvPolynomial.constantCoeff f) =
        0 := by
      have := hX hsub
      rw [RingHom.mem_ker, map_sub, hf, zero_sub, neg_eq_zero, cubeQuotientHom,
        MvPolynomial.eval₂Hom_C] at this
      exact this
    have hc : MvPolynomial.constantCoeff f ∈ C.boundaryIdeal.map MvPolynomial.C := by
      rw [← Ideal.mk_ker (I := C.boundaryIdeal), ← MvPolynomial.ker_map]
      exact h0
    rw [← sub_add_cancel f (MvPolynomial.C (MvPolynomial.constantCoeff f))]
    refine add_mem (Ideal.mem_sup_right hsub) (Ideal.mem_sup_left ?_)
    rw [← Ideal.map_map]
    exact Ideal.mem_map_of_mem _ hc
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, cubeQuotientHom,
        MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
        map_zero]
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact MvPolynomial.eval₂Hom_X' _ _ _

/-- **`B / (I_Q B + (X)) ≅ (R / I_Q)[X_W]`.** -/
noncomputable def cubeQuotientEquiv : (MvPolynomial (Fin m) (MvPolynomial W R)) ⧸ C.cubeIdeal W m ≃+* MvPolynomial W (R ⧸ C.boundaryIdeal) :=
  (Ideal.quotEquivOfEq (C.ker_cubeQuotientHom W m).symm).trans
    (RingHom.quotientKerEquivOfSurjective (C.cubeQuotientHom_surjective W m))

/-- `B / (I_Q B + (X))` is a regular ring, as a polynomial ring over the regular local ring `R / I_Q` (`LogChart.isRegularLocalRing_quotient_boundaryIdeal`). -/
theorem isRegularRing_cubeQuotient [IsNoetherianRing R] [Finite W] :
    IsRegularRing ((MvPolynomial (Fin m) (MvPolynomial W R)) ⧸ C.cubeIdeal W m) := by
  have := C.isRegularLocalRing_quotient_boundaryIdeal
  have : IsRegularRing (R ⧸ C.boundaryIdeal) :=
    isRegularRing_iff.mpr fun p _ => Singularity.Algebra.isRegularLocalRing_localization p
  exact IsRegularRing.of_ringEquiv (C.cubeQuotientEquiv W m).symm

variable {W m} {R' : Type*} [CommRing R'] [IsLocalRing R'] [Algebra (MvPolynomial (Fin m) (MvPolynomial W R)) R'] (𝔓 : Ideal (MvPolynomial (Fin m) (MvPolynomial W R))) [𝔓.IsPrime]
  [IsLocalization.AtPrime R' 𝔓]

variable (W) in
/-- The composite `𝕜[Q × ℕ^m] → B → R'`. -/
noncomputable abbrev cubeMap : AddMonoidAlgebra 𝕜 (prodOrthant C.monoid m) →+* R' :=
  (algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R').comp (C.cubeMonoMap 𝕜 W m)

omit [IsLocalRing R'] in
theorem flatBoundaryIdeal_cubeMap :
    flatBoundaryIdeal (C.cubeMap 𝕜 W (m := m) (R' := R')) = (C.cubeIdeal W m).map (algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R') := by
  rw [← C.span_cubeMonoMap_eq 𝕜, Ideal.map_span, ← Set.range_comp]
  rfl

variable {𝔓}

omit [𝔓.IsPrime] in
theorem cubeIdeal_le (hX : ∀ j, MvPolynomial.X j ∈ 𝔓)
    (h𝔪 : ∀ x ∈ maximalIdeal R, MvPolynomial.C (MvPolynomial.C x) ∈ 𝔓) : C.cubeIdeal W m ≤ 𝔓 := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    exact fun x hx => h𝔪 x (boundaryIdeal_le_maximalIdeal hx)
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hX j

/-- A localization of a regular ring at a prime is a regular local ring. -/
private theorem isRegularLocalRing_of_isLocalization {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] [IsRegularRing A] (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime S p] :
    IsRegularLocalRing S :=
  IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) S).toRingEquiv

omit [IsLocalRing R'] in
/-- **The boundary quotient of `R'` is a regular local ring.** It is the localization of the regular ring `B / (I_Q B + (X)) ≅ (R / I_Q)[X_W]` at the image of `𝔓`. -/
theorem isRegularLocalRing_cubeQuotient [IsNoetherianRing R] [Finite W]
    (hX : ∀ j, MvPolynomial.X j ∈ 𝔓)
    (h𝔪 : ∀ x ∈ maximalIdeal R, MvPolynomial.C (MvPolynomial.C x) ∈ 𝔓) :
    IsRegularLocalRing (R' ⧸ (C.cubeIdeal W m).map (algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R')) := by
  set K := C.cubeIdeal W m
  have hK := C.cubeIdeal_le hX h𝔪
  have : (𝔓.map (Ideal.Quotient.mk K)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hK)
  have hsub : Algebra.algebraMapSubmonoid ((MvPolynomial (Fin m) (MvPolynomial W R)) ⧸ K) 𝔓.primeCompl =
      (𝔓.map (Ideal.Quotient.mk K)).primeCompl := by
    ext y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    constructor
    · rintro ⟨x', hx', hxx'⟩
      rw [← hxx']
      exact fun h => hx' ((Ideal.mem_quotient_iff_mem hK).1 h)
    · intro h
      exact ⟨x, fun hx => h ((Ideal.mem_quotient_iff_mem hK).2 hx), rfl⟩
  have : IsLocalization (R := (MvPolynomial (Fin m) (MvPolynomial W R)) ⧸ K) (𝔓.map (Ideal.Quotient.mk K)).primeCompl
      (R' ⧸ K.map (algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R')) := by
    rw [← hsub]
    infer_instance
  have := C.isRegularRing_cubeQuotient W m
  exact isRegularLocalRing_of_isLocalization (𝔓.map (Ideal.Quotient.mk K))

theorem cubeMap_mem_maximalIdeal (hX : ∀ j, MvPolynomial.X j ∈ 𝔓)
    (h𝔪 : ∀ x ∈ maximalIdeal R, MvPolynomial.C (MvPolynomial.C x) ∈ 𝔓)
    (x : prodOrthant C.monoid m) (hx : x ≠ 0) :
    C.cubeMap 𝕜 W (m := m) (R' := R') (single x 1) ∈ maximalIdeal R' := by
  have h : C.cubeMonoMap 𝕜 W m (single x 1) ∈ 𝔓 := C.cubeIdeal_le hX h𝔪
    (C.span_cubeMonoMap_eq 𝕜 W m ▸ Ideal.subset_span ⟨⟨x, hx⟩, rfl⟩)
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R' 𝔓 _ inferInstance).2 h

omit [IsLocalRing R] in
/-- The monomial `X_1 ⋯ X_m`. -/
theorem monomial_one_eq_prod_X :
    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => 1) 1 : (MvPolynomial (Fin m) (MvPolynomial W R))) =
      ∏ j, MvPolynomial.X j := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp

omit [IsLocalRing R'] in
/-- The radical condition for `R'`: `e^(a₀, 1, …, 1) = e^{a₀} X_1 ⋯ X_m`, and `√(P R') = √(e^{a₀} R')`. -/
theorem radical_cubeMap {P' : Ideal R'}
    (hP' : P'.radical = (P.map ((algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R').comp (MvPolynomial.C.comp MvPolynomial.C)) *
      Ideal.span {algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R' (∏ j, MvPolynomial.X j)}).radical) :
    ∃ (a₀ : Fin (C.rank + m) → ℤ) (h : IsInteriorElement (prodOrthant C.monoid m) a₀),
      P'.radical = (Ideal.span {C.cubeMap 𝕜 W (m := m) (R' := R') (single ⟨a₀, h.1⟩ 1)}).radical := by
  obtain ⟨a₀, h, -⟩ := C.radical_eq
  have h' := isInteriorElement_prodOrthant (m := m) h
  refine ⟨_, h', ?_⟩
  set φ := (algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R').comp (MvPolynomial.C.comp MvPolynomial.C)
  have he : prodOrthantEquiv (⟨_, h'.1⟩ : prodOrthant C.monoid m) =
      (Finsupp.equivFunOnFinite.symm fun _ => 1, ⟨a₀, h.1⟩) :=
    Prod.ext (Finsupp.ext fun j => by simp [prodOrthantEquiv])
      (Subtype.ext (funext fun i => by simp [prodOrthantEquiv]))
  have hmon : (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => 1)
      (MvPolynomial.C (C.mono ⟨a₀, h.1⟩)) : MvPolynomial (Fin m) (MvPolynomial W R)) =
      MvPolynomial.C (MvPolynomial.C (C.mono ⟨a₀, h.1⟩)) * ∏ j, MvPolynomial.X j := by
    rw [← monomial_one_eq_prod_X, MvPolynomial.C_mul_monomial, mul_one]
  have hm : C.cubeMap 𝕜 W (m := m) (R' := R') (single ⟨_, h'.1⟩ 1) =
      φ (C.mono ⟨a₀, h.1⟩) *
        algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R' (∏ j, MvPolynomial.X j) := by
    rw [cubeMap, RingHom.comp_apply, cubeMonoMap_single, he]
    dsimp only
    rw [hmon, map_mul]
    rfl
  rw [hP', hm, ← Ideal.span_singleton_mul_span_singleton, Ideal.radical_mul, Ideal.radical_mul,
    radical_map_eq_of_isInteriorElement h φ]

/-- **The log chart of a local ring of a polynomial ring** (the algebraic core of Statement P(a2)). Let `R` be a Noetherian local ring with a log chart `C` for `P` that contains a field `𝕜` with only one ring map to each ring, `B = R[X_W][X_1, …, X_m]` with `W` finite, and `R'` the localization of `B` at a prime `𝔓` that contains the `X_j` and the maximal ideal of `R`. Then `R'` is log regular for every ideal `P'` with `√P' = √(P R' · X_1 ⋯ X_m)`, with the monoid `Q × ℕ^m` and the monomials `e^(a, b) = e^a X^b`. -/
noncomputable def cubeChart [IsNoetherianRing R] [IsNoetherianRing R'] [Finite W]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] (hX : ∀ j, MvPolynomial.X j ∈ 𝔓)
    (h𝔪 : ∀ x ∈ maximalIdeal R, MvPolynomial.C (MvPolynomial.C x) ∈ 𝔓) (P' : Ideal R')
    (hP' : P'.radical = (P.map ((algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R').comp (MvPolynomial.C.comp MvPolynomial.C)) *
      Ideal.span {algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R' (∏ j, MvPolynomial.X j)}).radical) :
    LogChart R' P' :=
  ofFlat (C.cubeMap_mem_maximalIdeal 𝕜 hX h𝔪) (isToricMonoid_prodOrthant C.isToric)
    ((C.flat_cubeMonoMap 𝕜 W m).comp
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat R' 𝔓.primeCompl)))
    (C.flatBoundaryIdeal_cubeMap 𝕜 (W := W) (m := m) (R' := R') ▸ C.isRegularLocalRing_cubeQuotient hX h𝔪) P'
    (C.radical_cubeMap 𝕜 hP')

variable [IsNoetherianRing R] [IsNoetherianRing R'] [Finite W]
  [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] (hX : ∀ j, MvPolynomial.X j ∈ 𝔓)
  (h𝔪 : ∀ x ∈ maximalIdeal R, MvPolynomial.C (MvPolynomial.C x) ∈ 𝔓) (P' : Ideal R')
  (hP' : P'.radical = (P.map ((algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R').comp (MvPolynomial.C.comp MvPolynomial.C)) *
      Ideal.span {algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R' (∏ j, MvPolynomial.X j)}).radical)

@[simp]
theorem cubeChart_rank : (C.cubeChart 𝕜 hX h𝔪 P' hP').rank = C.rank + m :=
  rfl

@[simp]
theorem cubeChart_monoid : (C.cubeChart 𝕜 hX h𝔪 P' hP').monoid = prodOrthant C.monoid m :=
  rfl

/-- The monomials of the chart of `R'` are the images of the `e^a X^b`. -/
theorem cubeChart_mono (x : prodOrthant C.monoid m) :
    (C.cubeChart 𝕜 hX h𝔪 P' hP').mono x = algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R'
      (MvPolynomial.monomial (prodOrthantEquiv x).1 (MvPolynomial.C (C.mono (prodOrthantEquiv x).2))) := by
  rw [← C.cubeMonoMap_single 𝕜 W m x]
  rfl

/-- On `Q × 0` the chart of `R'` has the monomials `e^a` of `C`. -/
theorem cubeChart_mono_inl (a : C.monoid) :
    (C.cubeChart 𝕜 hX h𝔪 P' hP').mono (prodOrthantEquiv.symm (0, a)) =
      algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R' (MvPolynomial.C (MvPolynomial.C (C.mono a))) := by
  rw [cubeChart_mono, AddEquiv.apply_symm_apply, MvPolynomial.monomial_zero']

/-- On `0 × ℕ^m` the chart of `R'` has the monomials `X^b`. -/
theorem cubeChart_mono_inr (b : Fin m →₀ ℕ) :
    (C.cubeChart 𝕜 hX h𝔪 P' hP').mono (prodOrthantEquiv.symm (b, 0)) =
      algebraMap (MvPolynomial (Fin m) (MvPolynomial W R)) R' (MvPolynomial.monomial b 1) := by
  rw [cubeChart_mono, AddEquiv.apply_symm_apply, C.mono_zero, map_one]

end LogChart

namespace LogChart

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R}
  (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R] {n : Type*} [Fintype n] {R' : Type*} [CommRing R']
  [IsLocalRing R'] [Algebra (MvPolynomial n R) R'] {𝔓 : Ideal (MvPolynomial n R)} [𝔓.IsPrime]
  [IsLocalization.AtPrime R' 𝔓]

open Classical in
/-- **A log chart of a local ring of a polynomial ring, with its monoid.** Let `R'` be the localization of `R[X_v : v ∈ n]` at a prime `𝔓` that lies over the maximal ideal of `R`, and `V` the set of variables `X_v` in `𝔓`. Then `R'` has a log chart for every ideal `P'` with `√P' = √(P R' · ∏_v X_v)` whose monoid is `ℕ^V × Q`, with the monomial `e^c ∏_{v ∈ V} X_v^(b_v)` at `(b, c)`. The variables not in `𝔓` are units of `R'`, so they drop out of the radical (`LogChart.cubeChart`). -/
theorem exists_logChart_localization_mvPolynomial_equiv (C : LogChart R P) [IsNoetherianRing R]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    (h𝔪 : ∀ x ∈ maximalIdeal R, MvPolynomial.C x ∈ 𝔓) (P' : Ideal R')
    (hP' : P'.radical = (P.map ((algebraMap (MvPolynomial n R) R').comp MvPolynomial.C) *
      Ideal.span {algebraMap (MvPolynomial n R) R' (∏ v, MvPolynomial.X v)}).radical) :
    ∃ (C' : LogChart R' P')
      (ψ : C'.monoid ≃+ ({v : n // MvPolynomial.X v ∈ 𝔓} →₀ ℕ) × C.monoid), ∀ x : C'.monoid,
        C'.mono x = algebraMap (MvPolynomial n R) R' (MvPolynomial.C (C.mono (ψ x).2) *
          ∏ v : {v : n // MvPolynomial.X v ∈ 𝔓}, MvPolynomial.X v.1 ^ (ψ x).1 v) := by
  have : IsNoetherianRing R' := IsLocalization.isNoetherianRing 𝔓.primeCompl R' inferInstance
  let V := {v : n // MvPolynomial.X v ∈ 𝔓}
  let W := {v : n // MvPolynomial.X v ∉ 𝔓}
  let e := Fintype.equivFin V
  let Φ : MvPolynomial n R ≃+* MvPolynomial (Fin (Fintype.card V)) (MvPolynomial W R) :=
    ((MvPolynomial.renameEquiv R (Equiv.sumCompl fun v : n => MvPolynomial.X v ∈ 𝔓).symm).trans
      (MvPolynomial.sumAlgEquiv R V W)).toRingEquiv.trans
        (MvPolynomial.renameEquiv (MvPolynomial W R) e).toRingEquiv
  have hC (x : R) : Φ.symm (MvPolynomial.C (MvPolynomial.C x)) = MvPolynomial.C x :=
    Φ.symm_apply_eq.2 (by simp [Φ])
  have hX (j : Fin (Fintype.card V)) : Φ.symm (MvPolynomial.X j) = MvPolynomial.X (e.symm j).1 :=
    Φ.symm_apply_eq.2 (by simp [Φ])
  let : Algebra (MvPolynomial (Fin (Fintype.card V)) (MvPolynomial W R)) R' :=
    ((algebraMap (MvPolynomial n R) R').comp Φ.symm.toRingHom).toAlgebra
  have hloc := IsLocalization.isLocalization_of_base_ringEquiv 𝔓.primeCompl R' Φ
  have h𝔓 : 𝔓.primeCompl.map Φ = (𝔓.comap Φ.symm.toRingHom).primeCompl := by
    ext x
    refine ⟨?_, fun hx => ⟨Φ.symm x, hx, Φ.apply_symm_apply x⟩⟩
    rintro ⟨y, hy, rfl⟩
    simpa [Ideal.mem_comap] using hy
  have : IsLocalization.AtPrime R' (𝔓.comap Φ.symm.toRingHom) := by
    rw [IsLocalization.AtPrime, ← h𝔓]
    exact hloc
  have hunit : IsUnit (algebraMap (MvPolynomial n R) R' (∏ w : W, MvPolynomial.X w.1)) :=
    IsLocalization.map_units R' (⟨_, Submonoid.prod_mem 𝔓.primeCompl fun w _ => w.2⟩ :
      𝔓.primeCompl)
  have hX𝔓 (j : Fin (Fintype.card V)) : MvPolynomial.X j ∈ 𝔓.comap Φ.symm.toRingHom := by
    rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hX]
    exact (e.symm j).2
  have h𝔪' (x : R) (hx : x ∈ maximalIdeal R) :
      MvPolynomial.C (MvPolynomial.C x) ∈ 𝔓.comap Φ.symm.toRingHom := by
    rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hC]
    exact h𝔪 x hx
  have hP'' : P'.radical = (P.map ((algebraMap (MvPolynomial (Fin (Fintype.card V))
      (MvPolynomial W R)) R').comp (MvPolynomial.C.comp MvPolynomial.C)) *
      Ideal.span {(algebraMap (MvPolynomial (Fin (Fintype.card V)) (MvPolynomial W R)) R'
        (∏ j, MvPolynomial.X j))}).radical := by
    have h1 : (algebraMap (MvPolynomial (Fin (Fintype.card V)) (MvPolynomial W R)) R').comp
        (MvPolynomial.C.comp MvPolynomial.C) =
          (algebraMap (MvPolynomial n R) R').comp MvPolynomial.C :=
      RingHom.ext fun x => by simp [RingHom.algebraMap_toAlgebra, hC]
    have h2 : algebraMap (MvPolynomial (Fin (Fintype.card V)) (MvPolynomial W R)) R'
        (∏ j, MvPolynomial.X j) = algebraMap (MvPolynomial n R) R' (∏ v : V, MvPolynomial.X v.1) := by
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, map_prod]
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hX]
      exact congrArg _ (Equiv.prod_comp e.symm fun v : V => MvPolynomial.X v.1)
    rw [h1, h2, hP', ← Fintype.prod_subtype_mul_prod_subtype (fun v => MvPolynomial.X v ∈ 𝔓),
      map_mul, Ideal.span_singleton_mul_right_unit hunit]
  let ψ : prodOrthant C.monoid (Fintype.card V) ≃+ (V →₀ ℕ) × C.monoid :=
    prodOrthantEquiv.trans (AddEquiv.prodCongr (Finsupp.domCongr e.symm) (AddEquiv.refl _))
  have hψ (x : prodOrthant C.monoid (Fintype.card V)) (j : Fin (Fintype.card V)) :
      (ψ x).1 (e.symm j) = (prodOrthantEquiv x).1 j := by
    change (Finsupp.domCongr e.symm (prodOrthantEquiv x).1) (e.symm j) = _
    simp
  refine ⟨C.cubeChart 𝕜 (W := W) (m := Fintype.card V) (𝔓 := 𝔓.comap Φ.symm.toRingHom)
    hX𝔓 h𝔪' P' hP'', ψ, fun x => ?_⟩
  refine (cubeChart_mono ..).trans ?_
  rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Fintype.prod_equiv e.symm
      (fun j => MvPolynomial.X (R := R) (e.symm j).1 ^ (prodOrthantEquiv x).1 j) _
      fun j => congrArg _ (hψ x j).symm]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_prod, map_pow, hC, hX]
  rfl

/-- **A log chart of a local ring of a polynomial ring, with its monomials.** Let `R'` be the localization of `R[X_v : v ∈ n]` at a prime `𝔓` that lies over the maximal ideal of `R`. Then `R'` has a log chart for every ideal `P'` with `√P' = √(P R' · ∏_v X_v)` whose monomials are the images of the products `e^c G` of a monomial `e^c` of `C` and a monomial `G` in the `X_v` (`LogChart.exists_logChart_localization_mvPolynomial_equiv`). -/
theorem exists_logChart_localization_mvPolynomial (C : LogChart R P) [IsNoetherianRing R]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    (h𝔪 : ∀ x ∈ maximalIdeal R, MvPolynomial.C x ∈ 𝔓) (P' : Ideal R')
    (hP' : P'.radical = (P.map ((algebraMap (MvPolynomial n R) R').comp MvPolynomial.C) *
      Ideal.span {algebraMap (MvPolynomial n R) R' (∏ v, MvPolynomial.X v)}).radical) :
    ∃ C' : LogChart R' P', ∀ a' : C'.monoid, ∃ (c : C.monoid) (G : MvPolynomial n R),
      G ∈ Submonoid.closure (Set.range MvPolynomial.X) ∧
        C'.mono a' = algebraMap (MvPolynomial n R) R' (MvPolynomial.C (C.mono c) * G) := by
  classical
  obtain ⟨C', ψ, hψ⟩ := C.exists_logChart_localization_mvPolynomial_equiv 𝕜 h𝔪 P' hP'
  exact ⟨C', fun x => ⟨(ψ x).2, _, Submonoid.prod_mem _ fun v _ => Submonoid.pow_mem _
    (Submonoid.subset_closure (Set.mem_range_self _)) _, hψ x⟩⟩

/-- **Log regularity of a local ring of a polynomial ring.** Let `R'` be the localization of `R[X_v : v ∈ n]` at a prime `𝔓` that lies over the maximal ideal of `R`. Then `R'` is log regular for every ideal `P'` with `√P' = √(P R' · ∏_v X_v)` (`LogChart.exists_logChart_localization_mvPolynomial`). -/
theorem isLogRegular_localization_mvPolynomial (C : LogChart R P) [IsNoetherianRing R]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
    (h𝔪 : ∀ x ∈ maximalIdeal R, MvPolynomial.C x ∈ 𝔓) (P' : Ideal R')
    (hP' : P'.radical = (P.map ((algebraMap (MvPolynomial n R) R').comp MvPolynomial.C) *
      Ideal.span {algebraMap (MvPolynomial n R) R' (∏ v, MvPolynomial.X v)}).radical) :
    IsLogRegular R' P' :=
  (C.exists_logChart_localization_mvPolynomial 𝕜 h𝔪 P' hP').elim fun C' _ => ⟨C'⟩

end LogChart

end Singularity
