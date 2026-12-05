/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.GradedAlgebra.FiniteType

/-!
# Generators of the homogeneous localizations of a graded algebra of finite type

This file is a part of the Lean work on Target T8. It is the algebra part of step B6 of the plan for the projective bridge (milestone S16, issue #686). Let `A = ⊕ 𝒜 n` be an ℕ-graded algebra of finite type over a commutative ring `k`. The file gives the finite data that describe the charts `D₊(f)` of `Proj A` in one common degree.

* There are a degree `m > 0` and a finite set `S ⊆ 𝒜 m` such that the sets `D₊(f)` for `f ∈ S` cover `Proj A` (`exists_finset_cover`).
* For such a set `S`, there are a number `B` and a finite set `Q ⊆ 𝒜 (B m)` such that `f ^ B ∈ Q` for each `f ∈ S`, and such that for each `f ∈ S` the fractions `q / f ^ B` with `q ∈ Q` generate the ring `A_(f)` of the elements of degree zero of `A[1/f]` as a `k`-algebra (`exists_away_generators`). The statement is given for the image of `A_(f)` under each ring map that is compatible with `k`, since Mathlib gives `A_(f)` only the structure of an `𝒜 0`-algebra.
* The elements of the homogeneous localization `A_(P)` at a prime `P` with `f ∉ P` are fractions of elements of `A_(f)` with a unit denominator (`exists_mul_mapId_eq`).

## The choices

The plan asked for a lemma of Veronese type: some Veronese subring `⊕ 𝒜 (e n)` is generated in degree one. This lemma is not necessary. Mathlib proves that `A_(f)` is of finite type over `𝒜 0` (`HomogeneousLocalization.Away.finiteType`), and each element of `A_(f)` is a fraction `a / f ^ n` (`HomogeneousLocalization.Away.mk_surjective`). With a common power `f ^ B` of the denominators, the numerators `q` are in the one degree `B m`. This gives the same data as the Veronese lemma: the charts of `Proj A` are the charts `k[Q / q₀]` of a finite set `Q` of elements of one degree.

## References

* [EGA II] A. Grothendieck, *Éléments de géométrie algébrique II*, Publ. Math. IHÉS 8 (1961), Section 2.
* The handbook, Volume 9, Section 12.7.
-/

open HomogeneousLocalization AlgebraicGeometry

universe u v w

namespace Singularity.Algebra.GradedAway

variable {k : Type v} {A : Type u} [CommRing k] [CommRing A] [Algebra k A]
variable (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-! ### Finite type -/

section FiniteType

/-- The projection `A → 𝒜 0` to the part of degree zero, as a map of `k`-algebras. -/
noncomputable def projZeroAlgHom : A →ₐ[k] 𝒜 0 where
  __ := GradedRing.projZeroRingHom' 𝒜
  commutes' c := GradedRing.projZeroRingHom'_apply_coe 𝒜 (algebraMap k (𝒜 0) c)

theorem projZeroAlgHom_surjective : Function.Surjective (projZeroAlgHom 𝒜) :=
  GradedRing.projZeroRingHom'_surjective 𝒜

/-- The ring `𝒜 0` is a `k`-algebra of finite type, since it is a quotient of `A`. -/
theorem finiteType_gradeZero [Algebra.FiniteType k A] : Algebra.FiniteType k (𝒜 0) :=
  Algebra.FiniteType.of_surjective (projZeroAlgHom 𝒜) (projZeroAlgHom_surjective 𝒜)

/-- The scalars of `k` act on `A` through `𝒜 0`. -/
instance isScalarTower_gradeZero : IsScalarTower k (𝒜 0) A :=
  ⟨fun c a x => by
    change ((c • a : 𝒜 0) : A) * x = c • ((a : A) * x)
    rw [Submodule.coe_smul, smul_mul_assoc]⟩

/-- The ring `A` is an algebra of finite type over `𝒜 0`. -/
theorem finiteType_over_gradeZero [Algebra.FiniteType k A] : Algebra.FiniteType (𝒜 0) A :=
  Algebra.FiniteType.of_restrictScalars_finiteType k (𝒜 0) A

end FiniteType

/-! ### A cover of `Proj A` in one degree -/

section Cover

/-- **A cover of `Proj A` in one degree.** Let `A` be of finite type over `k`. Then there are a degree `m > 0` and a finite set `S ⊆ 𝒜 m` such that each point of `Proj A` is in `D₊(f)` for some `f ∈ S`. Take homogeneous generators `s_i` of positive degrees `d_i` of `A` over `𝒜 0`, the product `m` of the degrees, and the powers `s_i ^ (m / d_i)`. -/
theorem exists_finset_cover [Algebra.FiniteType k A] :
    ∃ m : ℕ, 0 < m ∧ ∃ S : Finset A, (∀ f ∈ S, f ∈ 𝒜 m) ∧
      ∀ x : Proj 𝒜, ∃ f ∈ S, f ∉ x.asHomogeneousIdeal := by
  classical
  have := finiteType_over_gradeZero 𝒜
  obtain ⟨s, hs, hsd⟩ := GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero 𝒜
  choose! d hd0 hd using hsd
  refine ⟨∏ i ∈ s, d i, Finset.prod_pos fun i hi => Nat.pos_of_ne_zero (hd0 i hi),
    s.image fun i => i ^ ((∏ j ∈ s, d j) / d i), ?_, ?_⟩
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    have h := SetLike.pow_mem_graded ((∏ j ∈ s, d j) / d i) (hd i hi)
    rwa [smul_eq_mul, Nat.div_mul_cancel (Finset.dvd_prod_of_mem d hi)] at h
  · intro x
    have htop := Proj.iSup_basicOpen_eq_top' 𝒜 (fun i : s => (i : A))
      (fun i => ⟨d i, hd i i.2⟩) (by simpa using hs)
    have hx : x ∈ (⨆ i : s, Proj.basicOpen 𝒜 (i : A)) := by
      rw [htop]
      exact TopologicalSpace.Opens.mem_top x
    obtain ⟨⟨i, hi⟩, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    refine ⟨i ^ ((∏ j ∈ s, d j) / d i), Finset.mem_image_of_mem _ hi, fun h => ?_⟩
    exact hxi (x.isPrime.mem_of_pow_mem _ h)

end Cover

/-! ### Generators of `A_(f)` in one degree -/

section Generators

variable {𝒜}

/-- A fraction `a / f ^ n` is also the fraction `a f ^ (B - n) / f ^ B` for `n ≤ B`. -/
theorem away_mk_mul_pow {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) {n B : ℕ} (hnB : n ≤ B) {a : A}
    (ha : a ∈ 𝒜 (n • m)) (ha' : a * f ^ (B - n) ∈ 𝒜 (B • m)) :
    Away.mk 𝒜 hf B (a * f ^ (B - n)) ha' = Away.mk 𝒜 hf n a ha := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnB
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Nat.add_sub_cancel_left, pow_add]
  ring

/-- The image `a / 1` of an element `a` of degree zero is the fraction `a f ^ B / f ^ B`. -/
theorem fromZeroRingHom_eq_away_mk {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (B : ℕ) (a : 𝒜 0)
    (ha : (a : A) * f ^ B ∈ 𝒜 (B • m)) :
    fromZeroRingHom 𝒜 (Submonoid.powers f) a = Away.mk 𝒜 hf B ((a : A) * f ^ B) ha := by
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk]
  show Localization.mk _ _ = _
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp [mul_comm]

/-- The fraction `f ^ B / f ^ B` is `1`. -/
theorem away_mk_pow_self {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (B : ℕ) (h : f ^ B ∈ 𝒜 (B • m)) :
    Away.mk 𝒜 hf B (f ^ B) h = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_one]
  exact Localization.mk_self (⟨f ^ B, B, rfl⟩ : Submonoid.powers f)

/-- **The ring `A_(f)` in one degree.** For `f ∈ 𝒜 m`, there is a number `B₀` such that for each `B ≥ B₀` a finite set of fractions `q / f ^ B` with `q ∈ 𝒜 (B m)` generates `A_(f)` as an `𝒜 0`-algebra. -/
theorem exists_away_generators_one [Algebra.FiniteType k A] {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) :
    ∃ B₀ : ℕ, ∀ B, B₀ ≤ B → ∃ (Q : Finset A) (hQ : ∀ q ∈ Q, q ∈ 𝒜 (B • m)),
      Algebra.adjoin (𝒜 0) {z | ∃ q, ∃ hq : q ∈ Q, z = Away.mk 𝒜 hf B q (hQ q hq)} = ⊤ := by
  classical
  have := finiteType_over_gradeZero 𝒜
  obtain ⟨G, hG⟩ := (Away.finiteType (𝒜 := 𝒜) f m hf).out
  choose n a ha hmk using fun g : Away 𝒜 f => Away.mk_surjective 𝒜 hf g
  refine ⟨G.sup n, fun B hB => ?_⟩
  have hle : ∀ g ∈ G, n g ≤ B := fun g hg => (Finset.le_sup hg).trans hB
  have hmem : ∀ g ∈ G, a g * f ^ (B - n g) ∈ 𝒜 (B • m) := fun g hg => by
    have h := SetLike.mul_mem_graded (ha g) (SetLike.pow_mem_graded (B - n g) hf)
    rwa [← add_smul, Nat.add_sub_cancel' (hle g hg)] at h
  have hQ : ∀ q ∈ G.image (fun g => a g * f ^ (B - n g)), q ∈ 𝒜 (B • m) := fun q hq => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
    exact hmem g hg
  refine ⟨G.image fun g => a g * f ^ (B - n g), hQ, ?_⟩
  rw [← top_le_iff, ← hG, Algebra.adjoin_le_iff]
  intro g hg
  refine Algebra.subset_adjoin ⟨a g * f ^ (B - n g), Finset.mem_image_of_mem _ hg, ?_⟩
  rw [away_mk_mul_pow hf (hle g hg) (ha g), hmk]

/-- **Generators of the charts of `Proj A` in one degree.** Let `A` be of finite type over `k`, and let `S ⊆ 𝒜 m` be finite. Then there are a number `B` and a finite set `Q ⊆ 𝒜 (B m)` with `f ^ B ∈ Q` for each `f ∈ S`, such that for each `f ∈ S` the fractions `q / f ^ B` with `q ∈ Q` generate `A_(f)` over `k`. Since `A_(f)` is only an `𝒜 0`-algebra in Mathlib, the statement is given for the image of `A_(f)` under each ring map `φ` to a `k`-algebra `R` that is compatible with `k`: each `φ z` is in the `k`-subalgebra generated by the elements `φ (q / f ^ B)`. -/
theorem exists_away_generators [Algebra.FiniteType k A] {S : Finset A} {m : ℕ}
    (hS : ∀ f ∈ S, f ∈ 𝒜 m) :
    ∃ (B : ℕ) (Q : Finset A) (hQ : ∀ q ∈ Q, q ∈ 𝒜 (B • m)), (∀ f ∈ S, f ^ B ∈ Q) ∧
      ∀ f (hf : f ∈ S) (R : Type w) [CommRing R] [Algebra k R] (φ : Away 𝒜 f →+* R),
        (∀ c : k, φ (fromZeroRingHom 𝒜 _ (algebraMap k (𝒜 0) c)) = algebraMap k R c) →
        ∀ z, φ z ∈ Algebra.adjoin k
          {r | ∃ q, ∃ hq : q ∈ Q, r = φ (Away.mk 𝒜 (hS f hf) B q (hQ q hq))} := by
  classical
  have := finiteType_gradeZero 𝒜
  obtain ⟨G₀, hG₀⟩ := (inferInstance : Algebra.FiniteType k (𝒜 0)).out
  choose B₀ hB₀ using fun f (hf : f ∈ S) => exists_away_generators_one (hS f hf)
  obtain ⟨B, hBle⟩ : ∃ B, ∀ f (hf : f ∈ S), B₀ f hf ≤ B :=
    ⟨S.attach.sup fun f => B₀ f.1 f.2, fun f hf =>
      Finset.le_sup (f := fun f : S => B₀ f.1 f.2) (Finset.mem_attach S ⟨f, hf⟩)⟩
  choose Q hQ hgen using fun f (hf : f ∈ S) => hB₀ f hf B (hBle f hf)
  let Q₁ : Finset A := S.attach.biUnion fun f => Q f.1 f.2
  let Q₂ : Finset A := S.attach.biUnion fun f => G₀.image fun c : 𝒜 0 => (c : A) * (f : A) ^ B
  let Q₃ : Finset A := S.image fun f => f ^ B
  have hzero : ∀ f ∈ S, ∀ c : 𝒜 0, (c : A) * f ^ B ∈ 𝒜 (B • m) := fun f hf c => by
    have h := SetLike.mul_mem_graded c.2 (SetLike.pow_mem_graded B (hS f hf))
    rwa [zero_add] at h
  have hQall : ∀ q ∈ Q₁ ∪ Q₂ ∪ Q₃, q ∈ 𝒜 (B • m) := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨⟨f, hf⟩, -, hqf⟩ := Finset.mem_biUnion.mp hq
        exact hQ f hf q hqf
      · obtain ⟨⟨f, hf⟩, -, hqf⟩ := Finset.mem_biUnion.mp hq
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hqf
        exact hzero f hf c
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hq
      have h := SetLike.pow_mem_graded B (hS f hf)
      exact h
  refine ⟨B, Q₁ ∪ Q₂ ∪ Q₃, hQall, fun f hf => ?_, ?_⟩
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)
  intro f hf R _ _ φ hφ z
  set D := Algebra.adjoin k
    {r | ∃ q, ∃ hq : q ∈ Q₁ ∪ Q₂ ∪ Q₃, r = φ (Away.mk 𝒜 (hS f hf) B q (hQall q hq))}
  -- The elements of degree zero.
  have hD₀ : ∀ c : 𝒜 0, φ (fromZeroRingHom 𝒜 _ c) ∈ D := by
    intro c
    have hc : c ∈ Algebra.adjoin k (G₀ : Set (𝒜 0)) := by
      rw [hG₀]
      exact Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem c hc =>
      refine Algebra.subset_adjoin ⟨(c : A) * f ^ B, ?_, ?_⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _,
          Finset.mem_image_of_mem _ hc⟩
      · rw [fromZeroRingHom_eq_away_mk (hS f hf) B c (hzero f hf c)]
    | algebraMap c =>
      rw [hφ c]
      exact Subalgebra.algebraMap_mem D c
    | add x y _ _ hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul, map_mul]
      exact mul_mem hx hy
  have hz : z ∈ Algebra.adjoin (𝒜 0)
      {z | ∃ q, ∃ hq : q ∈ Q f hf, z = Away.mk 𝒜 (hS f hf) B q (hQ f hf q hq)} := by
    rw [hgen f hf]
    exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨q, hq, rfl⟩ := hz
    refine Algebra.subset_adjoin ⟨q, ?_, rfl⟩
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_biUnion.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, hq⟩
  | algebraMap c => exact hD₀ c
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

end Generators

/-! ### The homogeneous localization at a prime -/

section AtPrime

variable {𝒜}

/-- The value of the image of `a / f ^ n` in a homogeneous localization. -/
theorem val_mapId_away_mk {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) {P : Submonoid A}
    (h : Submonoid.powers f ≤ P) (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • m)) :
    (mapId 𝒜 h (Away.mk 𝒜 hf n a ha)).val = Localization.mk a ⟨f ^ n, h ⟨n, rfl⟩⟩ :=
  rfl

/-- The map `A_(f) → A_(P)` sends `a / 1` to `a / 1` for `a` of degree zero. -/
theorem mapId_fromZeroRingHom {P P' : Submonoid A} (h : P ≤ P') (a : 𝒜 0) :
    mapId 𝒜 h (fromZeroRingHom 𝒜 P a) = fromZeroRingHom 𝒜 P' a :=
  rfl

/-- A fraction `a / b` with `a` outside a prime `P` is a unit of the localization at `P`. -/
theorem isUnit_localization_mk {P : Ideal A} [P.IsPrime] {a : A} (ha : a ∈ P.primeCompl)
    (b : P.primeCompl) : IsUnit (Localization.mk a b : Localization P.primeCompl) := by
  refine IsUnit.of_mul_eq_one (Localization.mk (b : A) ⟨a, ha⟩) ?_
  rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul]
  ring

/-- **The change of chart.** For `f, g ∈ 𝒜 m` outside the prime `P` and `q ∈ 𝒜 (B m)`, the identity `q / g ^ B = (q / f ^ B) (f ^ B / g ^ B)` holds in `A_(P)`. -/
theorem mapId_away_mk_eq_mul {P : Ideal A} [P.IsPrime] {f g : A} {m : ℕ} (hf : f ∈ 𝒜 m)
    (hg : g ∈ 𝒜 m) (hfP : Submonoid.powers f ≤ P.primeCompl)
    (hgP : Submonoid.powers g ≤ P.primeCompl) (B : ℕ) {q : A} (hq : q ∈ 𝒜 (B • m))
    (hfB : f ^ B ∈ 𝒜 (B • m)) :
    mapId 𝒜 hgP (Away.mk 𝒜 hg B q hq) =
      mapId 𝒜 hfP (Away.mk 𝒜 hf B q hq) * mapId 𝒜 hgP (Away.mk 𝒜 hg B (f ^ B) hfB) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, val_mapId_away_mk, val_mapId_away_mk,
    val_mapId_away_mk, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  ring

/-- The image of `f ^ B / g ^ B` in `A_(P)` is a unit for `f ∉ P`. -/
theorem isUnit_mapId_away_mk_pow {P : Ideal A} [P.IsPrime] {f g : A} {m : ℕ} (hg : g ∈ 𝒜 m)
    (hf : f ∉ P) (hgP : Submonoid.powers g ≤ P.primeCompl) (B : ℕ) (hfB : f ^ B ∈ 𝒜 (B • m)) :
    IsUnit (mapId 𝒜 hgP (Away.mk 𝒜 hg B (f ^ B) hfB)) := by
  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val, val_mapId_away_mk]
  exact isUnit_localization_mk (P.primeCompl.pow_mem hf B) _

/-- **Fractions of the chart.** Let `f ∈ 𝒜 m` with `m > 0` be outside the prime `P`. Then each element `y` of `A_(P)` is a fraction of two elements of the image of `A_(f)`: there are `a, b ∈ A_(f)` such that the image of `b` is a unit and `y b = a`. For `y = x / s` with `x, s ∈ 𝒜 i`, take `b = s ^ m / f ^ i` and `a = x s ^ (m - 1) / f ^ i`. -/
theorem exists_mul_mapId_eq {P : Ideal A} [P.IsPrime] {f : A} {m : ℕ} (hf : f ∈ 𝒜 m)
    (hm : 0 < m) (hfP : Submonoid.powers f ≤ P.primeCompl) (y : AtPrime 𝒜 P) :
    ∃ a b : Away 𝒜 f, IsUnit (mapId 𝒜 hfP b) ∧ y * mapId 𝒜 hfP b = mapId 𝒜 hfP a := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  obtain ⟨⟨i, ⟨x, hx⟩, ⟨s, hs⟩, hsP⟩, rfl⟩ := HomogeneousLocalization.mk_surjective y
  have hdeg : i + m' • i = i • (m' + 1) := by
    simp only [smul_eq_mul]
    ring
  have hsm : s ^ (m' + 1) ∈ 𝒜 (i • (m' + 1)) := by
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
    exact SetLike.pow_mem_graded (m' + 1) hs
  have hxs : x * s ^ m' ∈ 𝒜 (i • (m' + 1)) :=
    hdeg ▸ SetLike.mul_mem_graded hx (SetLike.pow_mem_graded m' hs)
  refine ⟨Away.mk 𝒜 hf i (x * s ^ m') hxs, Away.mk 𝒜 hf i (s ^ (m' + 1)) hsm, ?_, ?_⟩
  · rw [← HomogeneousLocalization.isUnit_iff_isUnit_val, val_mapId_away_mk]
    exact isUnit_localization_mk (P.primeCompl.pow_mem hsP _) _
  · apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, val_mapId_away_mk, val_mapId_away_mk,
      HomogeneousLocalization.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
    ring

end AtPrime

end Singularity.Algebra.GradedAway
