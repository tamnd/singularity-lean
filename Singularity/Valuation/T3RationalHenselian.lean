/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalDense

/-!
# Dense rational subfields of the henselization

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B6 of the proof tree, on rational complete fields. It proves Theorem 7.4.2, part 4, of Volume 9 of the handbook (Theorem 6.11.2, part 4) and Corollary 7.2.16, part 2 (Corollary 6.8.13, part 2), in the case `d = m + 1`.

Let `(K, V)` be in the setting of Target T3, inside an algebraically closed field `Ω` with a valuation subring `W` over `V`. Let `L` with the valuation `w` be a completion of `K`. An element `a ∈ Ω` is a limit of `K` (`IsLimit`) if for each nonzero `y ∈ K` some `b ∈ K` has `W (a - b) < W y`. The henselization `K^h` of `K` in `Ω` consists of limits of `K`.

## Main definitions

* `Singularity.T3RationalHenselian.IsLimit K W a`: the element `a ∈ Ω` is a limit of `K`.
* `Singularity.T3RationalHenselian.IsEmbeddingData V W w`: the conditions on `K ⊆ Ω` and on the completion `L` that we use to embed the limits of `K` in `L`.
* `Singularity.T3RationalHenselian.limitField hD`: the field of the limits of `K` in `Ω`.
* `Singularity.T3RationalHenselian.limitEmbedding hD`: the embedding of `limitField hD` in `L` over `K`. It maps the limit of a sequence of `K` to the limit of the same sequence in `L`.

## Main results

* `Singularity.T3RationalHenselian.IsEmbeddingData.lt_iff_limitEmbedding`: the embedding respects the valuations. For a limit `a` and `b, y ∈ K` with `y ≠ 0`, `W (a - b) < W y` if and only if `w (τ a - b) < w y`.
* `Singularity.T3RationalHenselian.henselization_le_limitField`: the henselization `K^h` consists of limits of `K`. So `K^h` embeds in `L` over `K`, by a map that respects the valuations.
* `Singularity.T3RationalHenselian.hasRationalHenselianSubfield_of_dense_henselization`: Theorem 7.4.2, part 4, in the case `d = m + 1`. Let `x_1, ..., x_m, t ∈ K^h` with nonzero values that are free, and let `k(x, t)` be dense in `K̂`. Then HR(`K`) holds.
* `Singularity.T3RationalHenselian.hasRationalHenselianSubfield_of_le_henselization`: Corollary 7.2.16, part 2, in the case `d = m + 1`. If `K ⊆ F' ⊆ K^h` and HR(`F'`) holds, then HR(`K`) holds.

## The proof

Let `a` be a limit of `K`, and fix `u ∈ K` with `0 < W u < 1`. Take `b_n ∈ K` with `W (a - b_n) < W (u ^ n)`. The values of `W` are archimedean, so `W (b_i - b_j) < W (u ^ N)` for `i, j ≥ N`. The valuation `w` on `K` is equivalent to the restriction of `W`, so `(b_n)` is a Cauchy sequence in `L`, and it has a limit `τ a`. It is the unique element of `L` with `w (τ a - b) < w y` for all `b, y ∈ K` with `W (a - b) < W y`. The uniqueness gives `τ (a + a') = τ a + τ a'` and `τ (a a') = τ a τ a'`. For the product we write `a a' - b = (a - b₁) a' + b₁ (a' - b₂) + (b₁ b₂ - b)` in `Ω` and the same identity in `L`, and we take `b₁` and `b₂` close to `a` and `a'`. The limits of `K` form a field, and `τ` is an embedding over `K`. Each element of the henselization `K^h` is a limit of `K` (`exists_valuation_sub_lt_of_mem_henselization`).

For part 4 of Theorem 7.4.2, let `ζ = (τ t, τ x_1, ..., τ x_m)`. The values of `τ x_i` are the values of elements of `K`, so they are free. The field `k(ζ)` is the image of `k(x, t)`. It is dense in `L`, because `K` is dense in `L` and `k(x, t)` approximates each element of `K`. So `hasRationalHenselianSubfield_of_dense_completion` (the last step of Corollary 7.4.7) gives HR(`K`). For part 2 of Corollary 7.2.16, HR(`F'`) gives `x', t' ∈ F'` with `F' ⊆ k(x', t')^h`. So `k(x', t')` approximates each element of `K ⊆ F'`, and part 4 of Theorem 7.4.2 applies.

The handbook proves part 4 of Theorem 7.4.2 from part 2 of Corollary 7.2.16, and it proves that corollary with Theorem 7.2.15 and Section 3.52. Here the order is the other one, and the proof uses the embedding of `K^h` in `K̂` and the perturbation step of Theorem 7.4.6 that is in `T3RationalExchange`.

## The scope

* The condition that `k(x, t)` is dense in `K̂` is stated as: each element of `K` is a limit of elements of `k(x, t)` in `Ω`. Since `K` is dense in `K̂` and `τ` respects the valuations, this is the same condition for the image of `k(x, t)` in `K̂`.
* Corollary 7.2.16, part 2, is proved with no condition that `F'` is finite over `K`. Parts 1 and 3 of Corollary 7.2.16, and the claim M(`F`), are not proved. The case `d ≤ m` needs Theorem 7.3.12, and it is not proved here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.2, part 4, and Corollary 7.4.7.
* The handbook, Volume 9, Section 7.2: Corollary 7.2.16, part 2, and facts (F2) and (F5).
* The handbook, Volume 9, Section 6.11: Theorem 6.11.2, part 4. Section 6.8: Corollary 6.8.13, part 2.
-/

open scoped NNReal

open IntermediateField

namespace Singularity

namespace T3RationalHenselian

open T1DescentAssembly T2Assembly T3Assembly T3RationalDense

/-! ### The embedding of the limits of `K` in the completion -/

section Embedding

variable {K Ω L : Type*} [Field K] [Field Ω] [Algebra K Ω] [Field L] [Algebra K L]
  {V : ValuationSubring K} {W : ValuationSubring Ω} {w : Valuation L ℝ≥0}

variable (K) in
/-- **A limit of `K`.** The element `a ∈ Ω` is a limit of `K` if for each nonzero `y ∈ K` some `b ∈ K` has `W (a - b) < W y`. -/
def IsLimit (W : ValuationSubring Ω) (a : Ω) : Prop :=
  ∀ y : K, y ≠ 0 → ∃ b : K, W.valuation (a - algebraMap K Ω b) < W.valuation (algebraMap K Ω y)

variable (V W w) in
/-- **The data of the embedding.** The valuation subring `W` of `Ω` extends `V`, the restriction of `w` to `K` is equivalent to the valuation of `V`, `L` is complete for `w`, the values of `W` are archimedean, and `V` is not trivial. -/
structure IsEmbeddingData : Prop where
  /-- The valuation subring `W` extends `V`. -/
  comap_eq : W.comap (algebraMap K Ω) = V
  /-- The restriction of `w` to `K` is equivalent to the valuation of `V`. -/
  isEquiv : (w.comap (algebraMap K L)).IsEquiv V.valuation
  /-- The field `L` is complete for `w`. -/
  complete : IsSequentiallyComplete w
  /-- The values of `W` are archimedean. -/
  arch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y
  /-- The valuation of `V` is not trivial. -/
  exists_lt_one : ∃ u : K, u ≠ 0 ∧ V.valuation u < 1

/-- A power of an element at most `1` decreases with the exponent. -/
theorem pow_le_pow_of_le_one' {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (ha : a ≤ 1)
    {n m : ℕ} (h : n ≤ m) : a ^ m ≤ a ^ n := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right' (pow_le_one' ha c)

/-- The ultrametric inequality for a difference. -/
theorem valuation_sub_lt {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) {x y : R} {g : Γ} (hx : v x < g) (hy : v y < g) : v (x - y) < g := by
  rw [sub_eq_add_neg]
  exact v.map_add_lt hx (by rwa [Valuation.map_neg])

theorem isLimit_algebraMap (b : K) : IsLimit K W (algebraMap K Ω b) := fun y hy =>
  ⟨b, by
    rw [sub_self, map_zero]
    exact zero_lt_iff.mpr ((map_ne_zero W.valuation).mpr ((map_ne_zero _).mpr hy))⟩

theorem isLimit_add {a a' : Ω} (ha : IsLimit K W a) (ha' : IsLimit K W a') :
    IsLimit K W (a + a') := fun y hy => by
  obtain ⟨b, hb⟩ := ha y hy
  obtain ⟨b', hb'⟩ := ha' y hy
  refine ⟨b + b', ?_⟩
  have h := Valuation.map_add_lt W.valuation hb hb'
  rwa [map_add (algebraMap K Ω), show a + a' - (algebraMap K Ω b + algebraMap K Ω b') =
    a - algebraMap K Ω b + (a' - algebraMap K Ω b') by ring]

namespace IsEmbeddingData

variable (hD : IsEmbeddingData V W w)
include hD

/-- The comparison of values of elements of `K` is the same for `W` and for `w`. -/
theorem lt_iff (b y : K) :
    W.valuation (algebraMap K Ω b) < W.valuation (algebraMap K Ω y) ↔
      w (algebraMap K L b) < w (algebraMap K L y) := by
  rw [← valuation_lt_iff_of_comap_eq hD.comap_eq]
  have h := hD.isEquiv.lt_iff_lt (x := b) (y := y)
  simp only [Valuation.comap_apply] at h
  exact h.symm

/-- An element of `K` has the value `1` for `W` if and only if it has the value `1` for `w`. -/
theorem eq_one_iff (b : K) :
    W.valuation (algebraMap K Ω b) = 1 ↔ w (algebraMap K L b) = 1 := by
  have h := valuation_eq_iff_of_comap_eq hD.comap_eq b 1
  rw [map_one, map_one, map_one] at h
  rw [← h]
  have h3 := hD.isEquiv.le_iff_le (x := b) (y := 1)
  have h4 := hD.isEquiv.le_iff_le (x := 1) (y := b)
  simp only [Valuation.comap_apply, map_one] at h3 h4
  rw [le_antisymm_iff, le_antisymm_iff, h3, h4]

/-- For a nonzero `y ∈ Ω`, the values `W (u ^ m)` are below `W y` for all large `m`. -/
theorem exists_pow_lt {u : K} (hu : V.valuation u < 1) {y : Ω} (hy : y ≠ 0) :
    ∃ n : ℕ, ∀ m, n ≤ m → W.valuation (algebraMap K Ω (u ^ m)) < W.valuation y := by
  have hu' : W.valuation (algebraMap K Ω u) < 1 := by
    have h := (valuation_lt_iff_of_comap_eq hD.comap_eq u 1).mp (by rwa [map_one])
    rwa [map_one, map_one] at h
  obtain ⟨n, hn⟩ := hD.arch _ y hu' hy
  refine ⟨n, fun m hm => ?_⟩
  rw [map_pow, map_pow]
  exact (pow_le_pow_of_le_one' hu'.le hm).trans_lt hn

/-- For `ε > 0`, the values `w (u ^ m)` are below `ε` for all large `m`. -/
theorem exists_pow_lt_eps {u : K} (hu : V.valuation u < 1) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ m, n ≤ m → w (algebraMap K L (u ^ m)) < ε := by
  have hu' : w (algebraMap K L u) < 1 := by
    have h := hD.isEquiv.lt_iff_lt (x := u) (y := 1)
    simp only [Valuation.comap_apply, map_one] at h
    exact h.mpr hu
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hu'
  refine ⟨n, fun m hm => ?_⟩
  rw [map_pow, map_pow]
  exact (pow_le_pow_of_le_one' hu'.le hm).trans_lt hn

/-- **The limit in `L`.** For a limit `a` of `K`, there is `z ∈ L` such that for all `b, y ∈ K` with `y ≠ 0`, `W (a - b) < W y` if and only if `w (z - b) < w y`. -/
theorem exists_lt_iff {a : Ω} (ha : IsLimit K W a) :
    ∃ z : L, ∀ b y : K, y ≠ 0 → (W.valuation (a - algebraMap K Ω b) <
      W.valuation (algebraMap K Ω y) ↔ w (z - algebraMap K L b) < w (algebraMap K L y)) := by
  obtain ⟨u, hu0, hu⟩ := hD.exists_lt_one
  choose s hs using fun n : ℕ => ha (u ^ n) (pow_ne_zero n hu0)
  have hmono : ∀ n m, n ≤ m →
      W.valuation (algebraMap K Ω (u ^ m)) ≤ W.valuation (algebraMap K Ω (u ^ n)) := by
    intro n m hnm
    have hu' : W.valuation (algebraMap K Ω u) ≤ 1 := by
      have h := (valuation_le_iff_of_comap_eq hD.comap_eq u 1).mp (by rw [map_one]; exact hu.le)
      rwa [map_one, map_one] at h
    rw [map_pow, map_pow, map_pow, map_pow]
    exact pow_le_pow_of_le_one' hu' hnm
  have hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      w (algebraMap K L (s i) - algebraMap K L (s j)) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hD.exists_pow_lt_eps hu hε
    refine ⟨N, fun i j hi hj => ?_⟩
    have hW : W.valuation (algebraMap K Ω (s i - s j)) <
        W.valuation (algebraMap K Ω (u ^ N)) := by
      have h1 := (hs i).trans_le (hmono N i hi)
      have h2 := (hs j).trans_le (hmono N j hj)
      have h3 := valuation_sub_lt W.valuation h2 h1
      rwa [sub_sub_sub_cancel_left, ← map_sub] at h3
    rw [← map_sub]
    exact ((hD.lt_iff _ _).mp hW).trans (hN N le_rfl)
  obtain ⟨z, hz⟩ := hD.complete _ hcauchy
  have hlarge : ∀ y : K, y ≠ 0 → ∃ N : ℕ, ∀ i, N ≤ i →
      W.valuation (a - algebraMap K Ω (s i)) < W.valuation (algebraMap K Ω y) ∧
        w (algebraMap K L (s i) - z) < w (algebraMap K L y) := by
    intro y hy
    obtain ⟨N₁, hN₁⟩ := hD.exists_pow_lt hu ((map_ne_zero (algebraMap K Ω)).mpr hy)
    have hwy : 0 < w (algebraMap K L y) :=
      zero_lt_iff.mpr ((map_ne_zero w).mpr ((map_ne_zero _).mpr hy))
    obtain ⟨N₂, hN₂⟩ := hz _ hwy
    exact ⟨max N₁ N₂, fun i hi => ⟨(hs i).trans (hN₁ i (le_of_max_le_left hi)),
      hN₂ i (le_of_max_le_right hi)⟩⟩
  refine ⟨z, fun b y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨N, hN⟩ := hlarge y hy
    obtain ⟨h1, h2⟩ := hN N le_rfl
    have h3 : W.valuation (algebraMap K Ω (s N - b)) < W.valuation (algebraMap K Ω y) := by
      have h4 := valuation_sub_lt W.valuation h h1
      rwa [sub_sub_sub_cancel_left, ← map_sub] at h4
    have h5 := (hD.lt_iff _ _).mp h3
    rw [map_sub (algebraMap K L)] at h5
    have h6 := valuation_sub_lt w h5 h2
    rwa [sub_sub_sub_cancel_left] at h6
  · obtain ⟨N, hN⟩ := hlarge y hy
    obtain ⟨h1, h2⟩ := hN N le_rfl
    have h3 : w (algebraMap K L (s N - b)) < w (algebraMap K L y) := by
      have h4 := Valuation.map_add_lt w h2 h
      rwa [sub_add_sub_cancel, ← map_sub] at h4
    have h5 := (hD.lt_iff _ _).mpr h3
    rw [map_sub (algebraMap K Ω)] at h5
    have h6 := Valuation.map_add_lt W.valuation h1 h5
    rwa [sub_add_sub_cancel] at h6

/-- **The embedding as a function.** The limit in `L` of a limit `a` of `K`, and `0` if `a` is not a limit of `K`. -/
noncomputable def toFun (a : Ω) : L := by
  classical
  exact if ha : IsLimit K W a then Classical.choose (hD.exists_lt_iff ha) else 0

/-- **The embedding respects the valuations.** -/
theorem lt_iff_toFun {a : Ω} (ha : IsLimit K W a) (b y : K) (hy : y ≠ 0) :
    W.valuation (a - algebraMap K Ω b) < W.valuation (algebraMap K Ω y) ↔
      w (hD.toFun a - algebraMap K L b) < w (algebraMap K L y) := by
  have h := Classical.choose_spec (hD.exists_lt_iff ha) b y hy
  unfold toFun
  split_ifs
  exact h

/-- **The limit is unique.** -/
theorem eq_toFun {a : Ω} (ha : IsLimit K W a) {z : L}
    (hz : ∀ b y : K, y ≠ 0 → W.valuation (a - algebraMap K Ω b) <
      W.valuation (algebraMap K Ω y) → w (z - algebraMap K L b) < w (algebraMap K L y)) :
    z = hD.toFun a := by
  obtain ⟨u, hu0, hu⟩ := hD.exists_lt_one
  have hsmall : ∀ ε : ℝ≥0, 0 < ε → w (z - hD.toFun a) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hD.exists_pow_lt_eps hu hε
    obtain ⟨b, hb⟩ := ha (u ^ N) (pow_ne_zero N hu0)
    have h1 := hz b _ (pow_ne_zero N hu0) hb
    have h2 := (hD.lt_iff_toFun ha b _ (pow_ne_zero N hu0)).mp hb
    have h3 := valuation_sub_lt w h1 h2
    rw [sub_sub_sub_cancel_right] at h3
    exact h3.trans (hN N le_rfl)
  by_contra hne
  have hpos : 0 < w (z - hD.toFun a) :=
    zero_lt_iff.mpr ((map_ne_zero w).mpr (sub_ne_zero.mpr hne))
  exact lt_irrefl _ (hsmall _ hpos)

theorem toFun_algebraMap (b : K) : hD.toFun (algebraMap K Ω b) = algebraMap K L b := by
  refine (hD.eq_toFun (isLimit_algebraMap b) fun b' y hy h => ?_).symm
  rw [← map_sub] at h ⊢
  exact (hD.lt_iff _ _).mp h

theorem toFun_zero : hD.toFun (0 : Ω) = 0 := by
  rw [← map_zero (algebraMap K Ω), toFun_algebraMap, map_zero]

theorem toFun_one : hD.toFun (1 : Ω) = 1 := by
  rw [← map_one (algebraMap K Ω), toFun_algebraMap, map_one]

theorem toFun_add {a a' : Ω} (ha : IsLimit K W a) (ha' : IsLimit K W a') :
    hD.toFun (a + a') = hD.toFun a + hD.toFun a' := by
  refine (hD.eq_toFun (isLimit_add ha ha') fun b y hy h => ?_).symm
  obtain ⟨b₁, hb₁⟩ := ha y hy
  have h2 : W.valuation (a' - algebraMap K Ω (b - b₁)) < W.valuation (algebraMap K Ω y) := by
    rw [map_sub (algebraMap K Ω)]
    have h3 := valuation_sub_lt W.valuation h hb₁
    rwa [show a + a' - algebraMap K Ω b - (a - algebraMap K Ω b₁) =
      a' - (algebraMap K Ω b - algebraMap K Ω b₁) by ring] at h3
  have h4 := (hD.lt_iff_toFun ha b₁ y hy).mp hb₁
  have h5 := (hD.lt_iff_toFun ha' (b - b₁) y hy).mp h2
  rw [map_sub (algebraMap K L)] at h5
  have h6 := Valuation.map_add_lt w h4 h5
  rwa [show hD.toFun a - algebraMap K L b₁ +
    (hD.toFun a' - (algebraMap K L b - algebraMap K L b₁)) =
      hD.toFun a + hD.toFun a' - algebraMap K L b by ring] at h6

/-- **A value of `K`.** Each nonzero limit `a` of `K` has the value of an element `c` of `K`, both for `W` and for `w` after the embedding. -/
theorem exists_valuation_eq {a : Ω} (ha : IsLimit K W a) (ha0 : a ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ W.valuation a = W.valuation (algebraMap K Ω c) ∧
      w (hD.toFun a) = w (algebraMap K L c) := by
  obtain ⟨u, hu0, hu⟩ := hD.exists_lt_one
  obtain ⟨n, hn⟩ := hD.exists_pow_lt hu ha0
  obtain ⟨c, hc⟩ := ha (u ^ n) (pow_ne_zero n hu0)
  have hlt := hc.trans (hn n le_rfl)
  have hca : W.valuation (algebraMap K Ω c) = W.valuation a := by
    refine Valuation.map_eq_of_sub_lt W.valuation ?_
    rwa [Valuation.map_sub_swap]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, eq_comm, Valuation.zero_iff] at hca
    exact ha0 hca
  refine ⟨c, hc0, hca.symm, ?_⟩
  have h := (hD.lt_iff_toFun ha c c hc0).mp (by rwa [hca])
  exact Valuation.map_eq_of_sub_lt w h

/-- A bound of a limit by an element of `K`, both for `W` and for `w` after the embedding. -/
theorem exists_valuation_le {a : Ω} (ha : IsLimit K W a) :
    ∃ c : K, W.valuation a ≤ W.valuation (algebraMap K Ω c) ∧
      w (hD.toFun a) ≤ w (algebraMap K L c) := by
  by_cases ha0 : a = 0
  · refine ⟨0, ?_, ?_⟩
    · simp [ha0]
    · simp [ha0, hD.toFun_zero]
  · obtain ⟨c, -, h1, h2⟩ := hD.exists_valuation_eq ha ha0
    exact ⟨c, h1.le, h2.le⟩

/-- **The approximation of a product.** If `W g ≤ W c` and `w h ≤ w c` for some `c ∈ K`, then some `b ∈ K` has `W (g (a - b)) < W y` and `w (h (τ a - b)) < w y`. -/
theorem exists_mul_lt {a : Ω} (ha : IsLimit K W a) {g : Ω} {h : L} {c : K}
    (hg : W.valuation g ≤ W.valuation (algebraMap K Ω c)) (hh : w h ≤ w (algebraMap K L c))
    {y : K} (hy : y ≠ 0) :
    ∃ b : K, W.valuation (g * (a - algebraMap K Ω b)) < W.valuation (algebraMap K Ω y) ∧
      w (h * (hD.toFun a - algebraMap K L b)) < w (algebraMap K L y) := by
  have hWy : 0 < W.valuation (algebraMap K Ω y) :=
    zero_lt_iff.mpr ((map_ne_zero W.valuation).mpr ((map_ne_zero _).mpr hy))
  have hwy : 0 < w (algebraMap K L y) :=
    zero_lt_iff.mpr ((map_ne_zero w).mpr ((map_ne_zero _).mpr hy))
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, map_zero, le_zero_iff] at hg hh
    refine ⟨0, ?_, ?_⟩
    · rwa [map_mul, hg, zero_mul]
    · rwa [map_mul, hh, zero_mul]
  · have hyc : y / c ≠ 0 := div_ne_zero hy hc
    obtain ⟨b, hb⟩ := ha (y / c) hyc
    have hb' := (hD.lt_iff_toFun ha b (y / c) hyc).mp hb
    refine ⟨b, ?_, ?_⟩
    · have hWc : 0 < W.valuation (algebraMap K Ω c) :=
        zero_lt_iff.mpr ((map_ne_zero W.valuation).mpr ((map_ne_zero _).mpr hc))
      rw [map_mul]
      calc W.valuation g * W.valuation (a - algebraMap K Ω b)
          ≤ W.valuation (algebraMap K Ω c) * W.valuation (a - algebraMap K Ω b) :=
            mul_le_mul' hg le_rfl
        _ < W.valuation (algebraMap K Ω c) * W.valuation (algebraMap K Ω (y / c)) :=
            mul_lt_mul_of_pos_left hb hWc
        _ = W.valuation (algebraMap K Ω y) := by
            rw [← map_mul, ← map_mul, mul_div_cancel₀ y hc]
    · have hwc : 0 < w (algebraMap K L c) :=
        zero_lt_iff.mpr ((map_ne_zero w).mpr ((map_ne_zero _).mpr hc))
      rw [map_mul]
      calc w h * w (hD.toFun a - algebraMap K L b)
          ≤ w (algebraMap K L c) * w (hD.toFun a - algebraMap K L b) :=
            mul_le_mul' hh le_rfl
        _ < w (algebraMap K L c) * w (algebraMap K L (y / c)) :=
            mul_lt_mul_of_pos_left hb' hwc
        _ = w (algebraMap K L y) := by
            rw [← map_mul, ← map_mul, mul_div_cancel₀ y hc]

theorem isLimit_mul {a a' : Ω} (ha : IsLimit K W a) (ha' : IsLimit K W a') :
    IsLimit K W (a * a') := fun y hy => by
  obtain ⟨c', hc'W, -⟩ := hD.exists_valuation_le ha'
  obtain ⟨b₁, hb₁, -⟩ := hD.exists_mul_lt ha (h := (0 : L)) hc'W (by simp) hy
  obtain ⟨b₂, hb₂, -⟩ := hD.exists_mul_lt ha' (g := algebraMap K Ω b₁) (h := (0 : L)) le_rfl
    (by simp) hy
  refine ⟨b₁ * b₂, ?_⟩
  rw [map_mul]
  have h := Valuation.map_add_lt W.valuation hb₁ hb₂
  rwa [show a' * (a - algebraMap K Ω b₁) + algebraMap K Ω b₁ * (a' - algebraMap K Ω b₂) =
    a * a' - algebraMap K Ω b₁ * algebraMap K Ω b₂ by ring] at h

theorem toFun_mul {a a' : Ω} (ha : IsLimit K W a) (ha' : IsLimit K W a') :
    hD.toFun (a * a') = hD.toFun a * hD.toFun a' := by
  refine (hD.eq_toFun (hD.isLimit_mul ha ha') fun b y hy h => ?_).symm
  obtain ⟨c', hc'W, hc'w⟩ := hD.exists_valuation_le ha'
  obtain ⟨b₁, hb₁W, hb₁w⟩ := hD.exists_mul_lt ha hc'W hc'w hy
  obtain ⟨b₂, hb₂W, hb₂w⟩ := hD.exists_mul_lt ha' (g := algebraMap K Ω b₁)
    (h := algebraMap K L b₁) le_rfl le_rfl hy
  have h3 : W.valuation (algebraMap K Ω (b₁ * b₂ - b)) < W.valuation (algebraMap K Ω y) := by
    rw [map_sub (algebraMap K Ω), map_mul (algebraMap K Ω)]
    have h4 := valuation_sub_lt W.valuation (valuation_sub_lt W.valuation h hb₁W) hb₂W
    rwa [show a * a' - algebraMap K Ω b - a' * (a - algebraMap K Ω b₁) -
      algebraMap K Ω b₁ * (a' - algebraMap K Ω b₂) =
        algebraMap K Ω b₁ * algebraMap K Ω b₂ - algebraMap K Ω b by ring] at h4
  have h5 := (hD.lt_iff _ _).mp h3
  rw [map_sub (algebraMap K L), map_mul (algebraMap K L)] at h5
  have h6 := Valuation.map_add_lt w (Valuation.map_add_lt w hb₁w hb₂w) h5
  rwa [show hD.toFun a' * (hD.toFun a - algebraMap K L b₁) +
    algebraMap K L b₁ * (hD.toFun a' - algebraMap K L b₂) +
      (algebraMap K L b₁ * algebraMap K L b₂ - algebraMap K L b) =
        hD.toFun a * hD.toFun a' - algebraMap K L b by ring] at h6

theorem isLimit_inv {a : Ω} (ha : IsLimit K W a) : IsLimit K W a⁻¹ := by
  by_cases ha0 : a = 0
  · rw [ha0, inv_zero, ← map_zero (algebraMap K Ω)]
    exact isLimit_algebraMap 0
  obtain ⟨c, hc0, hac, -⟩ := hD.exists_valuation_eq ha ha0
  intro y hy
  have hycc : y * c * c ≠ 0 := mul_ne_zero (mul_ne_zero hy hc0) hc0
  obtain ⟨b₀, hb₁, hb₂⟩ : ∃ b₀ : K, W.valuation (a - algebraMap K Ω b₀) <
      W.valuation (algebraMap K Ω (y * c * c)) ∧
      W.valuation (a - algebraMap K Ω b₀) < W.valuation (algebraMap K Ω c) := by
    rcases le_total (W.valuation (algebraMap K Ω (y * c * c)))
      (W.valuation (algebraMap K Ω c)) with hle | hle
    · obtain ⟨b₀, hb⟩ := ha _ hycc
      exact ⟨b₀, hb, hb.trans_le hle⟩
    · obtain ⟨b₀, hb⟩ := ha _ hc0
      exact ⟨b₀, hb.trans_le hle, hb⟩
  have hb₀a : W.valuation (algebraMap K Ω b₀) = W.valuation a := by
    refine Valuation.map_eq_of_sub_lt W.valuation ?_
    rw [Valuation.map_sub_swap, hac]
    exact hb₂
  have hb₀ : algebraMap K Ω b₀ ≠ 0 := by
    intro h
    rw [h, map_zero, eq_comm, Valuation.zero_iff] at hb₀a
    exact ha0 hb₀a
  refine ⟨b₀⁻¹, ?_⟩
  have hid : a⁻¹ - algebraMap K Ω b₀⁻¹ =
      (algebraMap K Ω b₀ - a) * (a⁻¹ * (algebraMap K Ω b₀)⁻¹) := by
    rw [map_inv₀, sub_mul,
      show algebraMap K Ω b₀ * (a⁻¹ * (algebraMap K Ω b₀)⁻¹) = a⁻¹ by
        rw [mul_comm a⁻¹, ← mul_assoc, mul_inv_cancel₀ hb₀, one_mul],
      show a * (a⁻¹ * (algebraMap K Ω b₀)⁻¹) = (algebraMap K Ω b₀)⁻¹ by
        rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]]
  have hpos : 0 < W.valuation (a⁻¹ * (algebraMap K Ω b₀)⁻¹) :=
    zero_lt_iff.mpr ((map_ne_zero W.valuation).mpr
      (mul_ne_zero (inv_ne_zero ha0) (inv_ne_zero hb₀)))
  have hWc : W.valuation (algebraMap K Ω c) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr hc0)
  have hy' : W.valuation (algebraMap K Ω y) =
      W.valuation (algebraMap K Ω (y * c * c)) * W.valuation (a⁻¹ * (algebraMap K Ω b₀)⁻¹) := by
    simp only [map_mul, map_inv₀]
    rw [hb₀a, hac, ← mul_assoc, mul_inv_cancel_right₀ hWc, mul_inv_cancel_right₀ hWc]
  rw [hid, map_mul, Valuation.map_sub_swap, hy']
  exact mul_lt_mul_of_pos_right hb₁ hpos

theorem toFun_inv {a : Ω} (ha : IsLimit K W a) : hD.toFun a⁻¹ = (hD.toFun a)⁻¹ := by
  by_cases ha0 : a = 0
  · rw [ha0, inv_zero, hD.toFun_zero, inv_zero]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← hD.toFun_mul ha (hD.isLimit_inv ha), mul_inv_cancel₀ ha0, hD.toFun_one]

/-- **The field of the limits of `K`.** -/
def limitField : IntermediateField K Ω where
  carrier := {a | IsLimit K W a}
  mul_mem' ha ha' := hD.isLimit_mul ha ha'
  add_mem' ha ha' := isLimit_add ha ha'
  algebraMap_mem' b := isLimit_algebraMap b
  inv_mem' _ ha := hD.isLimit_inv ha

theorem mem_limitField {a : Ω} : a ∈ hD.limitField ↔ IsLimit K W a :=
  Iff.rfl

/-- **The embedding of the limits of `K` in the completion.** The map over `K` that sends the limit in `Ω` of a sequence of `K` to the limit of the same sequence in `L`. -/
noncomputable def limitEmbedding : hD.limitField →ₐ[K] L where
  toFun a := hD.toFun a
  map_one' := hD.toFun_one
  map_mul' a a' := hD.toFun_mul a.2 a'.2
  map_zero' := hD.toFun_zero
  map_add' a a' := hD.toFun_add a.2 a'.2
  commutes' b := hD.toFun_algebraMap b

/-- **The embedding respects the valuations.** For a limit `a` of `K` and `b, y ∈ K` with `y ≠ 0`, `W (a - b) < W y` if and only if `w (τ a - b) < w y`. -/
theorem lt_iff_limitEmbedding (a : hD.limitField) (b y : K) (hy : y ≠ 0) :
    W.valuation ((a : Ω) - algebraMap K Ω b) < W.valuation (algebraMap K Ω y) ↔
      w (hD.limitEmbedding a - algebraMap K L b) < w (algebraMap K L y) :=
  hD.lt_iff_toFun a.2 b y hy

/-- **The henselization consists of limits.** Each element of the henselization `K^h` of `K` in `Ω` is a limit of `K`. So `K^h` embeds in the completion `L` over `K` by `limitEmbedding`. This is the embedding of `F^h` in `F̂` of Volume 9, Section 7.2 of the handbook, facts (F2) and (F5). -/
theorem henselization_le_limitField [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k K]
    [Algebra k Ω] [IsScalarTower k K Ω] :
    (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange : Set Ω) ⊆
      hD.limitField := by
  intro z hz y hy
  obtain ⟨c, hc, hzc⟩ := exists_valuation_sub_lt_of_mem_henselization W hD.arch _ hz
    ((map_ne_zero (algebraMap K Ω)).mpr hy)
  obtain ⟨b, rfl⟩ := hc
  exact ⟨b, hzc⟩

end IsEmbeddingData

end Embedding

/-! ### Theorem 7.4.2, part 4, and Corollary 7.2.16, part 2 -/

section HR

universe u

variable {p r : ℕ} [hp : Fact p.Prime] {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] {W : ValuationSubring Ω}

/-- **Theorem 7.4.2, part 4.** Volume 9, Theorem 7.4.2, part 4, of the handbook (Theorem 6.11.2, part 4), in the case `d = r + 1`. Let `(K, V)` be in the setting of Target T3 with `[K̂ : K̂^p] = p ^ (r + 1)`. Let `x_1, ..., x_r, t` be elements of the henselization `K^h` of `K` in `Ω`, where the `x_i` are not zero and have free values. Let `k(x, t)` be dense in `K̂`, in the form that each element of `K` is a limit of elements of `k(x, t)`. Then HR(`K`) holds. -/
theorem hasRationalHenselianSubfield_of_dense_henselization [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K Ω] (hS : IsT2Setting r k K Ω V W) (hL : IsAnalyticCompletion p r V)
    {x : Fin r → Ω} {t : Ω}
    (hxh : ∀ i, x i ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hth : t ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hx : ∀ i, x i ≠ 0) (hfree : HasFreeValues W x)
    (hd : ∀ b y : K, y ≠ 0 → ∃ e ∈ adjoin k (insert t (Set.range x)),
      W.valuation (algebraMap K Ω b - e) < W.valuation (algebraMap K Ω y)) :
    HasRationalHenselianSubfield r k K V W := by
  obtain ⟨L, _, _, w, hequiv, hcomp, hK, hdeg⟩ := hL
  let _ : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  have _ : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hD : IsEmbeddingData V W w :=
    ⟨hS.comap_eq, hequiv, hcomp, fun e y he hy =>
      exists_valuation_pow_lt_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq he hy,
      exists_valuation_lt_one hS.data.ringKrullDim_eq⟩
  have hlim : ∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange,
      IsLimit K W z := fun z hz => hD.henselization_le_limitField (k := k) hz
  set ζ : Fin (r + 1) → L := fun i => hD.toFun ((Fin.cons t x : Fin (r + 1) → Ω) i) with hζ
  have hζ0 : ζ 0 = hD.toFun t := by simp [hζ]
  have hζs : ∀ i : Fin r, ζ i.succ = hD.toFun (x i) := fun i => by simp [hζ]
  have hrep : ∀ i : Fin r, ∃ c : K, c ≠ 0 ∧ W.valuation (x i) = W.valuation (algebraMap K Ω c) ∧
      w (ζ i.succ) = w (algebraMap K L c) := fun i => by
    rw [hζs]
    exact hD.exists_valuation_eq (hlim _ (hxh i)) (hx i)
  choose c hc0 hcW hcw using hrep
  have hmem : ∀ e ∈ adjoin k (insert t (Set.range x)), IsLimit K W e ∧
      hD.toFun e ∈ adjoin k (Set.range ζ) := by
    intro e he
    induction he using IntermediateField.adjoin_induction with
    | mem e he =>
      rcases he with rfl | ⟨i, rfl⟩
      · exact ⟨hlim _ hth, subset_adjoin k _ ⟨0, hζ0⟩⟩
      · exact ⟨hlim _ (hxh i), subset_adjoin k _ ⟨i.succ, hζs i⟩⟩
    | algebraMap a =>
      rw [IsScalarTower.algebraMap_apply k K Ω]
      refine ⟨isLimit_algebraMap _, ?_⟩
      rw [hD.toFun_algebraMap, ← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ a
    | add e e' _ _ he he' =>
      refine ⟨isLimit_add he.1 he'.1, ?_⟩
      rw [hD.toFun_add he.1 he'.1]
      exact add_mem he.2 he'.2
    | inv e _ he =>
      refine ⟨hD.isLimit_inv he.1, ?_⟩
      rw [hD.toFun_inv he.1]
      exact inv_mem he.2
    | mul e e' _ _ he he' =>
      refine ⟨hD.isLimit_mul he.1 he'.1, ?_⟩
      rw [hD.toFun_mul he.1 he'.1]
      exact mul_mem he.2 he'.2
  refine hasRationalHenselianSubfield_of_dense_completion hS hequiv hcomp hK hdeg ζ
    (fun i => ?_) (fun a ha => ?_) (fun z y hy => ?_)
  · rw [hcw i]
    exact (map_ne_zero w).mpr ((map_ne_zero _).mpr (hc0 i))
  · refine hfree a ?_
    simp only [hcw] at ha
    have h1 : w (algebraMap K L (∏ i, c i ^ a i)) = 1 := by
      rw [map_prod, map_prod]
      simpa only [map_zpow₀] using ha
    have h2 := (hD.eq_one_iff _).mpr h1
    rw [map_prod, map_prod] at h2
    rw [laurentMonomial, map_prod]
    simpa only [map_zpow₀, hcW] using h2
  · obtain ⟨_, ⟨y₀, rfl⟩, hy₀⟩ := hK y y hy
    have hy₀y : w (algebraMap K L y₀) = w y := by
      refine Valuation.map_eq_of_sub_lt w ?_
      rw [Valuation.map_sub_swap]
      exact hy₀
    have hy₀0 : y₀ ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, eq_comm, Valuation.zero_iff] at hy₀y
      exact hy hy₀y
    obtain ⟨_, ⟨b, rfl⟩, hzb⟩ := hK z (algebraMap K L y₀) ((map_ne_zero _).mpr hy₀0)
    obtain ⟨e, he, hbe⟩ := hd b y₀ hy₀0
    obtain ⟨hel, heA⟩ := hmem e he
    have h1 := (hD.lt_iff_toFun hel b y₀ hy₀0).mp (by rwa [Valuation.map_sub_swap])
    refine ⟨hD.toFun e, heA, ?_⟩
    rw [← hy₀y]
    have h2 := valuation_sub_lt w hzb h1
    rwa [sub_sub_sub_cancel_right] at h2

/-- **Corollary 7.2.16, part 2.** Volume 9, Corollary 7.2.16, part 2, of the handbook (Corollary 6.8.13, part 2), in the case `d = r + 1`. Let `(K, V)` be in the setting of Target T3 with `[K̂ : K̂^p] = p ^ (r + 1)`. Let `F'` be a field with `K ⊆ F' ⊆ K^h` inside `Ω`, with the restriction of `W`. If HR(`F'`) holds, then HR(`K`) holds. -/
theorem hasRationalHenselianSubfield_of_le_henselization [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K Ω] (hS : IsT2Setting r k K Ω V W) (hL : IsAnalyticCompletion p r V)
    (F' : IntermediateField k Ω) (hKF : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ F')
    (hFh : F' ≤ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hR : HasRationalHenselianSubfield r k F' (W.comap (algebraMap F' Ω)) W) :
    HasRationalHenselianSubfield r k K V W := by
  obtain ⟨x', t', hx', hfree', h⟩ := hR
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun e y he hy =>
    exists_valuation_pow_lt_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq he hy
  have hmap : (adjoin k (insert t' (Set.range x'))).map (IsScalarTower.toAlgHom k F' Ω) =
      adjoin k (insert (t' : Ω) (Set.range fun i => (x' i : Ω))) := by
    rw [IntermediateField.adjoin_map, Set.image_insert_eq, ← Set.range_comp]
    rfl
  refine hasRationalHenselianSubfield_of_dense_henselization hS hL (x := fun i => (x' i : Ω))
    (t := (t' : Ω)) (fun i => hFh (x' i).2) (hFh t'.2) (fun i h => hx' i (Subtype.ext h))
    (fun a ha => hfree' a ?_) (fun b y hy => ?_)
  · have h1 := valuation_eq_iff_of_comap_eq (rfl : W.comap (algebraMap F' Ω) = _)
      (laurentMonomial x' a) 1
    rw [← map_one (W.comap (algebraMap F' Ω)).valuation, h1, map_one, map_one]
    simpa only [laurentMonomial, map_prod, map_zpow₀, IntermediateField.algebraMap_apply]
      using ha
  · have hb : algebraMap K Ω b ∈ henselization W.valuation
        ((adjoin k (insert t' (Set.range x'))).map (IsScalarTower.toAlgHom k F' Ω)) :=
      h ⟨⟨algebraMap K Ω b, hKF ⟨b, rfl⟩⟩, rfl⟩
    rw [hmap] at hb
    exact exists_valuation_sub_lt_of_mem_henselization W harch _ hb
      ((map_ne_zero (algebraMap K Ω)).mpr hy)

end HR

end T3RationalHenselian

end Singularity
