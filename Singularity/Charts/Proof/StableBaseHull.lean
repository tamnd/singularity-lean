/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Singularity.Charts.GaussFlow
import Singularity.Charts.HahnPerfect
import Singularity.Charts.Proof.BallLifting

/-!
# The perfect henselian hull of a base

This file is the first part of the stable base of Lemma AB for Statement C (Volume 10, Section 21.3, #1435). For a subfield `E` of `Ω = κ((t^ℝ))` and a tuple `α`, the hull of `E` at `α` is `E(α)^{perf, h}`: the henselization of the perfect closure of `E(α)` in `Ω`. The stable base is the largest subfield `E` of `F` such that every signed word of letters at every Gauss tuple `α` maps `E` into this hull. This file proves the facts about the hull that the stable base needs.

## Main definitions and results

* `Charts.perfHull`: the perfect closure of a subfield `E` in `Ω`, the elements `x` with `x^(p^n) ∈ E` for some `n`.
* `Charts.hensPerf`: the hull `E(α)^{perf, h}`.
* `Charts.mem_hensPerf_of_pow_mem`: the hull is perfect when `κ` is perfect.
* `Charts.henselization_hensPerf`: the hull is henselian, `(E(α)^{perf, h})^h = E(α)^{perf, h}`.
* `Charts.image_henselization_subset_of_subset`: an isometric `g` with `g(F) ⊆ F'` has `g(F^h) ⊆ F'^h`.
* `Charts.image_hensPerf_subset_of_le`: an isometric automorphism that maps `E(α)` into a hull maps the hull of `E` at `α` into it.
* `Charts.image_hensPerf_subset`: an isometric automorphism that fixes `k` and `α` and maps `E` into the hull maps the hull into itself.
* `Charts.eqOn_hensPerf`: two isometric automorphisms that agree on `E(α)` agree on the hull.

## The choices

The hull takes the perfect closure first and the henselization second. In `Ω` the two orders give the same field, and this order makes the hull a henselization, so the lemmas of `Singularity/Charts/Henselization.lean` apply to it at once. The perfect closure is the one of Mathlib, `perfectClosure`, read over `k`. The lemma `Charts.eqOn_hensPerf` uses only that the Frobenius of `Ω` is injective, so it has no hypothesis on `κ`. The lemmas that take `p`-th roots ask that `κ` is perfect of characteristic `p`, so that `Ω` is perfect (Theorem 5.1.6(b), `Singularity.HahnField.perfectRing`).
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ### The perfect closure -/

/-- The perfect closure of the subfield `E` in `Ω`, as a subfield over `k`: the elements `x` of `Ω` with `x^(q^n) ∈ E` for some `n`, where `q` is the exponential characteristic. -/
noncomputable def perfHull (E : IntermediateField k Ω) : IntermediateField k Ω :=
  (perfectClosure E Ω).restrictScalars k

/-- An element lies in the perfect closure of `E` if and only if one of its `q^n`-th powers lies in `E`, for `q` the exponential characteristic of `Ω`. -/
theorem mem_perfHull' {E : IntermediateField k Ω} {x : Ω} :
    x ∈ perfHull E ↔ ∃ n : ℕ, x ^ ringExpChar Ω ^ n ∈ E := by
  have : ExpChar E (ringExpChar Ω) := (algebraMap E Ω).expChar (algebraMap E Ω).injective _
  rw [perfHull, IntermediateField.mem_restrictScalars, mem_perfectClosure_iff_pow_mem (ringExpChar Ω)]
  exact exists_congr fun n => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- In characteristic `p`, an element lies in the perfect closure of `E` if and only if one of its `p^n`-th powers lies in `E`. -/
theorem mem_perfHull (p : ℕ) [Fact p.Prime] [CharP Ω p] {E : IntermediateField k Ω} {x : Ω} :
    x ∈ perfHull E ↔ ∃ n : ℕ, x ^ p ^ n ∈ E := by
  rw [mem_perfHull', ringExpChar.eq Ω p]

/-- The perfect closure of `E` contains `E`. -/
theorem le_perfHull (E : IntermediateField k Ω) : E ≤ perfHull E :=
  fun x hx => mem_perfHull'.2 ⟨0, by rwa [pow_zero, pow_one]⟩

/-- The perfect closure is monotone. -/
theorem perfHull_mono {E E' : IntermediateField k Ω} (h : E ≤ E') : perfHull E ≤ perfHull E' :=
  fun _ hx => mem_perfHull'.2 ((mem_perfHull'.1 hx).imp fun _ hn => h hn)

/-- The perfect closure is closed under `p`-th roots in `Ω`. -/
theorem mem_perfHull_of_pow_mem (p : ℕ) [Fact p.Prime] [CharP Ω p] {E : IntermediateField k Ω}
    {x : Ω} (hx : x ^ p ∈ perfHull E) : x ∈ perfHull E := by
  obtain ⟨n, hn⟩ := (mem_perfHull p).1 hx
  exact (mem_perfHull p).2 ⟨n + 1, by rwa [pow_succ', pow_mul]⟩

/-- If `κ` is perfect of characteristic `p`, so is `Ω` (Theorem 5.1.6(b)). -/
theorem perfectRing_hahnSeries (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing κ p] :
    PerfectRing Ω p := by
  have : ExpChar κ p := (HahnSeries.C : κ →+* Ω).expChar HahnSeries.C_injective p
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  exact HahnField.perfectRing (Γ := ℝ) (κ := κ) p fun γ =>
    ⟨γ / p, by rw [nsmul_eq_mul]; field_simp⟩

/-- If `κ` is perfect of characteristic `p`, the perfect closure of `E` in `Ω` is a perfect field. -/
theorem perfectField_perfHull (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing κ p]
    (E : IntermediateField k Ω) : PerfectField (perfHull E) := by
  have := perfectRing_hahnSeries (κ := κ) p
  have : ExpChar (perfHull E) p :=
    (algebraMap (perfHull E) Ω).expChar (algebraMap (perfHull E) Ω).injective p
  have : PerfectRing (perfHull E) p := PerfectRing.ofSurjective _ p fun z => by
    set w := (frobeniusEquiv Ω p).symm z
    have hw : w ^ p = z := by
      rw [← frobenius_def]
      exact frobenius_apply_frobeniusEquiv_symm Ω p _
    have hz : w ^ p ∈ perfHull E := hw ▸ z.2
    exact ⟨⟨w, mem_perfHull_of_pow_mem p hz⟩, Subtype.ext (by rw [frobenius_def]; exact hw)⟩
  exact PerfectRing.toPerfectField _ p

/-! ### The hull -/

/-- The hull `E(α)^{perf, h}` of the subfield `E` at the tuple `α`: the henselization of the perfect closure of `E(α)` in `Ω`. -/
noncomputable def hensPerf (E : IntermediateField k Ω) {ι : Type*} (α : ι → Ω) :
    IntermediateField k Ω :=
  henselizationField (perfHull (adjoinTuple E α))

variable {ι : Type*}

/-- The hull of `E` at `α` contains `E(α)`. -/
theorem adjoinTuple_le_hensPerf (E : IntermediateField k Ω) (α : ι → Ω) :
    adjoinTuple E α ≤ hensPerf E α :=
  (le_perfHull _).trans (le_henselizationField _)

/-- The hull of `E` at `α` contains `E`. -/
theorem le_hensPerf (E : IntermediateField k Ω) (α : ι → Ω) : E ≤ hensPerf E α :=
  fun _ hx => adjoinTuple_le_hensPerf E α
    (IntermediateField.subset_adjoin k _ (Set.mem_union_left _ hx))

/-- The hull of `E` at `α` contains each `α i`. -/
theorem apply_mem_hensPerf (E : IntermediateField k Ω) (α : ι → Ω) (i : ι) : α i ∈ hensPerf E α :=
  adjoinTuple_le_hensPerf E α
    (IntermediateField.subset_adjoin k _ (Set.mem_union_right _ (Set.mem_range_self i)))

/-- The hull is monotone in the base. -/
theorem hensPerf_mono {E E' : IntermediateField k Ω} (h : E ≤ E') (α : ι → Ω) :
    hensPerf E α ≤ hensPerf E' α :=
  henselizationField_mono (perfHull_mono (IntermediateField.adjoin.mono k _ _
    (Set.union_subset_union_left _ h)))

/-- If `κ` is perfect of characteristic `p`, the hull is closed under `p`-th roots in `Ω`. The perfect closure `P` of `E(α)` is a perfect field, so `x` with `x^p ∈ P^h` is separable over `P`, and a `p`-th root in `P` of an element of `P` near `x^p` is near `x`. -/
theorem mem_hensPerf_of_pow_mem (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing κ p]
    {E : IntermediateField k Ω} {α : ι → Ω} {x : Ω} (hx : x ^ p ∈ hensPerf E α) :
    x ∈ hensPerf E α := by
  have := perfectField_perfHull (κ := κ) p (adjoinTuple E α)
  have := perfectRing_hahnSeries (κ := κ) p
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨hsep, hlim⟩ := mem_henselizationField.1 hx
  refine mem_henselizationField.2 ⟨PerfectField.separable_of_irreducible
    (minpoly.irreducible (IsIntegral.of_pow (Nat.pos_of_ne_zero hp) hsep.isIntegral)), ?_⟩
  intro ε hε
  obtain ⟨c, hc, hxc⟩ := hlim (ε ^ p) (pow_pos hε p)
  set w := (frobeniusEquiv Ω p).symm c
  have hw : w ^ p = c := by
    rw [← frobenius_def]
    exact frobenius_apply_frobeniusEquiv_symm Ω p _
  refine ⟨w, mem_perfHull_of_pow_mem p (hw ▸ hc), ?_⟩
  rw [← pow_lt_pow_iff_left₀ zero_le zero_le hp, ← map_pow, sub_pow_expChar, hw]
  exact hxc

/-- The hull is henselian: `(E(α)^{perf, h})^h = E(α)^{perf, h}`. -/
theorem henselization_hensPerf (E : IntermediateField k Ω) (α : ι → Ω) :
    henselization (hensPerf E α) = hensPerf E α := by
  rw [hensPerf, henselization_eq_of_le (le_henselizationField _) le_rfl, coe_henselizationField]

/-! ### Images of the hull -/

/-- An element separable over `F` is mapped by a ring automorphism `g` of `Ω` with `g(F) ⊆ F'` to an element separable over `F'`. -/
theorem isSeparable_image_of_image_subset {F F' : IntermediateField k Ω} (g : Ω ≃+* Ω)
    (hgF : g '' (F : Set Ω) ⊆ F') {f : Ω} (hf : IsSeparable F f) : IsSeparable F' (g f) := by
  have hmem : ∀ x : F, g x ∈ F' := fun x => hgF ⟨x, x.2, rfl⟩
  let φ : F →+* F' :=
    { toFun := fun x => ⟨g x, hmem x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hφ : (algebraMap F' Ω).comp φ = (g : Ω →+* Ω).comp (algebraMap F Ω) :=
    RingHom.ext fun _ => rfl
  have hroot : Polynomial.aeval (g f) ((minpoly F f).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ]
    have h := Polynomial.hom_eval₂ (p := minpoly F f) (f := algebraMap F Ω) (g := (g : Ω →+* Ω)) f
    rw [← Polynomial.aeval_def, minpoly.aeval, map_zero] at h
    exact h.symm
  have hs : (minpoly F f).Separable := hf
  exact (hs.map (f := φ)).of_dvd (minpoly.dvd F' (g f) hroot)

/-- An isometric ring automorphism `g` of `Ω` with `g(F) ⊆ F'` maps `F^h` into `F'^h`. -/
theorem image_henselization_subset_of_subset {F F' : IntermediateField k Ω} {g : Ω ≃+* Ω}
    (hg : IsIsometric g) (hgF : g '' (F : Set Ω) ⊆ F') : g '' henselization F ⊆ henselization F' := by
  rintro _ ⟨f, ⟨hsep, hlim⟩, rfl⟩
  refine ⟨isSeparable_image_of_image_subset g hgF hsep, fun ε hε => ?_⟩
  obtain ⟨c, hc, h1⟩ := hlim ε hε
  exact ⟨g c, hgF ⟨c, hc, rfl⟩, by rwa [← map_sub, hg]⟩

/-- An element whose `p^n`-th power lies in the hull lies in the hull, when `κ` is perfect of characteristic `p`. -/
theorem mem_hensPerf_of_pow_pow_mem (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing κ p]
    {E : IntermediateField k Ω} {α : ι → Ω} :
    ∀ (n : ℕ) {x : Ω}, x ^ p ^ n ∈ hensPerf E α → x ∈ hensPerf E α
  | 0, x, hx => by rwa [pow_zero, pow_one] at hx
  | n + 1, x, hx => mem_hensPerf_of_pow_mem p
      (mem_hensPerf_of_pow_pow_mem p n (by rwa [← pow_mul, ← pow_succ']))

/-- A ring automorphism `w` of `Ω` that fixes `k` maps `E(α)` into a subfield `T` if it maps `E` and each `α i` into `T`. -/
theorem apply_mem_of_mem_adjoinTuple {E T : IntermediateField k Ω} {α : ι → Ω} {w : Ω ≃+* Ω}
    (hk : FixesGround k w) (hE : ∀ e ∈ E, w e ∈ T) (hα : ∀ i, w (α i) ∈ T) :
    ∀ x ∈ adjoinTuple E α, w x ∈ T := by
  let wk : Ω ≃ₐ[k] Ω := AlgEquiv.ofRingEquiv (f := w) hk
  have h : (adjoinTuple E α).map (wk : Ω →ₐ[k] Ω) ≤ T := by
    rw [adjoinTuple, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy | ⟨i, rfl⟩, rfl⟩
    · exact hE y hy
    · exact hα i
  exact fun x hx => h ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

/-- An isometric ring automorphism `w` of `Ω` that maps `E(α)` into the hull of `E'` at `α'` maps the hull of `E` at `α` into it, when `κ` is perfect of characteristic `p`. It maps the perfect closure of `E(α)` into the target since the target is perfect, and its henselization since the target is henselian. -/
theorem image_hensPerf_subset_of_le (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing κ p]
    {E E' : IntermediateField k Ω} {ι' : Type*} {α : ι → Ω} {α' : ι' → Ω} {w : Ω ≃+* Ω}
    (hw : IsIsometric w) (h : ∀ x ∈ adjoinTuple E α, w x ∈ hensPerf E' α') :
    ∀ x ∈ hensPerf E α, w x ∈ hensPerf E' α' := by
  have h2 : w '' (perfHull (adjoinTuple E α) : Set Ω) ⊆ hensPerf E' α' := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := (mem_perfHull p).1 hx
    refine mem_hensPerf_of_pow_pow_mem p n ?_
    rw [← map_pow]
    exact h _ hn
  intro x hx
  have h3 := image_henselization_subset_of_subset hw h2 ⟨x, mem_henselizationField.1 hx, rfl⟩
  rwa [henselization_hensPerf] at h3

/-- An isometric ring automorphism `w` of `Ω` that fixes `k` and each `α i`, and maps `E` into the hull of `E` at `α`, maps the hull into itself, when `κ` is perfect of characteristic `p`. -/
theorem image_hensPerf_subset (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing κ p]
    {E : IntermediateField k Ω} {α : ι → Ω} {w : Ω ≃+* Ω} (hw : IsIsometric w)
    (hk : FixesGround k w) (hα : ∀ i, w (α i) = α i) (hE : ∀ e ∈ E, w e ∈ hensPerf E α) :
    ∀ x ∈ hensPerf E α, w x ∈ hensPerf E α :=
  image_hensPerf_subset_of_le p hw (apply_mem_of_mem_adjoinTuple hk hE fun i => by
    rw [hα]
    exact apply_mem_hensPerf E α i)

/-- Two isometric ring automorphisms of `Ω` that agree on `E(α)` agree on the hull of `E` at `α`. The automorphism `w'⁻¹ w` fixes `E(α)`, hence the perfect closure because the Frobenius of `Ω` is injective, hence its henselization (`Charts.apply_eq_of_mem_henselization`). -/
theorem eqOn_hensPerf {E : IntermediateField k Ω} {α : ι → Ω} {w w' : Ω ≃+* Ω}
    (hw : IsIsometric w) (hw' : IsIsometric w') (h : ∀ x ∈ adjoinTuple E α, w x = w' x) :
    ∀ x ∈ hensPerf E α, w x = w' x := by
  set j := w.trans w'.symm
  have hj : IsIsometric j := fun f => (hw'.symm (w f)).trans (hw f)
  have hfix : ∀ x ∈ adjoinTuple E α, j x = x := fun x hx => by
    rw [RingEquiv.trans_apply, h x hx, RingEquiv.symm_apply_apply]
  have hfixP : ∀ x ∈ perfHull (adjoinTuple E α), j x = x := fun x hx => by
    obtain ⟨n, hn⟩ := mem_perfHull'.1 hx
    have h0 : (j x - x) ^ ringExpChar Ω ^ n = 0 := by
      rw [sub_pow_expChar_pow, ← map_pow, hfix _ hn, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h0)
  intro x hx
  have := apply_eq_of_mem_henselization hj hfixP (mem_henselizationField.1 hx)
  rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq] at this
  exact this

end Singularity.Charts
