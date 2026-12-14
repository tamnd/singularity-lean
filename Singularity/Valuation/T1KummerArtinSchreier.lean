/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1TameExtension

/-!
# No immediate Artin-Schreier extension of `K(x ^ (1 / n))`

This file is part of the Lean proof of Target T1 (milestone S10). It proves the hypothesis `Singularity.T1KummerArtinSchreierClosed k ε p` of `Singularity/Valuation/T1TameExtension.lean`. Thus `K = B^h` is algebraically maximal in `Ω`, and H2 holds for `K` with no named hypothesis. Here `k` is algebraically closed of characteristic `p`, `Ω` is the algebraic closure of the field `LF` of locally finite Hahn series, and `W` is the valuation ring of `Ω`.

## Main definitions

* `Singularity.hahnScale Γ' k n`: for `n ≠ 0`, the ring map `k((Γ')) → k((Γ'))` that sends `∑ a_g t ^ g` to `∑ a_g t ^ (n • g)`.
* `Singularity.lfScale Γ' k n`: the same map on `LF`.
* `Singularity.hahnClosureScale Γ' k n`: a field map `ψ : Ω → Ω` that extends `Singularity.lfScale Γ' k n`.

## Main results

* `Singularity.hahnClosure_valuation_hahnClosureScale`: **`ψ` multiplies the values by `n`.** For each `z ∈ Ω`, `v(ψ z) = v(z) ^ n`.
* `Singularity.hahnClosureScale_mem_t1Base`: `ψ` sends `K` into `K`.
* `Singularity.t1KummerArtinSchreierClosed`: **the hypothesis `Singularity.T1KummerArtinSchreierClosed k ε p` holds.**
* `Singularity.isAlgebraicallyMaximalWithin_t1Base`: `K = B^h` has no proper immediate algebraic extension inside `Ω`.
* `Singularity.t1AlgebraicallyMaximal_of_isAlgClosed`: `Singularity.T1AlgebraicallyMaximal k ε` holds.
* `Singularity.isTranscendentalApproximationType_t1Base_of_isAlgClosed`: **H2 for `K = B^h`.** The only hypothesis is that `k` is algebraically closed of characteristic `p`.

## The proof

Let `n` be prime to `p`, let `y_i ^ n = x_i`, and let `K_n = K(y)`. Let `θ ^ p - θ ∈ K_n`, and let `K_n(θ)` be immediate over `K_n`. We show that `θ ∈ K_n`.

Step 1 (the map `ψ`). The map `t ^ g ↦ t ^ (n • g)` is a field map of `LF` into `LF`. It multiplies the order by `n`. The field `Ω` is algebraic over `LF` and algebraically closed, so the map extends to a field map `ψ : Ω → Ω`.

Step 2 (values). Let `z ∈ Ω` have degree `d` over `LF`, and let `c` be the constant coefficient of its minimal polynomial. The field `LF` is henselian, so all conjugates of `z` have the same value, and `v(z) ^ d = v(c)`. The element `ψ z` is a root of the image of the minimal polynomial. The valuation ring of `LF` is also the valuation ring of `LF` for the scaled embedding. So `v(ψ z) ^ d = v(ψ c) = v(c) ^ n`, and `v(ψ z) = v(z) ^ n`. In particular `z ∈ W` if and only if `ψ z ∈ W`. So `ψ` keeps the henselian property of subfields.

Step 3 (`ψ(K) ⊆ K`). The map `ψ` fixes the constants and sends `x_i` to `x_i ^ n`. The image of `ψ` is algebraically closed and contains `x_i ^ n`, so it contains `x_i` and `B = k(x)`. The field `K` is algebraic over `B`, so `K` is in the image of `ψ`. Thus `ψ⁻¹(K)` is isomorphic to `K` by `ψ`, and it is henselian. It contains `B`, because `ψ(x_i) = x_i ^ n`. The henselization `K` is the smallest henselian field that contains `B`. So `K ⊆ ψ⁻¹(K)`.

Step 4 (`ψ(K_n) = K`). Let `ζ ∈ k` be a primitive `n`-th root of unity. Then `ψ(y_i) ^ n = x_i ^ n`, so `ψ(y_i) = ζ ^ m x_i` for some `m`. Thus `ψ(K_n) ⊆ K`. Also `x_i = ψ(y_i / ζ ^ m)`, so `ψ(K_n)` contains `B`. The field `K_n` is algebraic over `K`, so it is henselian, and `ψ(K_n)` is henselian. Thus `K ⊆ ψ(K_n)`.

Step 5 (Theorem A). Put `θ' = ψ θ`. Then `θ' ^ p - θ' = ψ(θ ^ p - θ) ∈ K`. By Step 4, each element of `K(θ')` is `ψ z` for some `z ∈ K_n(θ)`. If `z ≠ 0`, there is `a ∈ K_n` with `v(z - a) < v(z)`. Then `ψ a ∈ K`, and `v(ψ z - ψ a) = v(z - a) ^ n < v(z) ^ n = v(ψ z)`. So `K(θ')` is immediate over `K`. Theorem A (`Singularity.artinSchreier_mem_t1Base`) gives `θ' ∈ K ⊆ ψ(K_n)`. The map `ψ` is injective, so `θ ∈ K_n`.

Steps 3 and 4 make precise the remark that `K(x ^ (1 / n))` is a copy of `K`, with the value group scaled by `1 / n`.

## What is not proved

* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Definition 4.2.1 and Theorem 4.2.5 (algebraically maximal fields).
* The audit of H2 for `K = k(x)^h`, Section 5, Step 4.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IntermediateField Polynomial

namespace Singularity

section Scale

variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Field k]

variable (Γ') in
/-- The map `g ↦ n • g` of `Γ'`. -/
def nsmulHom (n : ℕ) : Γ' →+ Γ' where
  toFun g := n • g
  map_zero' := nsmul_zero n
  map_add' a b := nsmul_add a b n

/-- For `n ≠ 0`, the map `g ↦ n • g` keeps the order. -/
theorem nsmulHom_le_iff {n : ℕ} (hn : n ≠ 0) (g g' : Γ') :
    nsmulHom Γ' n g ≤ nsmulHom Γ' n g' ↔ g ≤ g' :=
  (nsmul_right_strictMono hn).le_iff_le

/-- For `n ≠ 0`, the map `g ↦ n • g` is injective. -/
theorem nsmulHom_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (nsmulHom Γ' n) :=
  (nsmul_right_strictMono hn).injective

/-- If `n • δ ≤ C` with `n ≠ 0`, then `δ ≤ max C 0`. -/
theorem le_max_of_nsmul_le {n : ℕ} (hn : n ≠ 0) {δ C : Γ'} (h : n • δ ≤ C) : δ ≤ max C 0 := by
  rcases le_total δ 0 with h0 | h0
  · exact h0.trans (le_max_right C 0)
  · exact (le_self_nsmul h0 hn).trans (h.trans (le_max_left C 0))

variable (Γ' k) in
/-- **The scaling map.** For `n ≠ 0`, the ring map `k((Γ')) → k((Γ'))` that sends `∑ a_g t ^ g` to `∑ a_g t ^ (n • g)`. -/
noncomputable def hahnScale (n : ℕ) [NeZero n] : HahnSeries Γ' k →+* HahnSeries Γ' k :=
  HahnSeries.embDomainRingHom (nsmulHom Γ' n) (nsmulHom_injective (NeZero.ne n))
    (nsmulHom_le_iff (NeZero.ne n))

variable {n : ℕ} [NeZero n]

/-- The scaling map is `HahnSeries.embDomain` for the map `g ↦ n • g`. -/
theorem hahnScale_apply (f : HahnSeries Γ' k) :
    hahnScale Γ' k n f = HahnSeries.embDomain
      ⟨⟨nsmulHom Γ' n, nsmulHom_injective (NeZero.ne n)⟩, nsmulHom_le_iff (NeZero.ne n) _ _⟩ f :=
  rfl

/-- The scaling map sends `r t ^ g` to `r t ^ (n • g)`. -/
theorem hahnScale_single (g : Γ') (r : k) :
    hahnScale Γ' k n (HahnSeries.single g r) = HahnSeries.single (n • g) r := by
  rw [hahnScale_apply, HahnSeries.embDomain_single]
  rfl

/-- The scaling map fixes the constants. -/
theorem hahnScale_C (r : k) : hahnScale Γ' k n (HahnSeries.C r) = HahnSeries.C r :=
  HahnSeries.embDomainRingHom_C

/-- The scaling map multiplies the order by `n`. -/
theorem orderTop_hahnScale (f : HahnSeries Γ' k) :
    (hahnScale Γ' k n f).orderTop = WithTop.map (fun g => n • g) f.orderTop := by
  rw [hahnScale_apply, HahnSeries.orderTop_embDomain]
  rfl

/-- The support of the scaled series is in `n` times the support. -/
theorem support_hahnScale_subset (f : HahnSeries Γ' k) :
    (hahnScale Γ' k n f).support ⊆ (fun g => n • g) '' f.support := by
  rw [hahnScale_apply]
  exact HahnSeries.support_embDomain_subset

/-- The scaling map keeps the locally finite series. -/
theorem hahnLocallyFinite_hahnScale {f : HahnSeries Γ' k} (hf : HahnLocallyFinite f) :
    HahnLocallyFinite (hahnScale Γ' k n f) := by
  intro C
  refine ((hf (max C 0)).image fun g => n • g).subset ?_
  rintro _ ⟨hg, hgC⟩
  obtain ⟨δ, hδ, rfl⟩ := support_hahnScale_subset f hg
  exact ⟨δ, ⟨hδ, le_max_of_nsmul_le (NeZero.ne n) hgC⟩, rfl⟩

variable [Archimedean Γ']

variable (Γ' k n) in
/-- **The scaling map of `LF`.** The map `∑ a_g t ^ g ↦ ∑ a_g t ^ (n • g)` of the field `LF` of locally finite Hahn series. -/
noncomputable def lfScale : locallyFiniteSubfield Γ' k →+* locallyFiniteSubfield Γ' k :=
  ((hahnScale Γ' k n).comp (locallyFiniteSubfield Γ' k).subtype).codRestrict _ fun a =>
    hahnLocallyFinite_hahnScale a.2

/-- The Hahn series of the scaled element is the scaled Hahn series. -/
theorem coe_lfScale (a : locallyFiniteSubfield Γ' k) :
    (lfScale Γ' k n a : HahnSeries Γ' k) = hahnScale Γ' k n a :=
  rfl

end Scale

section Values

variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k]

/-- Two elements of `LF` with the same order have the same value in `Ω`. -/
theorem hahnClosure_valuation_eq_of_orderTop_eq {a b : locallyFiniteSubfield Γ' k} (hb : b ≠ 0)
    (h : (a : HahnSeries Γ' k).orderTop = (b : HahnSeries Γ' k).orderTop) :
    (hahnClosureValuationSubring Γ' k).valuation
        (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a) =
      (hahnClosureValuationSubring Γ' k).valuation
        (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) b) := by
  have hb' : (b : HahnSeries Γ' k) ≠ 0 := fun h0 => hb (Subtype.ext h0)
  have hc : ((a / b : locallyFiniteSubfield Γ' k) : HahnSeries Γ' k).orderTop = 0 := by
    have hcb : ((a / b : locallyFiniteSubfield Γ' k) : HahnSeries Γ' k) * b = a := by
      rw [← Subfield.coe_mul, div_mul_cancel₀ a hb]
    have h2 := congrArg HahnSeries.orderTop hcb
    rw [HahnSeries.orderTop_mul, h, ← HahnSeries.order_eq_orderTop_of_ne_zero hb'] at h2
    have h3 : ((a / b : locallyFiniteSubfield Γ' k) : HahnSeries Γ' k).orderTop +
        ((b : HahnSeries Γ' k).order : WithTop Γ') = 0 + ((b : HahnSeries Γ' k).order : WithTop Γ') := by
      rw [zero_add]
      exact h2
    exact (WithTop.add_right_inj WithTop.coe_ne_top).1 h3
  have h1 : (hahnClosureValuationSubring Γ' k).valuation
      (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (a / b)) = 1 :=
    le_antisymm ((hahnClosure_valuation_le_one_iff _).2 hc.ge)
      (not_lt.1 fun hlt => ((hahnClosure_valuation_lt_one_iff _).1 hlt).ne' hc)
  rw [← div_mul_cancel₀ a hb, map_mul, map_mul, h1, one_mul]

variable {n : ℕ} [NeZero n]

/-- **The scaling map of `LF` multiplies the values by `n`.** -/
theorem hahnClosure_valuation_lfScale (a : locallyFiniteSubfield Γ' k) :
    (hahnClosureValuationSubring Γ' k).valuation
        (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfScale Γ' k n a)) =
      (hahnClosureValuationSubring Γ' k).valuation
        (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a) ^ n := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [map_zero, zero_pow (NeZero.ne n)]
  have ha' : (a : HahnSeries Γ' k) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have hf := (HahnSeries.order_eq_orderTop_of_ne_zero ha').symm
  rw [← map_pow, ← map_pow]
  refine hahnClosure_valuation_eq_of_orderTop_eq (pow_ne_zero n ha) ?_
  rw [coe_lfScale, orderTop_hahnScale, SubmonoidClass.coe_pow, hahn_orderTop_pow hf n, hf,
    WithTop.map_coe]

/-- The valuation ring of `LF` is also the valuation ring of `LF` for the scaled embedding `LF → LF → Ω`. -/
theorem comap_lfScale :
    (hahnClosureValuationSubring Γ' k).comap
        ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).comp (lfScale Γ' k n)) =
      locallyFiniteValuationSubring Γ' k := by
  ext a
  rw [ValuationSubring.mem_comap, RingHom.comp_apply, mem_hahnClosureValuationSubring_iff,
    mem_locallyFiniteValuationSubring, coe_lfScale, orderTop_hahnScale]
  generalize (a : HahnSeries Γ' k).orderTop = x
  induction x using WithTop.recTopCoe with
  | top => exact Iff.rfl
  | coe g =>
    rw [WithTop.map_coe, ← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact nsmul_nonneg_iff (NeZero.ne n)

end Values

section ScaleMap

variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k]

variable (Γ' k) in
/-- A copy of `Ω`. It carries the `LF`-algebra structure `LF → LF → Ω` of the scaling map `Singularity.lfScale Γ' k n`. -/
def ScaledHahnClosure (_n : ℕ) : Type _ :=
  HahnClosure Γ' k

/-- The field structure of the copy of `Ω`. -/
noncomputable instance ScaledHahnClosure.instField (n : ℕ) : Field (ScaledHahnClosure Γ' k n) :=
  inferInstanceAs (Field (HahnClosure Γ' k))

/-- The copy of `Ω` is algebraically closed. -/
instance ScaledHahnClosure.instIsAlgClosed (n : ℕ) : IsAlgClosed (ScaledHahnClosure Γ' k n) :=
  inferInstanceAs (IsAlgClosed (HahnClosure Γ' k))

/-- The `LF`-algebra structure of the copy of `Ω` from the scaling map. -/
noncomputable instance ScaledHahnClosure.instAlgebra (n : ℕ) [NeZero n] :
    Algebra (locallyFiniteSubfield Γ' k) (ScaledHahnClosure Γ' k n) :=
  RingHom.toAlgebra (S := ScaledHahnClosure Γ' k n)
    ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).comp (lfScale Γ' k n))

variable (Γ' k) in
/-- The valuation ring `W` of `Ω`, as a valuation ring of the copy of `Ω`. -/
noncomputable def scaledValuationSubring (n : ℕ) : ValuationSubring (ScaledHahnClosure Γ' k n) :=
  hahnClosureValuationSubring Γ' k

variable (Γ' k) in
/-- An `LF`-algebra map from `Ω` to the copy of `Ω` with the scaled `LF`-algebra structure. It exists because `Ω` is algebraic over `LF` and the copy is algebraically closed. -/
noncomputable def hahnClosureScaleAlgHom (n : ℕ) [NeZero n] :
    HahnClosure Γ' k →ₐ[locallyFiniteSubfield Γ' k] ScaledHahnClosure Γ' k n :=
  IsAlgClosed.lift

variable (Γ' k) in
/-- **The scaling map of `Ω`.** A field map `ψ : Ω → Ω` that extends the scaling map `Singularity.lfScale Γ' k n` of `LF`. -/
noncomputable def hahnClosureScale (n : ℕ) [NeZero n] : HahnClosure Γ' k →+* HahnClosure Γ' k :=
  (hahnClosureScaleAlgHom Γ' k n).toRingHom

variable {n : ℕ} [NeZero n]

/-- The map `ψ` extends the scaling map of `LF`. -/
theorem hahnClosureScale_algebraMap (a : locallyFiniteSubfield Γ' k) :
    hahnClosureScale Γ' k n (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a) =
      algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfScale Γ' k n a) :=
  (hahnClosureScaleAlgHom Γ' k n).commutes a

/-- The map `ψ` fixes the constants. -/
theorem hahnClosureScale_lfConst (c : k) :
    hahnClosureScale Γ' k n
        (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k c)) =
      algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k c) := by
  rw [hahnClosureScale_algebraMap]
  exact congrArg (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k))
    (Subtype.ext (hahnScale_C c))

/-- The valuation ring of `LF` for the scaled embedding is henselian. -/
instance henselianLocalRing_comap_scaledHahnClosure :
    HenselianLocalRing ((scaledValuationSubring Γ' k n).comap
      (algebraMap (locallyFiniteSubfield Γ' k) (ScaledHahnClosure Γ' k n))) := by
  change HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap
    ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).comp (lfScale Γ' k n)))
  rw [comap_lfScale]
  infer_instance

/-- **The map `ψ` multiplies the values by `n`.** For each `z ∈ Ω`, `v(ψ z) = v(z) ^ n`.

Let `d` be the degree of `z` over `LF` and let `c` be the constant coefficient of its minimal polynomial. The valuation ring of `LF` is henselian for both embeddings of `LF` in `Ω`. So `v(z) ^ d = v(c)` and `v(ψ z) ^ d = v(ψ c) = v(c) ^ n`. -/
theorem hahnClosure_valuation_hahnClosureScale (z : HahnClosure Γ' k) :
    (hahnClosureValuationSubring Γ' k).valuation (hahnClosureScale Γ' k n z) =
      (hahnClosureValuationSubring Γ' k).valuation z ^ n := by
  have hz : IsIntegral (locallyFiniteSubfield Γ' k) z := Algebra.IsIntegral.isIntegral z
  have h1 := valuation_pow_natDegree_minpoly (hahnClosureValuationSubring Γ' k) hz
  have h2 := valuation_pow_natDegree_minpoly (scaledValuationSubring Γ' k n)
    (hz.map (hahnClosureScaleAlgHom Γ' k n))
  rw [minpoly.algHom_eq (hahnClosureScaleAlgHom Γ' k n)
    (hahnClosureScaleAlgHom Γ' k n).toRingHom.injective] at h2
  change (hahnClosureValuationSubring Γ' k).valuation (hahnClosureScale Γ' k n z) ^
      (minpoly (locallyFiniteSubfield Γ' k) z).natDegree =
    (hahnClosureValuationSubring Γ' k).valuation
      (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)
        (lfScale Γ' k n ((minpoly (locallyFiniteSubfield Γ' k) z).coeff 0))) at h2
  rw [hahnClosure_valuation_lfScale, ← h1, ← pow_mul, mul_comm, pow_mul] at h2
  exact (pow_left_inj₀ zero_le zero_le (minpoly.natDegree_pos hz).ne').1 h2

/-- **The map `ψ` keeps the valuation ring.** An element `z ∈ Ω` is in `W` if and only if `ψ z` is in `W`. -/
theorem comap_hahnClosureScale :
    (hahnClosureValuationSubring Γ' k).comap (hahnClosureScale Γ' k n) =
      hahnClosureValuationSubring Γ' k := by
  ext z
  rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff,
    ← ValuationSubring.valuation_le_one_iff, hahnClosure_valuation_hahnClosureScale,
    pow_le_one_iff (NeZero.ne n)]

end ScaleMap

section Subfield

variable {Ω : Type*} [Field Ω]

/-- Let `u` be integral over `F`, and let the image of `F` in `Ω` lie in the subfield `S`. Then `u` is integral over `S`. -/
theorem isIntegral_of_algebraMap_mem {F : Type*} [Field F] [Algebra F Ω] (S : Subfield Ω)
    (hS : ∀ a, algebraMap F Ω a ∈ S) {u : Ω} (hu : IsIntegral F u) : IsIntegral S u := by
  let g : F →+* S := (algebraMap F Ω).codRestrict S hS
  refine ⟨(minpoly F u).map g, (minpoly.monic hu).map g, ?_⟩
  have hg : (algebraMap S Ω).comp g = algebraMap F Ω := RingHom.ext fun _ => rfl
  rw [eval₂_map, hg, ← aeval_def, minpoly.aeval]

/-- An algebraically closed subfield `R` of `Ω` contains each element of `Ω` that is integral over `R`. -/
theorem mem_of_isIntegral_of_isAlgClosed (R : Subfield Ω) [IsAlgClosed R] {z : Ω}
    (hz : IsIntegral R z) : z ∈ R := by
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one R z
    (IsAlgClosed.degree_eq_one_of_irreducible R (minpoly.irreducible hz))
  rw [← hr]
  exact r.2

/-- Let `ψ : Ω → Ω` keep the valuation ring `W`, and let `e : A ≃ B` with `ι' ∘ e = ψ ∘ ι`. If `W ∩ B` is henselian, then `W ∩ A` is henselian. -/
theorem henselianLocalRing_comap_left_of_comap_eq (W : ValuationSubring Ω) {ψ : Ω →+* Ω}
    (hψ : W.comap ψ = W) {A B : Type*} [Field A] [Field B] (ι : A →+* Ω) (ι' : B →+* Ω)
    (e : A ≃+* B) (h : ∀ a, ι' (e a) = ψ (ι a)) [HenselianLocalRing (W.comap ι')] :
    HenselianLocalRing (W.comap ι) := by
  have : HenselianLocalRing (W.comap (ψ.comp ι)) :=
    henselianLocalRing_of_ringEquiv (comapRingEquiv W (ψ.comp ι) ι' e h).symm
  rw [← ValuationSubring.comap_comap, hψ] at this
  exact this

/-- Let `ψ : Ω → Ω` keep the valuation ring `W`, and let `e : A ≃ B` with `ι' ∘ e = ψ ∘ ι`. If `W ∩ A` is henselian, then `W ∩ B` is henselian. -/
theorem henselianLocalRing_comap_right_of_comap_eq (W : ValuationSubring Ω) {ψ : Ω →+* Ω}
    (hψ : W.comap ψ = W) {A B : Type*} [Field A] [Field B] (ι : A →+* Ω) (ι' : B →+* Ω)
    (e : A ≃+* B) (h : ∀ a, ι' (e a) = ψ (ι a)) [HenselianLocalRing (W.comap ι)] :
    HenselianLocalRing (W.comap ι') := by
  have : HenselianLocalRing (W.comap (ψ.comp ι)) := by
    rw [← ValuationSubring.comap_comap, hψ]
    infer_instance
  exact henselianLocalRing_of_ringEquiv (comapRingEquiv W (ψ.comp ι) ι' e h)

/-- A ring map from `k(x)` lands in the subfield `S` if the constants and the variables do. -/
theorem mem_of_forall_C_X {σ k : Type*} [Field k] (S : Subfield Ω)
    (h : FractionRing (MvPolynomial σ k) →+* Ω)
    (hC : ∀ c, h (algebraMap (MvPolynomial σ k) _ (MvPolynomial.C c)) ∈ S)
    (hX : ∀ i, h (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i)) ∈ S)
    (b : FractionRing (MvPolynomial σ k)) : h b ∈ S := by
  have hpoly : ∀ q : MvPolynomial σ k,
      h (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) q) ∈ S := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => exact hC c
    | add q q' hq hq' =>
      rw [map_add, map_add]
      exact add_mem hq hq'
    | mul_X q i hq =>
      rw [map_mul, map_mul]
      exact mul_mem hq (hX i)
  obtain ⟨f, g, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) b
  rw [map_div₀]
  exact div_mem (hpoly f) (hpoly g)

end Subfield

section T1

variable {σ k Γ' : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [Archimedean Γ'] [DecidableEq σ]

/-- **`K` is the smallest henselian field that contains `B`.** Let `S` be a subfield of `Ω` that contains the constants and the variables `x_i`, with `W ∩ S` henselian. Then `K = B^h ⊆ S`. -/
theorem t1Base_le_of_henselian (ε : (σ → ℤ) ≃+ Γ') (S : Subfield (HahnClosure Γ' k))
    (hC : ∀ c : k,
      algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k c) ∈ S)
    (hX : ∀ i, (t1Var k ε i : HahnClosure Γ' k) ∈ S)
    [HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap S.subtype)] :
    t1Base k ε ≤ S := by
  let _ := hahnAlgebra (rationalHahnLF k ε)
  have hB : ∀ b, algebraMap (FractionRing (MvPolynomial σ k)) (HahnClosure Γ' k) b ∈ S :=
    mem_of_forall_C_X S _ (fun c => by
      show ((t1Coeff k ε c : t1Base k ε) : HahnClosure Γ' k) ∈ S
      rw [coe_t1Coeff]
      exact hC c) hX
  let E : IntermediateField (FractionRing (MvPolynomial σ k)) (HahnClosure Γ' k) :=
    S.toIntermediateField hB
  let e : S ≃+* E :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have : HenselianLocalRing
      ((hahnClosureValuationSubring Γ' k).comap (algebraMap E (HahnClosure Γ' k))) :=
    henselianLocalRing_of_ringEquiv
      (comapRingEquiv _ S.subtype (algebraMap E (HahnClosure Γ' k)) e fun _ => rfl)
  have hle := henselizationOver_le (F := FractionRing (MvPolynomial σ k))
    (hahnClosureValuationSubring Γ' k) E
  exact fun y hy => hle hy

variable {n : ℕ} [NeZero n]

/-- The map `ψ` sends the variable `x_i` to `x_i ^ n`. -/
theorem hahnClosureScale_t1Var (ε : (σ → ℤ) ≃+ Γ') (i : σ) :
    hahnClosureScale Γ' k n (t1Var k ε i : HahnClosure Γ' k) =
      (t1Var k ε i : HahnClosure Γ' k) ^ n := by
  change hahnClosureScale Γ' k n (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)
      (rationalHahnLF k ε (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i)))) =
    (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)
      (rationalHahnLF k ε (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i)))) ^ n
  rw [hahnClosureScale_algebraMap, ← map_pow]
  congr 1
  apply Subtype.ext
  rw [coe_lfScale, SubmonoidClass.coe_pow]
  change hahnScale Γ' k n (rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε)
      (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i))) =
    rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε)
      (algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i)) ^ n
  rw [rationalHahn_X, hahnScale_single, HahnSeries.single_pow, one_pow]

/-- **`K` is in the image of `ψ`.** The image of `ψ` is algebraically closed and contains the constants and the variables `x_i`. The field `K` is algebraic over `B`. -/
theorem t1Base_le_fieldRange_hahnClosureScale (ε : (σ → ℤ) ≃+ Γ') :
    t1Base k ε ≤ (hahnClosureScale Γ' k n).fieldRange := by
  have : IsAlgClosed (hahnClosureScale Γ' k n).fieldRange :=
    IsAlgClosed.of_ringEquiv (HahnClosure Γ' k) _
      (hahnClosureScale Γ' k n).rangeRestrictFieldEquiv
  have hC : ∀ c : k, algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k c) ∈
      (hahnClosureScale Γ' k n).fieldRange := fun c =>
    RingHom.mem_fieldRange.2 ⟨_, hahnClosureScale_lfConst c⟩
  have hX : ∀ i, (t1Var k ε i : HahnClosure Γ' k) ∈ (hahnClosureScale Γ' k n).fieldRange := by
    intro i
    refine mem_of_isIntegral_of_isAlgClosed _ ⟨X ^ n - C ⟨hahnClosureScale Γ' k n (t1Var k ε i),
      RingHom.mem_fieldRange.2 ⟨_, rfl⟩⟩, monic_X_pow_sub_C _ (NeZero.ne n), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    exact sub_eq_zero.2 (hahnClosureScale_t1Var ε i).symm
  intro z hz
  let _ := hahnAlgebra (rationalHahnLF k ε)
  have hB : ∀ b, algebraMap (FractionRing (MvPolynomial σ k)) (HahnClosure Γ' k) b ∈
      (hahnClosureScale Γ' k n).fieldRange :=
    mem_of_forall_C_X _ _ (fun c => by
      show ((t1Coeff k ε c : t1Base k ε) : HahnClosure Γ' k) ∈ _
      rw [coe_t1Coeff]
      exact hC c) hX
  have hsep := henselizationOver_le_separableClosure (F := FractionRing (MvPolynomial σ k))
    (hahnClosureValuationSubring Γ' k) hz
  exact mem_of_isIntegral_of_isAlgClosed _
    (isIntegral_of_algebraMap_mem _ hB (mem_separableClosure_iff.1 hsep).isIntegral)

/-- **`ψ` sends `K` into `K`.** The field `ψ⁻¹(K)` is isomorphic to `K` by `ψ`, so it is henselian. It contains `B`, because `ψ` fixes the constants and sends `x_i` to `x_i ^ n`. The henselization `K` is the smallest such field. -/
theorem hahnClosureScale_mem_t1Base (ε : (σ → ℤ) ≃+ Γ') {z : HahnClosure Γ' k}
    (hz : z ∈ t1Base k ε) : hahnClosureScale Γ' k n z ∈ t1Base k ε := by
  have hle := t1Base_le_fieldRange_hahnClosureScale (k := k) (n := n) ε
  let S := (t1Base k ε).comap (hahnClosureScale Γ' k n)
  let e : S ≃+* t1Base k ε :=
    RingEquiv.ofBijective (((hahnClosureScale Γ' k n).comp S.subtype).codRestrict _ fun s => s.2)
      ⟨fun a b hab => Subtype.ext ((hahnClosureScale Γ' k n).injective
          (congrArg Subtype.val hab : hahnClosureScale Γ' k n a = hahnClosureScale Γ' k n b)),
        fun y => by
          obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (hle y.2)
          refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
          show hahnClosureScale Γ' k n x ∈ t1Base k ε
          rw [hx]
          exact y.2⟩
  have := henselianLocalRing_hahnHenselization (rationalHahnLF k ε)
  have : HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap S.subtype) :=
    henselianLocalRing_comap_left_of_comap_eq _ (comap_hahnClosureScale (n := n)) S.subtype
      (t1Base k ε).subtype e fun _ => rfl
  refine t1Base_le_of_henselian ε S (fun c => ?_) (fun i => ?_) hz
  · show hahnClosureScale Γ' k n _ ∈ t1Base k ε
    rw [hahnClosureScale_lfConst, ← coe_t1Coeff ε c]
    exact (t1Coeff k ε c).2
  · show hahnClosureScale Γ' k n _ ∈ t1Base k ε
    rw [hahnClosureScale_t1Var]
    exact pow_mem (t1Var k ε i).2 n

omit [NeZero n] in
/-- **No immediate Artin-Schreier extension of `K(x ^ (1 / n))`.** Let `k` be algebraically closed of characteristic `p`. Then `Singularity.T1KummerArtinSchreierClosed k ε p` holds.

Let `n` be prime to `p`, let `y_i ^ n = x_i` and let `K_n = K(y)`. The scaling map `ψ` of `Ω` gives `ψ(K_n) = K` (Steps 3 and 4 of the header). It multiplies the values by `n`, so it sends the immediate extension `K_n(θ)` of `K_n` to an immediate extension of `K`. Theorem A (`Singularity.artinSchreier_mem_t1Base`) gives `ψ θ ∈ K = ψ(K_n)`, so `θ ∈ K_n`. -/
theorem t1KummerArtinSchreierClosed [Fintype σ] (ε : (σ → ℤ) ≃+ Γ') {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    [IsAlgClosed k] : T1KummerArtinSchreierClosed k ε p := by
  intro n hn y hy θ hθ himm
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hn
    exact hp.out.one_lt.ne' hn
  have hnk : (n : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact fun h => (Nat.Prime.coprime_iff_not_dvd hp.out).1 hn.symm h
  have : NeZero n := ⟨hn0⟩
  have : NeZero (n : k) := ⟨hnk⟩
  set Kn := adjoin (t1Base k ε) (Set.range y) with hKndef
  -- A primitive `n`-th root of unity `ζ ∈ K`, fixed by `ψ`.
  obtain ⟨ζk, hζk⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  have hζ : IsPrimitiveRoot ((t1Coeff k ε ζk : t1Base k ε) : HahnClosure Γ' k) n :=
    hζk.map_of_injective (f := (t1Base k ε).subtype.comp (t1Coeff k ε)) (RingHom.injective _)
  set ζ : HahnClosure Γ' k := ((t1Coeff k ε ζk : t1Base k ε) : HahnClosure Γ' k) with hζdef
  have hζK : ζ ∈ t1Base k ε := (t1Coeff k ε ζk).2
  have hψζ : hahnClosureScale Γ' k n ζ = ζ := by
    rw [hζdef, coe_t1Coeff, hahnClosureScale_lfConst]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  -- `ψ(y_i) = ζ ^ m x_i`.
  have hm : ∀ i, ∃ m : ℕ, hahnClosureScale Γ' k n (y i) = ζ ^ m * (t1Var k ε i : HahnClosure Γ' k) :=
    fun i => by
      have hx0 := t1Var_ne_zero (k := k) ε i
      have h1 : (hahnClosureScale Γ' k n (y i) / (t1Var k ε i : HahnClosure Γ' k)) ^ n = 1 := by
        rw [div_pow, ← map_pow, hy i, hahnClosureScale_t1Var, div_self (pow_ne_zero _ hx0)]
      obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one h1
      exact ⟨m, by rw [hm, div_mul_cancel₀ _ hx0]⟩
  choose m hm using hm
  -- `ψ(K_n) ⊆ K`.
  have hKn : ∀ w ∈ Kn, hahnClosureScale Γ' k n w ∈ t1Base k ε := by
    have hle : Kn ≤ ((t1Base k ε).comap (hahnClosureScale Γ' k n)).toIntermediateField
        fun a => hahnClosureScale_mem_t1Base ε a.2 := by
      rw [hKndef, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show hahnClosureScale Γ' k n (y i) ∈ t1Base k ε
      rw [hm i]
      exact mul_mem (pow_mem hζK _) (t1Var k ε i).2
    exact fun w hw => hle hw
  -- `K ⊆ ψ(K_n)`.
  have hKle : t1Base k ε ≤
      ((hahnClosureScale Γ' k n).comp (algebraMap Kn (HahnClosure Γ' k))).fieldRange := by
    have : Algebra.IsAlgebraic (t1Base k ε) Kn := by
      rw [hKndef]
      refine isAlgebraic_adjoin ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨X ^ n - C (t1Var k ε i), monic_X_pow_sub_C _ hn0, ?_⟩
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, hy i]
      exact sub_self _
    have hK := henselianLocalRing_t1Base (k := k) ε
    rw [ValuationSubring.valuationSubring_valuation] at hK
    have : HenselianLocalRing
        ((hahnClosureValuationSubring Γ' k).comap (algebraMap Kn (HahnClosure Γ' k))) :=
      henselianLocalRing_of_isAlgebraic (E := t1Base k ε) (hahnClosureValuationSubring Γ' k)
    have : HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap
        ((hahnClosureScale Γ' k n).comp (algebraMap Kn (HahnClosure Γ' k))).fieldRange.subtype) :=
      henselianLocalRing_comap_right_of_comap_eq _ (comap_hahnClosureScale (n := n))
        (algebraMap Kn (HahnClosure Γ' k)) _
        ((hahnClosureScale Γ' k n).comp (algebraMap Kn (HahnClosure Γ' k))).rangeRestrictFieldEquiv
        fun _ => rfl
    refine t1Base_le_of_henselian ε _ (fun c => ?_) (fun i => ?_)
    · refine RingHom.mem_fieldRange.2 ⟨⟨_, Kn.algebraMap_mem (t1Coeff k ε c)⟩, ?_⟩
      show hahnClosureScale Γ' k n ((t1Coeff k ε c : t1Base k ε) : HahnClosure Γ' k) = _
      rw [coe_t1Coeff, hahnClosureScale_lfConst]
    · have hyi : y i ∈ Kn := by
        rw [hKndef]
        exact subset_adjoin _ _ ⟨i, rfl⟩
      have hζn : ζ ∈ Kn := Kn.algebraMap_mem ⟨ζ, hζK⟩
      refine RingHom.mem_fieldRange.2 ⟨⟨y i / ζ ^ m i, div_mem hyi (pow_mem hζn _)⟩, ?_⟩
      show hahnClosureScale Γ' k n (y i / ζ ^ m i) = _
      rw [map_div₀, map_pow, hψζ, hm i, mul_div_cancel_left₀ _ (pow_ne_zero _ hζ0)]
  -- Transfer to `θ' = ψ θ` and apply Theorem A.
  have hθ' : hahnClosureScale Γ' k n θ ^ p - hahnClosureScale Γ' k n θ ∈ t1Base k ε := by
    rw [← map_pow, ← map_sub]
    exact hKn _ hθ
  have hE' : IsImmediateWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε)
      ((t1Base k ε)⟮hahnClosureScale Γ' k n θ⟯ : Set (HahnClosure Γ' k)) := by
    let M : IntermediateField (t1Base k ε) (HahnClosure Γ' k) := Kn ⊔ (t1Base k ε)⟮θ⟯
    let T : IntermediateField (t1Base k ε) (HahnClosure Γ' k) :=
      (M.toSubfield.map (hahnClosureScale Γ' k n)).toIntermediateField fun a => by
        obtain ⟨w, hw⟩ := RingHom.mem_fieldRange.1 (hKle a.2)
        exact Subfield.mem_map.2 ⟨w.1, (le_sup_left : Kn ≤ M) w.2, hw⟩
    have hsub : (t1Base k ε)⟮hahnClosureScale Γ' k n θ⟯ ≤ T :=
      adjoin_simple_le_iff.2 (Subfield.mem_map.2
        ⟨θ, (le_sup_right : (t1Base k ε)⟮θ⟯ ≤ M) (mem_adjoin_simple_self _ θ), rfl⟩)
    intro z hz hz0
    have hz' : z ∈ M.toSubfield.map (hahnClosureScale Γ' k n) := hsub hz
    obtain ⟨w, hwM, rfl⟩ := Subfield.mem_map.1 hz'
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hz0 (map_zero _)
    obtain ⟨a, haKn, ha⟩ := himm w hwM hw0
    refine ⟨hahnClosureScale Γ' k n a, hKn a haKn, ?_⟩
    rw [← map_sub, hahnClosure_valuation_hahnClosureScale, hahnClosure_valuation_hahnClosureScale]
    exact pow_lt_pow_left₀ ha zero_le hn0
  obtain ⟨w, hw⟩ := RingHom.mem_fieldRange.1 (hKle (artinSchreier_mem_t1Base ε hθ' hE'))
  have hw' : hahnClosureScale Γ' k n (w : HahnClosure Γ' k) = hahnClosureScale Γ' k n θ := hw
  rw [← (hahnClosureScale Γ' k n).injective hw']
  exact w.2

/-- **`K = B^h` is algebraically maximal in `Ω`.** Let `k` be algebraically closed of characteristic `p`. Then `K` has no proper immediate algebraic extension inside `Ω`. -/
theorem isAlgebraicallyMaximalWithin_t1Base [Fintype σ] (ε : (σ → ℤ) ≃+ Γ') (p : ℕ) [Fact p.Prime]
    [CharP k p] [IsAlgClosed k] :
    IsAlgebraicallyMaximalWithin (hahnClosureValuationSubring Γ' k) (t1Base k ε) :=
  isAlgebraicallyMaximalIn_t1Base_of_kummer ε (t1KummerArtinSchreierClosed ε)

/-- **The algebraic maximality of `K = B^h`.** Let `k` be algebraically closed of characteristic `p`. Then `Singularity.T1AlgebraicallyMaximal k ε` holds. -/
theorem t1AlgebraicallyMaximal_of_isAlgClosed [Fintype σ] (ε : (σ → ℤ) ≃+ Γ') (p : ℕ) [Fact p.Prime]
    [CharP k p] [IsAlgClosed k] : T1AlgebraicallyMaximal k ε :=
  t1AlgebraicallyMaximal_of_kummer ε (t1KummerArtinSchreierClosed (p := p) ε)

/-- **H2 for `K = B^h`.** Let `k` be algebraically closed of characteristic `p`. Let `(L, w)` be an immediate extension of `K = t1Base k ε` and let `θ ∈ L` be outside `K`. Then `θ` has a transcendental approximation type over `K` (hypothesis H2 of Level 4).

This is `Singularity.isTranscendentalApproximationType_t1Base_of_kummer` with the hypothesis `Singularity.T1KummerArtinSchreierClosed k ε p` proved by `Singularity.t1KummerArtinSchreierClosed`. -/
theorem isTranscendentalApproximationType_t1Base_of_isAlgClosed [Fintype σ] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (ε : (σ → ℤ) ≃+ Γ') (χ : AddChar Γ' Γ₀)
    (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g) (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    {L : Type*} [Field L] [Algebra (t1Base k ε) L] {w : Valuation L Γ₀}
    (hL : ImmediateOver (t1Valuation k ε χ hχ) w) {θ : L}
    (hθ : ∀ a : t1Base k ε, θ ≠ algebraMap (t1Base k ε) L a) :
    IsTranscendentalApproximationType (t1Valuation k ε χ hχ) w θ :=
  isTranscendentalApproximationType_t1Base_of_kummer ε χ hχ
    (t1KummerArtinSchreierClosed (p := p) ε) hL hθ

end T1

end Singularity
