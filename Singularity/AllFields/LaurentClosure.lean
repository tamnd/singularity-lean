/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Singularity.AllFields.Witness

/-!
# The fields `K^{p^e}(s, t₁, …, t_N)` of `K = L((s))`

Worked example 23.2.8(ii) of Volume 10 of the handbook. For `L = 𝔽_p(t₁, t₂, …)`, `K = L((s))`, `N ≥ 0` and `B₀ = {s, t₁, …, t_N}`, the field `K^{p^e}(B₀)` is `L_e((s))`, where `L_e = L^{p^e}(t₁, …, t_N)`. The computation works for every field `L` of characteristic `p` and every finite set `T ⊆ L` in place of `{t₁, …, t_N}`, and it is proved in this form.

## Main definitions

* `laurentSubfield F`: the subfield `F((s))` of `L((s))` of the Laurent series with all coefficients in a subfield `F` of `L`.
* `InfRatFun.tSet p N`: the set `{t₁, …, t_N}` of `L`.
* `InfLaurent.closureBasis p N`: the set `B₀ = {s, t₁, …, t_N}` of `K`.

## Main results

* `mem_laurentSubfield`: a Laurent series lies in `F((s))` if and only if all its coefficients lie in `F`.
* `closure_pow_eq_laurentSubfield`: `L((s))^{p^e}(s, T) = L^{p^e}(T)((s))` for a finite set `T ⊆ L`.
* `InfLaurent.closure_pow_eq`: Worked example 23.2.8(ii), `K^{p^e}(B₀) = L_e((s))`.

## The proof

The book writes an element `f` of `L_e((s))` as `∑_{j < p^e} s^j f_j(s^{p^e})` and spans `L_e` over `L^{p^e}` by the monomials `t^β` with `β_i < p^e`. The proof here spans `L_e` over `L^{p^e}` by a basis of the finite extension `L^{p^e}(T) / L^{p^e}`, which spares the monomials. Every coefficient of `f_j` is `∑_k d_k^{p^e} b_k` for the basis `b_k`, so `f_j(s^{p^e}) = ∑_k b_k (∑_m d_{k,m} s^m)^{p^e}`, which lies in `K^{p^e}(B₀)`.
-/

namespace Singularity

section LaurentSubfield

variable {L : Type*} [Field L]

/-- The map `F((s)) → L((s))` induced by the inclusion of a subfield `F` of `L`. -/
private noncomputable def laurentSubfieldMap (F : Subfield L) :
    LaurentSeries F →+* LaurentSeries L where
  toFun x := x.map F.subtype
  map_one' := by
    ext n
    simp [HahnSeries.coeff_one, apply_ite]
  map_mul' _ _ := HahnSeries.map_mul (F.subtype : F →ₙ+* L)
  map_zero' := by
    ext
    simp
  map_add' _ _ := HahnSeries.map_add (F.subtype : F →+ L)

/-- The subfield `F((s))` of `L((s))` of the Laurent series with all coefficients in a subfield `F` of `L`. -/
noncomputable def laurentSubfield (F : Subfield L) : Subfield (LaurentSeries L) :=
  (laurentSubfieldMap F).fieldRange

theorem mem_laurentSubfield {F : Subfield L} {x : LaurentSeries L} :
    x ∈ laurentSubfield F ↔ ∀ n, x.coeff n ∈ F := by
  rw [laurentSubfield, RingHom.mem_fieldRange]
  refine ⟨?_, fun h => ⟨⟨fun n => ⟨x.coeff n, h n⟩,
    x.isPWO_support.mono fun n hn h0 => hn (Subtype.ext h0)⟩, by ext; rfl⟩⟩
  rintro ⟨y, rfl⟩ n
  exact (y.coeff n).2

theorem single_mem_laurentSubfield (F : Subfield L) (n : ℤ) :
    HahnSeries.single n (1 : L) ∈ laurentSubfield F :=
  mem_laurentSubfield.2 fun m => by
    rw [HahnSeries.coeff_single]
    split_ifs
    exacts [one_mem F, zero_mem F]

theorem ofPowerSeries_mem_laurentSubfield {F : Subfield L} {g : PowerSeries L}
    (h : ∀ n, PowerSeries.coeff n g ∈ F) : HahnSeries.ofPowerSeries ℤ L g ∈ laurentSubfield F :=
  mem_laurentSubfield.2 fun n => by
    rw [PowerSeries.coeff_coe]
    split_ifs
    exacts [zero_mem F, h _]

variable {p : ℕ} [Fact p.Prime] [CharP L p]

/-- The `p^e`-th power of a Laurent series has coefficients the `p^e`-th powers of its coefficients, so it lies in `F((s))` when `F` contains all `p^e`-th powers. -/
theorem pow_mem_laurentSubfield {F : Subfield L} {e : ℕ} (hF : ∀ y : L, y ^ p ^ e ∈ F)
    (x : LaurentSeries L) : x ^ p ^ e ∈ laurentSubfield F := by
  rw [← LaurentSeries.single_order_mul_powerSeriesPart x, mul_pow,
    ← map_pow (HahnSeries.ofPowerSeries ℤ L),
    ← PowerSeries.map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero]
  refine mul_mem (pow_mem (single_mem_laurentSubfield _ _) _)
    (ofPowerSeries_mem_laurentSubfield fun n => ?_)
  rw [PowerSeries.coeff_map, iterateFrobenius_def]
  exact hF _

end LaurentSubfield

/-- Every power series is `f = ∑_{j < q} X^j f_j(X^q)`. -/
theorem eq_sum_X_pow_mul_expand {R : Type*} [CommRing R] (q : ℕ) (hq : q ≠ 0)
    (f : PowerSeries R) : f = ∑ j ∈ Finset.range q, PowerSeries.X ^ j *
      PowerSeries.expand q hq (PowerSeries.mk fun m => f.coeff (q * m + j)) := by
  ext n
  rw [map_sum, Finset.sum_eq_single (n % q)]
  · simp only [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_expand, Nat.mod_le n q,
      Nat.dvd_sub_mod n, ↓reduceIte, PowerSeries.coeff_mk]
    rw [Nat.mul_div_cancel' (Nat.dvd_sub_mod n), Nat.sub_add_cancel (Nat.mod_le n q)]
  · intro j hj hjn
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hjle
    · rw [PowerSeries.coeff_expand, ite_eq_right_iff]
      rintro ⟨m, hm⟩
      refine absurd ?_ hjn
      rw [show n = j + q * m by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Finset.mem_range.1 hj)]
    · rfl
  · exact fun h => absurd (Finset.mem_range.2 (Nat.mod_lt n (Nat.pos_of_ne_zero hq))) h

section ClosurePow

variable {L : Type*} [Field L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- **The fields `K^{p^e}(B₀)`** (Worked example 23.2.8(ii), for any field `L`). For a finite set `T ⊆ L`, the subfield of `L((s))` generated by the `p^e`-th powers, `s` and `T` is `L^{p^e}(T)((s))`. -/
theorem closure_pow_eq_laurentSubfield [DecidableEq (LaurentSeries L)] (T : Finset L) (e : ℕ) :
    Subfield.closure (Set.range (fun x : LaurentSeries L => x ^ p ^ e) ∪
      ((insert (HahnSeries.single 1 1) (T.image (HahnSeries.C (Γ := ℤ))) :
        Finset (LaurentSeries L)) : Set (LaurentSeries L))) =
      laurentSubfield (Subfield.closure (Set.range (fun x : L => x ^ p ^ e) ∪ T)) := by
  set Le := Subfield.closure (Set.range (fun x : L => x ^ p ^ e) ∪ T)
  set Cl := Subfield.closure (Set.range (fun x : LaurentSeries L => x ^ p ^ e) ∪
    ((insert (HahnSeries.single 1 1) (T.image (HahnSeries.C (Γ := ℤ))) :
      Finset (LaurentSeries L)) : Set (LaurentSeries L)))
  have hpow (y : L) : y ^ p ^ e ∈ Le := Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
  refine le_antisymm (Subfield.closure_le.2 (Set.union_subset ?_ ?_)) fun f hf => ?_
  · rintro _ ⟨x, rfl⟩
    exact pow_mem_laurentSubfield hpow x
  · intro x hx
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx
    obtain rfl | hx := hx
    · exact single_mem_laurentSubfield _ _
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      refine mem_laurentSubfield.2 fun n => ?_
      rw [HahnSeries.C_apply, HahnSeries.coeff_single]
      split_ifs
      exacts [Subfield.subset_closure (Or.inr ht), zero_mem _]
  -- `L^{p^e}(T)` is a finite extension of `R = L^{p^e}`, with a basis `b`.
  let R := (iterateFrobenius L p e).fieldRange
  let E := IntermediateField.adjoin R (T : Set L)
  have hR (y : L) : y ^ p ^ e ∈ R := RingHom.mem_fieldRange.2 ⟨y, iterateFrobenius_def ..⟩
  have hLE : Le ≤ E.toSubfield := Subfield.closure_le.2 (Set.union_subset
    (by rintro _ ⟨y, rfl⟩; exact E.algebraMap_mem ⟨_, hR y⟩) (IntermediateField.subset_adjoin _ _))
  have hEL : E.toSubfield ≤ Le := Subfield.closure_le.2 (Set.union_subset (by
    rintro _ ⟨r, rfl⟩
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 r.2
    change (r : L) ∈ Le
    rw [← hy, iterateFrobenius_def]
    exact hpow y) fun t ht => Subfield.subset_closure (Or.inr ht))
  have hLeCl : Le ≤ Cl.comap (HahnSeries.C (Γ := ℤ)) := Subfield.closure_le.2 (Set.union_subset
    (by
      rintro _ ⟨y, rfl⟩
      exact Subfield.subset_closure (Or.inl ⟨HahnSeries.C y, (map_pow _ y _).symm⟩))
    fun t ht => Subfield.subset_closure (Or.inr (Finset.mem_coe.2
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)))))
  have hs : HahnSeries.single 1 1 ∈ Cl :=
    Subfield.subset_closure (Or.inr (Finset.mem_coe.2 (Finset.mem_insert_self _ _)))
  have hECl (y : E) : HahnSeries.C (Γ := ℤ) (y : L) ∈ Cl := hLeCl (hEL y.2)
  have hint (t : L) (_ : t ∈ (T : Set L)) : IsIntegral R t :=
    IsIntegral.of_pow (pow_pos hp.out.pos e)
      (isIntegral_algebraMap : IsIntegral R (algebraMap R L ⟨_, hR t⟩))
  have : FiniteDimensional R E := IntermediateField.finiteDimensional_adjoin hint
  let b := Module.finBasis R E
  choose r hr using fun (y : E) k => RingHom.mem_fieldRange.1 (b.repr y k).2
  have hsum (y : E) : (y : L) = ∑ k, r y k ^ p ^ e * b k := by
    conv_lhs => rw [← b.sum_repr y]
    simp only [IntermediateField.coe_sum, Algebra.smul_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← iterateFrobenius_def, hr]
    rfl
  -- A power series with coefficients in `L^{p^e}(T)`, expanded by `X ↦ X^{p^e}`, lies in `Cl`.
  have hexp (g : PowerSeries L) (hg : ∀ m, PowerSeries.coeff m g ∈ Le) :
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.expand (p ^ e) (pow_ne_zero e hp.out.ne_zero) g) ∈
        Cl := by
    let h (k : Fin (Module.finrank R E)) : PowerSeries L :=
      PowerSeries.mk fun m => r ⟨_, hLE (hg m)⟩ k
    have hg' : g =
        ∑ k, PowerSeries.C (b k : L) * PowerSeries.map (iterateFrobenius L p e) (h k) := by
      ext m
      refine (hsum ⟨_, hLE (hg m)⟩).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by
        simp [h, iterateFrobenius_def, mul_comm]
    rw [hg', map_sum, map_sum]
    refine sum_mem fun k _ => ?_
    rw [map_mul, PowerSeries.expand_C, ← PowerSeries.map_expand,
      PowerSeries.map_iterateFrobenius_expand p hp.out.ne_zero, map_mul, map_pow,
      HahnSeries.ofPowerSeries_C]
    exact mul_mem (hECl (b k)) (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
  have hmem := mem_laurentSubfield.1 hf
  rw [← LaurentSeries.single_order_mul_powerSeriesPart f, RatFunc.single_zpow,
    eq_sum_X_pow_mul_expand (p ^ e) (pow_ne_zero e hp.out.ne_zero) f.powerSeriesPart, map_sum]
  refine mul_mem (zpow_mem hs _) (sum_mem fun j _ => ?_)
  rw [map_mul, map_pow, HahnSeries.ofPowerSeries_X]
  refine mul_mem (pow_mem hs _) (hexp _ fun m => ?_)
  rw [PowerSeries.coeff_mk, LaurentSeries.powerSeriesPart_coeff]
  exact hmem _

end ClosurePow

variable (p : ℕ) [Fact p.Prime]

/-- The set `{t₁, …, t_N}` of `L = 𝔽_p(t₁, t₂, …)`. -/
noncomputable def InfRatFun.tSet (N : ℕ) : Finset (InfRatFun p) := by
  classical exact (Finset.range N).image fun i => InfRatFun.t p i.succPNat

/-- The set `B₀ = {s, t₁, …, t_N}` of `K = L((s))` (Worked example 23.2.8). -/
noncomputable def InfLaurent.closureBasis (N : ℕ) : Finset (InfLaurent p) := by
  classical exact insert (InfLaurent.s p) ((InfRatFun.tSet p N).image (HahnSeries.C (Γ := ℤ)))

/-- **Worked example 23.2.8(ii).** For `B₀ = {s, t₁, …, t_N}`, the field `K^{p^e}(B₀)` is `L_e((s))`, where `L_e = L^{p^e}(t₁, …, t_N)`. -/
theorem InfLaurent.closure_pow_eq (N e : ℕ) :
    Subfield.closure (Set.range (fun x : InfLaurent p => x ^ p ^ e) ∪
      InfLaurent.closureBasis p N) = laurentSubfield (Subfield.closure
        (Set.range (fun x : InfRatFun p => x ^ p ^ e) ∪ InfRatFun.tSet p N)) := by
  classical
  rw [← closure_pow_eq_laurentSubfield, InfLaurent.closureBasis, InfLaurent.s]

end Singularity
