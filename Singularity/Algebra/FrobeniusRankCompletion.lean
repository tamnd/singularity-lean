/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.KunzRegular

/-!
# The rank of the Frobenius of a complete regular local ring

This file proves Volume 1, Remark 6.4.8 of the handbook. Let `κ` be a field of prime characteristic `p` with `[κ : κ^p] = p^r`. Then `F_* κ[[x_1, ..., x_d]]` is a free `κ[[x_1, ..., x_d]]`-module of rank `p^(d + r)`. The same holds for each complete regular local ring `R` of dimension `d` and characteristic `p` with residue field `κ`, and for the completion of each regular local ring of dimension `d` and characteristic `p` with residue field `κ`.

A ring map `f : A → B` makes `B` an `A`-module by `a • b = f a * b` (`RingHom.toModule`). For the Frobenius `F : A → A`, this module is `F_* A`. We write `[κ : κ^p] = p^r` as the condition that the rank of `F_* κ` over `κ` is `p^r`.

The proof follows the handbook. The Frobenius of `S = κ[[x]]` is `map F ∘ expand p` (`Singularity.Algebra.frobenius_mvPowerSeries_eq_comp`).

* The map `expand p` is an isomorphism of `S` onto `κ[[x_1^p, ..., x_d^p]]`, and `S` is free of rank `p^d` over this subring (`Singularity.Algebra.finrank_powSubalgebra`).
* The map `map F : κ[[y]] → κ[[y]]` is free of rank `p^r`, because `κ` is free of rank `p^r` over `κ` through `F` (`Singularity.Algebra.free_mvPowerSeries_and_finrank`).
* Ranks multiply in a tower of ring maps. So the rank of `F_* S` is `p^d * p^r = p^(d + r)`.

For a complete regular local ring `R`, the Cohen structure theorem (`Singularity.Algebra.nonempty_ringEquiv_mvPowerSeries_of_charP`) gives `R ≅ κ[[x_1, ..., x_d]]`, and a ring isomorphism does not change the rank of the Frobenius. For the completion `R̂` of a regular local ring `R`, the ring `R̂` is a complete regular local ring of the same dimension, and its residue field is isomorphic to the residue field of `R`.

## Main results

* `Singularity.Algebra.free_and_finrank_comp`: ranks multiply in a tower of ring maps.
* `Singularity.Algebra.free_and_finrank_frobenius_of_ringEquiv`: a ring isomorphism does not change the rank of the Frobenius.
* `Singularity.Algebra.free_and_finrank_frobenius_mvPowerSeries`: the rank of `F_* κ[[x_1, ..., x_d]]` is `p^(d + r)`.
* `Singularity.Algebra.free_and_finrank_frobenius_of_isAdicComplete`: the rank of `F_* R` is `p^(d + r)` for a complete regular local ring `R`.
* `Singularity.Algebra.free_and_finrank_frobenius_adicCompletion`: the rank of `F_* R̂` is `p^(d + r)` for the completion `R̂` of a regular local ring `R`.

## References

* [Kun69] E. Kunz, Characterizations of regular local rings of characteristic p, Amer. J. Math. 91 (1969).
-/

universe u

namespace Singularity.Algebra

open IsLocalRing MvPowerSeries

section RingHom

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- A bijective ring map `f : A → B` makes `B` a free `A`-module of rank one. -/
theorem free_and_finrank_of_bijective [Nontrivial A] (f : A →+* B)
    (hf : Function.Bijective f) :
    @Module.Free A B _ _ f.toModule ∧ @Module.finrank A B _ _ f.toModule = 1 := by
  let _ : Module A B := f.toModule
  let l : A →ₗ[A] B :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a x => f.map_mul a x }
  let e : A ≃ₗ[A] B := LinearEquiv.ofBijective l hf
  exact ⟨Module.Free.of_equiv e, e.finrank_eq.symm.trans (Module.finrank_self A)⟩

/-- Ranks multiply in a tower of ring maps. Let `f : A → B` and `g : B → C` be ring maps. If `B` is free of rank `m` over `A` through `f` and `C` is free of rank `n` over `B` through `g`, then `C` is free of rank `m * n` over `A` through `g ∘ f`. -/
theorem free_and_finrank_comp [Nontrivial A] [Nontrivial B] (f : A →+* B) (g : B →+* C)
    {m n : ℕ} (hf : @Module.Free A B _ _ f.toModule ∧ @Module.finrank A B _ _ f.toModule = m)
    (hg : @Module.Free B C _ _ g.toModule ∧ @Module.finrank B C _ _ g.toModule = n) :
    @Module.Free A C _ _ (g.comp f).toModule ∧
      @Module.finrank A C _ _ (g.comp f).toModule = m * n := by
  let _ : Module A B := f.toModule
  let _ : Module B C := g.toModule
  let _ : Module A C := (g.comp f).toModule
  have : IsScalarTower A B C := ⟨fun a b c => by
    change g (f a * b) * c = g (f a) * (g b * c)
    rw [map_mul, mul_assoc]⟩
  have : Module.Free A B := hf.1
  have : Module.Free B C := hg.1
  have hf2 : Module.finrank A B = m := hf.2
  have hg2 : Module.finrank B C = n := hg.2
  refine ⟨Module.Free.of_basis
    ((Module.Free.chooseBasis A B).smulTower (Module.Free.chooseBasis B C)), ?_⟩
  show Module.finrank A C = m * n
  rw [← Module.finrank_mul_finrank A B C, hf2, hg2]

/-- Let `f : A → B` be a bijective ring map and let `C` be a `B`-algebra that is free of rank `n` over `B`. Then `C` is free of rank `n` over `A` through `B → C` composed with `f`. -/
theorem free_and_finrank_algebraMap_comp [Nontrivial A] [Nontrivial B] [Algebra B C]
    (f : A →+* B) (hf : Function.Bijective f) {n : ℕ}
    (h : Module.Free B C ∧ Module.finrank B C = n) :
    @Module.Free A C _ _ ((algebraMap B C).comp f).toModule ∧
      @Module.finrank A C _ _ ((algebraMap B C).comp f).toModule = n := by
  have hM : (algebraMap B C).toModule = (Algebra.toModule : Module B C) :=
    Module.ext' _ _ fun r m => (Algebra.smul_def r m).symm
  have hg : @Module.Free B C _ _ (algebraMap B C).toModule ∧
      @Module.finrank B C _ _ (algebraMap B C).toModule = n := by
    rw [hM]
    exact h
  have h' := free_and_finrank_comp f (algebraMap B C) (free_and_finrank_of_bijective f hf) hg
  exact ⟨h'.1, by rw [h'.2, one_mul]⟩

/-- A ring isomorphism does not change the rank of the Frobenius. Let `e : A ≃+* B` be a ring isomorphism of rings of exponential characteristic `p`. If `F_* A` is free of rank `n` over `A`, then `F_* B` is free of rank `n` over `B`. -/
theorem free_and_finrank_frobenius_of_ringEquiv [Nontrivial A] (p : ℕ) [ExpChar A p]
    [ExpChar B p] (e : A ≃+* B) {n : ℕ}
    (h : @Module.Free A A _ _ (frobenius A p).toModule ∧
      @Module.finrank A A _ _ (frobenius A p).toModule = n) :
    @Module.Free B B _ _ (frobenius B p).toModule ∧
      @Module.finrank B B _ _ (frobenius B p).toModule = n := by
  have : Nontrivial B := e.symm.toEquiv.nontrivial
  have he : frobenius B p =
      e.toRingHom.comp ((frobenius A p).comp e.symm.toRingHom) := by
    ext x
    simp [frobenius_def]
  have h1 := free_and_finrank_comp e.symm.toRingHom (frobenius A p)
    (free_and_finrank_of_bijective e.symm.toRingHom e.symm.bijective) h
  have h2 := free_and_finrank_comp _ e.toRingHom h1
    (free_and_finrank_of_bijective e.toRingHom e.bijective)
  rw [he]
  exact ⟨h2.1, by rw [h2.2, one_mul, mul_one]⟩

end RingHom

section PowerSeries

variable {σ : Type*}

/-- Let `φ : L → K` be a ring map such that `K` is free of rank `n > 0` over `L` through `φ`. Then `K[[x]]` is free of rank `n` over `L[[x]]` through `map φ`. -/
theorem free_and_finrank_map {L K : Type*} [CommRing L] [CommRing K] [Nontrivial L]
    (φ : L →+* K) {n : ℕ} (hn : n ≠ 0)
    (h : @Module.Free L K _ _ φ.toModule ∧ @Module.finrank L K _ _ φ.toModule = n) :
    @Module.Free (MvPowerSeries σ L) (MvPowerSeries σ K) _ _ (map (σ := σ) φ).toModule ∧
      @Module.finrank (MvPowerSeries σ L) (MvPowerSeries σ K) _ _ (map (σ := σ) φ).toModule =
        n := by
  let _ : Algebra L K := φ.toAlgebra
  have : Module.Free L K := h.1
  have h2 : Module.finrank L K = n := h.2
  have : Module.Finite L K := Module.finite_of_finrank_pos (by rw [h2]; exact Nat.pos_of_ne_zero hn)
  obtain ⟨h3, h4⟩ := free_mvPowerSeries_and_finrank (σ := σ) (L := L) (K := K)
  exact ⟨h3, h4.trans h2⟩

variable [Fintype σ] [DecidableEq σ]

/-- The map `expand q` of `K[[x_1, ..., x_n]]`, with its values in `K[[x_1^q, ..., x_n^q]]` and followed by the inclusion, is free of rank `q^n`. -/
theorem free_and_finrank_expandToPowSubalgebra {K : Type*} [CommRing K] [Nontrivial K] (q : ℕ)
    (hq : q ≠ 0) :
    @Module.Free (MvPowerSeries σ K) (MvPowerSeries σ K) _ _
        ((algebraMap (powSubalgebra σ K q) (MvPowerSeries σ K)).comp
          (expandToPowSubalgebra q hq)).toModule ∧
      @Module.finrank (MvPowerSeries σ K) (MvPowerSeries σ K) _ _
        ((algebraMap (powSubalgebra σ K q) (MvPowerSeries σ K)).comp
          (expandToPowSubalgebra q hq)).toModule = q ^ Fintype.card σ :=
  free_and_finrank_algebraMap_comp _ (bijective_expandToPowSubalgebra q hq)
    (finrank_powSubalgebra σ K (Nat.pos_of_ne_zero hq))

/-- The map `expand q` of `K[[x_1, ..., x_n]]` is free of rank `q^n`. -/
theorem free_and_finrank_expand {K : Type*} [CommRing K] [Nontrivial K] (q : ℕ) (hq : q ≠ 0) :
    @Module.Free (MvPowerSeries σ K) (MvPowerSeries σ K) _ _
        (expand q hq : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K).toRingHom.toModule ∧
      @Module.finrank (MvPowerSeries σ K) (MvPowerSeries σ K) _ _
        (expand q hq : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K).toRingHom.toModule =
        q ^ Fintype.card σ := by
  have e : (expand q hq : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K).toRingHom =
      (algebraMap (powSubalgebra σ K q) (MvPowerSeries σ K)).comp
        (expandToPowSubalgebra q hq) := by
    ext f
    rfl
  rw [e]
  exact free_and_finrank_expandToPowSubalgebra q hq

variable {κ : Type*} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] charP_mvPowerSeries

variable (σ) in
/-- Volume 1, Remark 6.4.8 of the handbook, for a power series ring. Let `κ` be a field of prime characteristic `p` with `[κ : κ^p] = p^r`, and let `S = κ[[x_1, ..., x_n]]`. Then `F_* S` is a free `S`-module of rank `p^(n + r)`. -/
theorem free_and_finrank_frobenius_mvPowerSeries {r : ℕ}
    (hr : @Module.finrank κ κ _ _ (frobenius κ p).toModule = p ^ r) :
    @Module.Free (MvPowerSeries σ κ) (MvPowerSeries σ κ) _ _
        (frobenius (MvPowerSeries σ κ) p).toModule ∧
      @Module.finrank (MvPowerSeries σ κ) (MvPowerSeries σ κ) _ _
        (frobenius (MvPowerSeries σ κ) p).toModule = p ^ (Fintype.card σ + r) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h1 := free_and_finrank_expand (σ := σ) (K := κ) p hp
  have h2 := free_and_finrank_map (σ := σ) (frobenius κ p) (pow_ne_zero r hp)
    ⟨@Module.Free.of_divisionRing _ _ _ _ (frobenius κ p).toModule, hr⟩
  have h := free_and_finrank_comp _ _ h1 h2
  rw [frobenius_mvPowerSeries_eq_comp]
  exact ⟨h.1, by rw [h.2, pow_add]⟩

/-- Volume 1, Remark 6.4.8 of the handbook, for the power series ring in `d` variables. Let `κ` be a field of prime characteristic `p` with `[κ : κ^p] = p^r`, and let `S = κ[[x_1, ..., x_d]]`. Then `F_* S` is a free `S`-module of rank `p^(d + r)`. -/
theorem free_and_finrank_frobenius_mvPowerSeries_fin (d : ℕ) {r : ℕ}
    (hr : @Module.finrank κ κ _ _ (frobenius κ p).toModule = p ^ r) :
    @Module.Free (MvPowerSeries (Fin d) κ) (MvPowerSeries (Fin d) κ) _ _
        (frobenius (MvPowerSeries (Fin d) κ) p).toModule ∧
      @Module.finrank (MvPowerSeries (Fin d) κ) (MvPowerSeries (Fin d) κ) _ _
        (frobenius (MvPowerSeries (Fin d) κ) p).toModule = p ^ (d + r) := by
  have h := free_and_finrank_frobenius_mvPowerSeries (Fin d) p hr
  rw [Fintype.card_fin] at h
  exact h

end PowerSeries

section Local

attribute [local instance] charP_mvPowerSeries

/-- Volume 1, Remark 6.4.8 of the handbook, for a complete regular local ring. Let `(R, m, κ)` be a regular local ring of dimension `d` and prime characteristic `p` that is complete and separated for the `m`-adic topology. Assume that `[κ : κ^p] = p^r`. Then `F_* R` is a free `R`-module of rank `p^(d + r)`. -/
theorem free_and_finrank_frobenius_of_isAdicComplete {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime]
    [CharP R p] [CharP (ResidueField R) p] {d r : ℕ} (hd : ringKrullDim R = d)
    (hr : @Module.finrank (ResidueField R) (ResidueField R) _ _
      (frobenius (ResidueField R) p).toModule = p ^ r) :
    @Module.Free R R _ _ (frobenius R p).toModule ∧
      @Module.finrank R R _ _ (frobenius R p).toModule = p ^ (d + r) := by
  obtain ⟨e⟩ := nonempty_ringEquiv_mvPowerSeries_of_charP (R := R) p
  have hd' : (maximalIdeal R).spanFinrank = d := by
    have := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans hd
    exact_mod_cast this
  have h := free_and_finrank_frobenius_of_ringEquiv p e
    (free_and_finrank_frobenius_mvPowerSeries_fin p (maximalIdeal R).spanFinrank hr)
  exact ⟨h.1, by rw [h.2, hd']⟩

/-- The completion of a Noetherian local ring of characteristic `p` has characteristic `p`. -/
theorem charP_adicCompletion_maximalIdeal (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (p : ℕ) [CharP R p] : CharP (AdicCompletion (maximalIdeal R) R) p :=
  charP_of_injective_algebraMap (adicCompletion_isLocalRing R).2.2.2 p

attribute [local instance] charP_adicCompletion_maximalIdeal

/-- Volume 1, Remark 6.4.8 of the handbook. Let `(R, m, κ)` be a regular local ring of dimension `d` and prime characteristic `p`, and let `R̂` be its `m`-adic completion. Assume that `[κ : κ^p] = p^r`. Then `F_* R̂` is a free `R̂`-module of rank `p^(d + r)`. -/
theorem free_and_finrank_frobenius_adicCompletion {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (p : ℕ) [Fact p.Prime] [CharP R p] [CharP (ResidueField R) p]
    {d r : ℕ} (hd : ringKrullDim R = d)
    (hr : @Module.finrank (ResidueField R) (ResidueField R) _ _
      (frobenius (ResidueField R) p).toModule = p ^ r) :
    @Module.Free (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal R) R) _ _
        (frobenius (AdicCompletion (maximalIdeal R) R) p).toModule ∧
      @Module.finrank (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal R) R)
        _ _ (frobenius (AdicCompletion (maximalIdeal R) R) p).toModule = p ^ (d + r) := by
  let S := AdicCompletion (maximalIdeal R) R
  have : IsRegularLocalRing S := (isRegularLocalRing_adicCompletion_iff R).mpr inferInstance
  have : CharP (ResidueField S) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (residue S), CharP.cast_eq_zero, map_zero])
  let eκ : ResidueField R ≃+* ResidueField S :=
    RingEquiv.ofBijective _ (adicCompletion_isLocalRing R).2.2.1
  have hr' := free_and_finrank_frobenius_of_ringEquiv p eκ
    ⟨@Module.Free.of_divisionRing _ _ _ _ (frobenius (ResidueField R) p).toModule, hr⟩
  have hdS : ringKrullDim S = d := (ringKrullDim_adicCompletion (R := R)).trans hd
  exact free_and_finrank_frobenius_of_isAdicComplete (R := S) p hdS hr'.2

end Local

end Singularity.Algebra
