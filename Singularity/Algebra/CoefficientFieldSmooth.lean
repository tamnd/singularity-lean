/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Smooth.AdicCompletion
import Singularity.Algebra.CohenRegular

/-!
# Coefficient fields from formal smoothness

This file proves the lifting theorem of Grothendieck for complete local rings. Let `k` be a ring, and let `(R, m, κ)` be a local `k`-algebra that is complete and separated for the `m`-adic topology. If `κ` is formally smooth over `k`, then the residue map `R → κ` has a section `κ → R` that is a `k`-algebra map. Its image is a coefficient field of `R`.

The proof lifts the identity of `κ = R / m` step by step to maps `κ → R / m^n`. Each step lifts along the surjection `R / m^(n+1) → R / m^n`, whose kernel has square zero, and formal smoothness gives the lift. The limit of these maps is a map to the completion of `R`, which is `R` itself. Mathlib proves this as `Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete`.

With this coefficient field, `Singularity.Algebra.nonempty_algEquiv_mvPowerSeries_of_isRegularLocalRing` gives the Cohen structure theorem `R ≅ κ[[X_1, ..., X_d]]` for a complete regular local ring whose residue field is formally smooth over some base ring.

Each field `L` of characteristic `p` is formally smooth over `𝔽_p`, so this covers every complete regular local ring of characteristic `p`, also when the residue field is not perfect. The proof does not use a `p`-basis. Let `B → B ⧸ I` be a surjection with `I^2 = 0`, and let `f : L → B ⧸ I` be a ring map. For `ε ∈ I` we have `(β + ε)^p = β^p`, so `x ↦ (lift of f x)^p` is a ring map `L → B`. It defines `f` on the subfield `K₀ = L^p`. Zorn's lemma then extends this lift from `K₀` to `L`, one element `b` at a time. The minimal polynomial of `b` over the current field `M` is `X^p - b^p`, and each lift `β` of `f b` is a root of its image in `B`.

## Main results

* `exists_algHom_residue_section_of_formallySmooth`: a `k`-algebra section `κ → R` of the residue map when `κ` is formally smooth over `k` (Volume 1, Theorem 4.4.4 of the handbook, in the formally smooth case).
* `nonempty_ringEquiv_mvPowerSeries_of_formallySmooth`: the Cohen structure theorem `R ≅ κ[[X_1, ..., X_d]]` in this case (Volume 1, Theorem 4.4.7 of the handbook).
* `PartialLift`: a lift of `f : L → B ⧸ I` on an intermediate field of `L / K₀`.
* `exists_lift_of_forall_pow`: if `L^p ⊆ K₀` and `β^p = x^p` in `B` for each lift `β` of `f x`, then `f` lifts to `L → B`.
* `formallySmooth_zmod_of_field`: each field of characteristic `p` is formally smooth over `𝔽_p`.
* `nonempty_ringEquiv_mvPowerSeries_of_charP`: the Cohen structure theorem `R ≅ κ[[X_1, ..., X_d]]` for each complete regular local ring of characteristic `p` (Volume 1, Theorem 4.4.7 of the handbook).

## References

* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings, Trans. Amer. Math. Soc. 59 (1946).
* [EGA4-1] A. Grothendieck, Éléments de géométrie algébrique IV, Chapitre 0, Section 19, Publ. Math. IHES 20 (1964).
-/

universe u

namespace Singularity.Algebra

open IsLocalRing

/-- Volume 1, Theorem 4.4.4 of the handbook, in the formally smooth case ([EGA4-1], 0.19.6.1). Let `k` be a ring, and let `(R, m, κ)` be a local `k`-algebra that is complete and separated for the `m`-adic topology. Let `κ` be formally smooth over `k`. Then the residue map `R → κ` has a section `τ : κ → R` that is a `k`-algebra map. The image of `τ` is a coefficient field of `R`. -/
theorem exists_algHom_residue_section_of_formallySmooth {k : Type*} [CommRing k]
    {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R] [IsAdicComplete (maximalIdeal R) R]
    [Algebra.FormallySmooth k (ResidueField R)] :
    ∃ τ : ResidueField R →ₐ[k] R, ∀ a, residue R (τ a) = a := by
  obtain ⟨τ, hτ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal R) (AlgHom.id k (ResidueField R))
  exact ⟨τ, fun a => congr($hτ a)⟩

/-- Volume 1, Theorem 4.4.7 of the handbook, the Cohen structure theorem, in the formally smooth case. Let `k` be a ring, and let `(R, m, κ)` be a regular local `k`-algebra that is complete and separated for the `m`-adic topology. Let `κ` be formally smooth over `k`, and let `d = spanFinrank m`. Then `R` is isomorphic to the power series ring `κ[[X_1, ..., X_d]]`. -/
theorem nonempty_ringEquiv_mvPowerSeries_of_formallySmooth (k : Type*) [CommRing k]
    {R : Type u} [CommRing R] [IsRegularLocalRing R] [Algebra k R]
    [IsAdicComplete (maximalIdeal R) R] [Algebra.FormallySmooth k (ResidueField R)] :
    Nonempty (MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃+* R) := by
  obtain ⟨τ, hτ⟩ := exists_algHom_residue_section_of_formallySmooth (k := k) (R := R)
  let : Algebra (ResidueField R) R := τ.toRingHom.toAlgebra
  obtain ⟨e⟩ := nonempty_algEquiv_mvPowerSeries_of_isRegularLocalRing (R := R)
    (K := ResidueField R) fun a => ⟨a, hτ a⟩
  exact ⟨e.toRingEquiv⟩

section CharP

open Polynomial

variable {K₀ L B : Type*} [Field K₀] [Field L] [Algebra K₀ L] [CommRing B] [Algebra K₀ B]

/-- A partial lift of a `K₀`-algebra map `f : L → B ⧸ I`. It is a `K₀`-algebra map from an intermediate field `M` of `L / K₀` to `B` whose composition with `B → B ⧸ I` is the restriction of `f` to `M`. -/
structure PartialLift (I : Ideal B) (f : L →ₐ[K₀] B ⧸ I) where
  /-- The domain of the partial lift. -/
  carrier : IntermediateField K₀ L
  /-- The map on the domain. -/
  emb : carrier →ₐ[K₀] B
  /-- The map lifts `f`. -/
  mk_emb : ∀ x : carrier, Ideal.Quotient.mk I (emb x) = f x

/-- Let `K₀ → L` be a map of fields, where `L` has characteristic `p` and each `x^p` comes from `K₀`. Let `B` be a `K₀`-algebra, let `I` be an ideal of `B`, and let `f : L → B ⧸ I` be a `K₀`-algebra map. Assume that `β^p = c` in `B` whenever `β` lifts `f x` and `c ∈ K₀` maps to `x^p`. Then `f` lifts to a `K₀`-algebra map `L → B`.
The proof uses Zorn's lemma on the partial lifts. Let `M` be the domain of a maximal partial lift `g`, and let `b ∉ M`. Then `X^p - b^p` is the minimal polynomial of `b` over `M`. For a lift `β` of `f b`, the hypothesis gives `β^p = g (b^p)`. So `g` extends to `M(b)` with `b ↦ β`, which contradicts the maximality. -/
theorem exists_lift_of_forall_pow (p : ℕ) [hp : Fact p.Prime] [CharP L p] (I : Ideal B)
    (f : L →ₐ[K₀] B ⧸ I) (hpow : ∀ x : L, ∃ c : K₀, algebraMap K₀ L c = x ^ p)
    (hB : ∀ (x : L) (c : K₀) (β : B), algebraMap K₀ L c = x ^ p →
      Ideal.Quotient.mk I β = f x → β ^ p = algebraMap K₀ B c) :
    ∃ g : L →ₐ[K₀] B, (Ideal.Quotient.mkₐ K₀ I).comp g = f := by
  classical
  let r : PartialLift I f → PartialLift I f → Prop := fun a b =>
    ∃ h : a.carrier ≤ b.carrier, ∀ x, b.emb (IntermediateField.inclusion h x) = a.emb x
  have htrans : ∀ {a b c}, r a b → r b c → r a c := by
    rintro a b c ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
    exact ⟨h₁.trans h₂, fun x => (h₂' (IntermediateField.inclusion h₁ x)).trans (h₁' x)⟩
  let base : PartialLift I f :=
    { carrier := ⊥
      emb := (Algebra.ofId K₀ B).comp (IntermediateField.botEquiv K₀ L).toAlgHom
      mk_emb := fun x => by
        have := IntermediateField.algHom_ext_of_eq_adjoin K₀ (S := ⊥) (s := ∅)
          (IntermediateField.adjoin_empty K₀ L).symm
          (φ₁ := (Ideal.Quotient.mkₐ K₀ I).comp
            ((Algebra.ofId K₀ B).comp (IntermediateField.botEquiv K₀ L).toAlgHom))
          (φ₂ := f.comp (IntermediateField.val ⊥)) (fun x hx => hx.elim)
        exact congr($this x) }
  have hchain : ∀ c : Set (PartialLift I f), IsChain r c → ∃ ub, ∀ a ∈ c, r a ub := by
    intro c hc
    rcases isEmpty_or_nonempty c with hce | hce
    · exact ⟨base, fun a ha => (hce.false ⟨a, ha⟩).elim⟩
    let t : c → IntermediateField K₀ L := fun i => i.1.carrier
    have key : ∀ (i j : c) (h : t i ≤ t j) (x : t i),
        j.1.emb (IntermediateField.inclusion h x) = i.1.emb x := by
      intro i j h x
      by_cases hij : i = j
      · subst hij
        rfl
      · rcases hc i.2 j.2 (fun h' => hij (Subtype.ext h')) with ⟨_, h'⟩ | ⟨_, h'⟩
        · exact h' x
        · exact (h' (IntermediateField.inclusion h x)).symm
    have dir : Directed (· ≤ ·) t := fun i j => by
      by_cases hij : i = j
      · subst hij
        exact ⟨i, le_rfl, le_rfl⟩
      · rcases hc i.2 j.2 (fun h' => hij (Subtype.ext h')) with ⟨h', _⟩ | ⟨h', _⟩
        · exact ⟨j, h', le_rfl⟩
        · exact ⟨i, le_rfl, h'⟩
    let emb : ↥(iSup t) →ₐ[K₀] B :=
      Subalgebra.iSupLift (fun i => (t i).toSubalgebra) dir (fun i => i.1.emb)
        (fun i j h => AlgHom.ext fun x => (key i j h x).symm) (iSup t).toSubalgebra
        (IntermediateField.toSubalgebra_iSup_of_directed dir).le
    refine ⟨⟨iSup t, emb, fun x => ?_⟩, fun a ha => ⟨le_iSup t ⟨a, ha⟩, fun x => ?_⟩⟩
    · have hx : (x : L) ∈ ⋃ i, (t i : Set L) := by
        rw [← IntermediateField.coe_iSup_of_directed dir]
        exact x.2
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      have h1 : emb x = i.1.emb ⟨x, hi⟩ := Subalgebra.iSupLift_of_mem (fun i => (t i).toSubalgebra) x hi
      rw [h1]
      exact i.1.mk_emb ⟨x, hi⟩
    · have h1 : emb (IntermediateField.inclusion (le_iSup t ⟨a, ha⟩) x) =
          (⟨a, ha⟩ : c).1.emb ⟨x, x.2⟩ :=
        Subalgebra.iSupLift_of_mem (fun i => (t i).toSubalgebra) _ x.2
      exact h1
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hchain htrans
  have hall : ∀ b : L, b ∈ m.carrier := by
    intro b
    by_contra hb
    obtain ⟨c, hc⟩ := hpow b
    obtain ⟨β, hβ⟩ := Ideal.Quotient.mk_surjective (f b)
    let M := m.carrier
    let a : M := algebraMap K₀ M c
    have ha : (a : L) = b ^ p := hc
    have hirr : Irreducible (X ^ p - C a : M[X]) := by
      refine X_pow_sub_C_irreducible_of_prime hp.out fun y hy => hb ?_
      have hy' : (y : L) ^ p = b ^ p := by
        rw [← ha, ← hy]
        rfl
      have hyb : (y : L) = b := frobenius_inj L p hy'
      exact hyb ▸ y.2
    have haeval : aeval b (X ^ p - C a : M[X]) = 0 := by
      rw [map_sub, aeval_X_pow, aeval_C]
      exact sub_eq_zero.mpr ha.symm
    have hmonic : (X ^ p - C a : M[X]).Monic := monic_X_pow_sub_C a hp.out.ne_zero
    have hint : IsIntegral M b := ⟨_, hmonic, haeval⟩
    have hmin : minpoly M b = X ^ p - C a :=
      (minpoly.eq_of_irreducible_of_monic hirr haeval hmonic).symm
    have hlift : eval₂ (m.emb : M →+* B) β (minpoly M b) = 0 := by
      rw [hmin, eval₂_sub, eval₂_X_pow, eval₂_C]
      have h1 : (m.emb : M →+* B) a = algebraMap K₀ B c := m.emb.commutes c
      rw [h1, hB b c β hc hβ, sub_self]
    let e := IntermediateField.adjoinRootEquivAdjoin M hint
    let ψ : IntermediateField.adjoin M {b} →+* B :=
      (AdjoinRoot.lift (m.emb : M →+* B) β hlift).comp e.symm.toAlgHom.toRingHom
    have hψM : ∀ y : M, ψ (algebraMap M (IntermediateField.adjoin M {b}) y) = m.emb y := by
      intro y
      change AdjoinRoot.lift _ β hlift (e.symm (algebraMap M _ y)) = _
      rw [e.symm.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
      rfl
    have hψb : ψ (IntermediateField.AdjoinSimple.gen M b) = β := by
      change AdjoinRoot.lift _ β hlift (e.symm (IntermediateField.AdjoinSimple.gen M b)) = _
      rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.lift_root]
    let N : IntermediateField K₀ L := (IntermediateField.adjoin M {b}).restrictScalars K₀
    let emb' : N →ₐ[K₀] B :=
      { toFun := fun x => ψ ⟨x.1, x.2⟩
        map_one' := ψ.map_one
        map_mul' := fun x y => ψ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
        map_zero' := ψ.map_zero
        map_add' := fun x y => ψ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
        commutes' := fun k => (hψM (algebraMap K₀ M k)).trans (m.emb.commutes k) }
    have hMN : M ≤ N := fun x hx => (IntermediateField.adjoin M {b}).algebraMap_mem ⟨x, hx⟩
    have hext : ∀ x : M, emb' (IntermediateField.inclusion hMN x) = m.emb x := fun x => hψM x
    have hmk : ∀ x : N, Ideal.Quotient.mk I (emb' x) = f x := by
      have := IntermediateField.algHom_ext_of_eq_adjoin K₀ (S := N) (s := (M : Set L) ∪ {b})
        (IntermediateField.restrictScalars_adjoin (F := K₀) M {b})
        (φ₁ := (Ideal.Quotient.mkₐ K₀ I).comp emb') (φ₂ := f.comp (IntermediateField.val N))
        (fun x hx => by
          rcases hx with hx | hx
          · exact (congrArg (Ideal.Quotient.mk I) (hext ⟨x, hx⟩)).trans (m.mk_emb ⟨x, hx⟩)
          · rw [Set.mem_singleton_iff] at hx
            subst hx
            exact (congrArg (Ideal.Quotient.mk I) hψb).trans hβ)
      exact fun x => congr($this x)
    obtain ⟨hNM, -⟩ := hm ⟨N, emb', hmk⟩ ⟨hMN, hext⟩
    exact hb (hNM (IntermediateField.mem_adjoin_simple_self M b))
  refine ⟨{ toFun := fun x => m.emb ⟨x, hall x⟩
            map_one' := m.emb.map_one
            map_mul' := fun x y => m.emb.map_mul ⟨x, hall x⟩ ⟨y, hall y⟩
            map_zero' := m.emb.map_zero
            map_add' := fun x y => m.emb.map_add ⟨x, hall x⟩ ⟨y, hall y⟩
            commutes' := fun k => m.emb.commutes k }, AlgHom.ext fun x => m.mk_emb ⟨x, hall x⟩⟩

/-- Each field `L` of characteristic `p` is formally smooth over `𝔽_p` ([EGA4-1], 0.19.6.1). Let `B → B ⧸ I` be a surjection with `I^2 = 0`, and let `f : L → B ⧸ I` be a ring map. Choose a lift `s y ∈ B` of each `y ∈ B ⧸ I`. Then `φ x = (s (f x))^p` does not depend on the choice, because `(β + ε)^p = β^p` for `ε ∈ I`. So `φ : L → B` is a ring map. Let `K₀ = L^p`. The map `x^p ↦ φ x` makes `B` a `K₀`-algebra, and `f` is a `K₀`-algebra map. Then `exists_lift_of_forall_pow` gives the lift. -/
theorem formallySmooth_zmod_of_field (p : ℕ) [hp : Fact p.Prime] (L : Type*) [Field L]
    [Algebra (ZMod p) L] : Algebra.FormallySmooth (ZMod p) L := by
  have : CharP L p := (Algebra.charP_iff (ZMod p) L p).mp inferInstance
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f => ?_
  rcases subsingleton_or_nontrivial B with hB | hB
  · refine ⟨{ toFun := fun _ => 0
              map_one' := Subsingleton.elim _ _
              map_mul' := fun _ _ => Subsingleton.elim _ _
              map_zero' := rfl
              map_add' := fun _ _ => Subsingleton.elim _ _
              commutes' := fun _ => Subsingleton.elim _ _ }, AlgHom.ext fun x => ?_⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (f x)
    rw [← hy]
    exact congrArg (Ideal.Quotient.mk I) (Subsingleton.elim _ _)
  have : CharP B p := (Algebra.charP_iff (ZMod p) B p).mp inferInstance
  have hpow_eq : ∀ a b : B, Ideal.Quotient.mk I a = Ideal.Quotient.mk I b → a ^ p = b ^ p := by
    intro a b hab
    have hd : a - b ∈ I := Ideal.Quotient.eq.mp hab
    have h2 : (a - b) ^ 2 = 0 := by
      have h3 : (a - b) ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hd 2
      rw [hI] at h3
      exact (Submodule.mem_bot B).mp h3
    have hp0 : (a - b) ^ p = 0 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hp.out.two_le
      rw [hn, pow_add, h2, zero_mul]
    calc a ^ p = (b + (a - b)) ^ p := by congr 1; ring
      _ = b ^ p := by rw [add_pow_char, hp0, add_zero]
  let σ : B ⧸ I → B := fun y => (Ideal.Quotient.mk_surjective y).choose
  have hσ : ∀ y, Ideal.Quotient.mk I (σ y) = y := fun y =>
    (Ideal.Quotient.mk_surjective y).choose_spec
  let φ : L →+* B :=
    { toFun := fun x => σ (f x) ^ p
      map_one' := by
        change σ (f 1) ^ p = 1
        rw [hpow_eq (σ (f 1)) 1 (by rw [hσ, map_one, map_one]), one_pow]
      map_mul' := fun x y => by
        change σ (f (x * y)) ^ p = σ (f x) ^ p * σ (f y) ^ p
        rw [← mul_pow]
        exact hpow_eq _ _ (by rw [hσ, map_mul, map_mul, hσ, hσ])
      map_zero' := by
        change σ (f 0) ^ p = 0
        rw [hpow_eq (σ (f 0)) 0 (by rw [hσ, map_zero, map_zero]), zero_pow hp.out.ne_zero]
      map_add' := fun x y => by
        change σ (f (x + y)) ^ p = σ (f x) ^ p + σ (f y) ^ p
        rw [← add_pow_char]
        exact hpow_eq _ _ (by rw [hσ, map_add, map_add, hσ, hσ]) }
  let K₀ : Subfield L := (frobenius L p).fieldRange
  let e : L ≃+* K₀ := (frobenius L p).rangeRestrictFieldEquiv
  have hfrob : ∀ c : K₀, (e.symm c : L) ^ p = c := fun c =>
    RingHom.rangeRestrictFieldEquiv_apply_symm_apply (frobenius L p) c
  let ψ₀ : K₀ →+* B := φ.comp e.symm.toRingHom
  let _ : Algebra K₀ B := ψ₀.toAlgebra
  let f' : L →ₐ[K₀] B ⧸ I :=
    { f.toRingHom with
      commutes' := fun c => by
        change f (c : L) = Ideal.Quotient.mk I (σ (f (e.symm c)) ^ p)
        rw [map_pow, hσ, ← map_pow, hfrob] }
  have hpow : ∀ x : L, ∃ c : K₀, algebraMap K₀ L c = x ^ p := fun x =>
    ⟨e x, RingHom.rangeRestrictFieldEquiv_apply_coe (frobenius L p) x⟩
  have hB' : ∀ (x : L) (c : K₀) (β : B), algebraMap K₀ L c = x ^ p →
      Ideal.Quotient.mk I β = f' x → β ^ p = algebraMap K₀ B c := by
    intro x c β hc hβ
    have hx : e.symm c = x := frobenius_inj L p ((hfrob c).trans hc)
    change β ^ p = σ (f (e.symm c)) ^ p
    rw [hx]
    exact hpow_eq _ _ (by rw [hσ]; exact hβ)
  obtain ⟨g, hg⟩ := exists_lift_of_forall_pow p I f' hpow hB'
  refine ⟨{ g.toRingHom with commutes' := fun z => ?_ }, AlgHom.ext fun x => congr($hg x)⟩
  exact congr($(Subsingleton.elim ((g : L →+* B).comp (algebraMap (ZMod p) L))
    (algebraMap (ZMod p) B)) z)

end CharP

/-- Volume 1, Theorem 4.4.7 of the handbook, the Cohen structure theorem, in characteristic `p`. Let `(R, m, κ)` be a regular local ring of characteristic `p` that is complete and separated for the `m`-adic topology, and let `d = spanFinrank m`. Then `R` is isomorphic to the power series ring `κ[[X_1, ..., X_d]]`. The residue field `κ` need not be perfect, because each field of characteristic `p` is formally smooth over `𝔽_p`. -/
theorem nonempty_ringEquiv_mvPowerSeries_of_charP {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime]
    [CharP R p] :
    Nonempty (MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃+* R) := by
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  have := formallySmooth_zmod_of_field p (ResidueField R)
  exact nonempty_ringEquiv_mvPowerSeries_of_formallySmooth (ZMod p)

end Singularity.Algebra
