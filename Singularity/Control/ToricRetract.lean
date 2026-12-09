/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.NoetherNormalization
import Singularity.Algebra.GradedMonoidAlgebra
import Singularity.Control.ToricMonoidNormal

/-!
# A toric monoid algebra is a retract of a polynomial ring

Let `Q ⊆ ℤ^r` be a toric monoid with no units other than `0`, and let `c ≥ 0`. This file shows that the monoid algebra `K[Q ⊕ ℕ^c]` is a subring of a polynomial ring `K[x_1, ..., x_s]` with a `K[Q ⊕ ℕ^c]`-linear retraction, and that `K[Q ⊕ ℕ^c]` is finite over a polynomial ring `K[y_1, ..., y_d]` with the `y_i` in the monomial ideal. These are the inputs of the theorem of Hochster for `K[Q]` in characteristic `p`, through the Frobenius purity of retracts of polynomial rings (`Singularity/Algebra/FrobeniusPurity.lean`). This is a step towards the Cohen-Macaulay part of Theorem 6.3.5(1) of Volume 10 of the handbook (item A.3.1(a) of Appendix A) in characteristic `p`.

## The proof

* Retraction (`exists_comapDomain_retraction`). Let `φ : M → N` be an injective map of monoids such that `φ(b) + n ∈ φ(M)` implies `n ∈ φ(M)`. Then `K[M] → K[N]` has the `K[M]`-linear retraction that keeps the monomials `e^(φ(m))` and kills the others.
* The embedding (`toricEmb`). By `IsToricMonoid.exists_isToricCone`, `Q = {a : t ⬝ a ≥ 0 for t ∈ T}` for a finite set `T` of forms. The map `(a, u) ↦ ((t ⬝ a)_(t ∈ T), u)` sends `Q ⊕ ℕ^c` to `ℕ^T ⊕ ℕ^c`. It is injective because `Q` has no units other than `0`, and it has the property above because `Q` is cut out by the forms of `T`.
* Noether normalization (`exists_finite_inj_algHom_mem_degIdeal`). For a grading `deg` of a finitely generated monoid `M` that vanishes only at `0`, Noether normalization over `K` gives `K[y_1, ..., y_d] → K[M]` injective and finite. Replacing `y_i` by `y_i - c_i`, with `c_i` the constant term of `y_i`, puts the `y_i` into the ideal of the monomials of positive degree.

## Main results

* `Singularity.exists_comapDomain_retraction`: the retraction of `K[M] → K[N]`.
* `Singularity.IsToricMonoid.exists_addMonoidHom_finsupp`: for a toric monoid `Q` with no units other than `0`, an embedding of `Q ⊕ ℕ^c` in `ℕ^s` for a finite set `s`, with the property above.
* `Singularity.exists_finite_inj_algHom_mem_degIdeal`: Noether normalization of `K[M]` with the parameters in the ideal of the monomials of positive degree.

## References

* [HR74] M. Hochster and J. L. Roberts, Rings of invariants of reductive groups acting on regular rings are Cohen-Macaulay, Adv. Math. 13 (1974).
-/

open AddMonoidAlgebra

namespace Singularity

section Retraction

variable (K : Type*) [CommRing K] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

omit [AddCommMonoid N] in
/-- A monomial outside the image of `φ` has no preimage under `comapDomain`. -/
theorem comapDomain_single_of_notMem_range {φ : M → N} (hφ : Function.Injective φ) {n : N}
    (hn : n ∉ Set.range φ) (c : K) : comapDomain φ hφ (single n c) = 0 := by
  ext m
  rw [coeff_comapDomain, Finsupp.comapDomain_apply, coeff_single,
    Finsupp.single_eq_of_ne (fun h => hn ⟨m, h⟩)]
  rfl

omit [AddCommMonoid M] [AddCommMonoid N] in
/-- `comapDomain` is a left inverse of `mapDomain` for an injective map. -/
theorem comapDomain_mapDomain {φ : M → N} (hφ : Function.Injective φ) (x : AddMonoidAlgebra K M) :
    comapDomain φ hφ (mapDomain φ x) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [mapDomain_zero, comapDomain_zero]
  | add x y hx hy => rw [mapDomain_add, comapDomain_add, hx, hy]
  | single m c => rw [mapDomain_single, comapDomain_single_map]

/-- **A retraction of a monoid algebra map.** Let `φ : M → N` be an injective map of monoids such that `φ(b) + n ∈ φ(M)` implies `n ∈ φ(M)`. Then `K[M] → K[N]` has a `K[M]`-linear retraction: the map that keeps the monomials `e^(φ(m))` and kills the others. -/
theorem exists_comapDomain_retraction (φ : M →+ N) (hφ : Function.Injective φ)
    (hsat : ∀ b n, φ b + n ∈ Set.range φ → n ∈ Set.range φ) :
    letI := (mapDomainRingHom K φ).toAlgebra
    ∃ ρ : AddMonoidAlgebra K N →ₗ[AddMonoidAlgebra K M] AddMonoidAlgebra K M,
      ∀ x, ρ (algebraMap (AddMonoidAlgebra K M) (AddMonoidAlgebra K N) x) = x := by
  let _ := (mapDomainRingHom K φ).toAlgebra
  refine ⟨{ toFun := comapDomain φ hφ
            map_add' := comapDomain_add φ hφ
            map_smul' := fun a x => ?_ }, fun x => comapDomain_mapDomain K hφ x⟩
  rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.id_apply, smul_eq_mul]
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, zero_mul, zero_mul, comapDomain_zero]
  | add a a' ha ha' => rw [map_add, add_mul, comapDomain_add, ha, ha', add_mul]
  | single b c =>
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, comapDomain_zero, mul_zero]
    | add x x' hx hx' => rw [mul_add, comapDomain_add, hx, hx', comapDomain_add, mul_add]
    | single n d =>
      rw [mapDomainRingHom_apply, mapDomain_single, single_mul_single]
      by_cases hn : n ∈ Set.range φ
      · obtain ⟨m, rfl⟩ := hn
        rw [← map_add, comapDomain_single_map, comapDomain_single_map, single_mul_single]
      · rw [comapDomain_single_of_notMem_range K hφ hn,
          comapDomain_single_of_notMem_range K hφ (fun h => hn (hsat b n h)), mul_zero]

end Retraction

section Toric

open scoped Matrix

variable {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {t : Finset (Fin r → ℤ)}

theorem mem_iff_of_eq_monoid_cone (ht : Q = Toric.monoid (Toric.cone t)) {a : Fin r → ℤ} :
    a ∈ Q ↔ ∀ v ∈ t, 0 ≤ a ⬝ᵥ v := by
  subst ht
  exact Toric.mem_monoid_cone_iff

/-- The embedding `(a, u) ↦ ((v ⬝ a)_(v ∈ t), u)` of `Q ⊕ ℕ^c` in `ℕ^t ⊕ ℕ^c`, for `Q = {a : v ⬝ a ≥ 0 for v ∈ t}`. -/
noncomputable def toricEmb (ht : Q = Toric.monoid (Toric.cone t)) (c : ℕ) :
    Q × (Fin c → ℕ) →+ (t ⊕ Fin c →₀ ℕ) where
  toFun x := Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun v : t => ((x.1 : Fin r → ℤ) ⬝ᵥ (v : Fin r → ℤ)).toNat) x.2)
  map_zero' := by
    ext j
    cases j <;> simp
  map_add' x y := by
    have hx := (mem_iff_of_eq_monoid_cone ht).1 (x.1.2)
    have hy := (mem_iff_of_eq_monoid_cone ht).1 (y.1.2)
    ext j
    cases j with
    | inl v =>
      rw [Finsupp.coe_add, Pi.add_apply]
      simp only [Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Prod.fst_add,
        AddSubmonoid.coe_add, add_dotProduct]
      exact Int.toNat_add (hx v v.2) (hy v v.2)
    | inr i => simp

theorem toricEmb_apply_inl (ht : Q = Toric.monoid (Toric.cone t)) (c : ℕ)
    (x : Q × (Fin c → ℕ)) (v : t) :
    toricEmb ht c x (Sum.inl v) = ((x.1 : Fin r → ℤ) ⬝ᵥ (v : Fin r → ℤ)).toNat :=
  rfl

theorem toricEmb_apply_inr (ht : Q = Toric.monoid (Toric.cone t)) (c : ℕ)
    (x : Q × (Fin c → ℕ)) (i : Fin c) : toricEmb ht c x (Sum.inr i) = x.2 i :=
  rfl

/-- The embedding `toricEmb` is injective when `Q` has no units other than `0`. -/
theorem toricEmb_injective (ht : Q = Toric.monoid (Toric.cone t))
    (hpt : ∀ a ∈ Q, -a ∈ Q → a = 0) (c : ℕ) : Function.Injective (toricEmb ht c) := by
  intro x y hxy
  have hdot : ∀ v ∈ t, (x.1 : Fin r → ℤ) ⬝ᵥ v = (y.1 : Fin r → ℤ) ⬝ᵥ v := fun v hv => by
    have h := DFunLike.congr_fun hxy (Sum.inl ⟨v, hv⟩)
    simp only [toricEmb_apply_inl] at h
    have hx := (mem_iff_of_eq_monoid_cone ht).1 (x.1.2) v hv
    have hy := (mem_iff_of_eq_monoid_cone ht).1 (y.1.2) v hv
    omega
  have hsub : (x.1 : Fin r → ℤ) - y.1 ∈ Q := (mem_iff_of_eq_monoid_cone ht).2 fun v hv => by
    rw [sub_dotProduct, hdot v hv, sub_self]
  have hsub' : -((x.1 : Fin r → ℤ) - y.1) ∈ Q := (mem_iff_of_eq_monoid_cone ht).2 fun v hv => by
    rw [neg_dotProduct, sub_dotProduct, hdot v hv, sub_self, neg_zero]
  refine Prod.ext (Subtype.ext (sub_eq_zero.mp (hpt _ hsub hsub'))) (funext fun i => ?_)
  exact DFunLike.congr_fun hxy (Sum.inr i)

/-- The image of `toricEmb` is saturated: if `φ(b) + n` lies in the image, so does `n`. -/
theorem toricEmb_add_mem_range (ht : Q = Toric.monoid (Toric.cone t)) (c : ℕ)
    (b : Q × (Fin c → ℕ)) (n : t ⊕ Fin c →₀ ℕ)
    (hn : toricEmb ht c b + n ∈ Set.range (toricEmb ht c)) :
    n ∈ Set.range (toricEmb ht c) := by
  obtain ⟨y, hy⟩ := hn
  have hb := (mem_iff_of_eq_monoid_cone ht).1 (b.1.2)
  have hy' := (mem_iff_of_eq_monoid_cone ht).1 (y.1.2)
  have hl : ∀ v : t, (y.1 : Fin r → ℤ) ⬝ᵥ v - (b.1 : Fin r → ℤ) ⬝ᵥ v = n (Sum.inl v) :=
    fun v => by
      have h := DFunLike.congr_fun hy (Sum.inl v)
      simp only [Finsupp.coe_add, Pi.add_apply, toricEmb_apply_inl] at h
      have := hb v v.2
      have := hy' v v.2
      omega
  have ha : (y.1 : Fin r → ℤ) - b.1 ∈ Q := (mem_iff_of_eq_monoid_cone ht).2 fun v hv => by
    rw [sub_dotProduct, hl ⟨v, hv⟩]
    exact Int.natCast_nonneg _
  refine ⟨(⟨_, ha⟩, fun i => n (Sum.inr i)), ?_⟩
  ext j
  cases j with
  | inl v =>
    rw [toricEmb_apply_inl, sub_dotProduct, hl v, Int.toNat_natCast]
  | inr i => rfl

/-- **An embedding of a toric monoid in `ℕ^s`.** Let `Q ⊆ ℤ^r` be a toric monoid with no units other than `0`. Then `Q ⊕ ℕ^c` embeds in `ℕ^σ` for a finite type `σ`, by a map `φ` such that `φ(b) + n ∈ φ(Q ⊕ ℕ^c)` implies `n ∈ φ(Q ⊕ ℕ^c)`. -/
theorem IsToricMonoid.exists_addMonoidHom_finsupp (hQ : IsToricMonoid Q)
    (hpt : ∀ a ∈ Q, -a ∈ Q → a = 0) (c : ℕ) :
    ∃ (σ : Type) (_ : Fintype σ) (φ : Q × (Fin c → ℕ) →+ (σ →₀ ℕ)), Function.Injective φ ∧
      ∀ b n, φ b + n ∈ Set.range φ → n ∈ Set.range φ := by
  obtain ⟨t, -, ht⟩ := hQ.exists_isToricCone
  exact ⟨_, inferInstance, toricEmb ht c, toricEmb_injective ht hpt c,
    toricEmb_add_mem_range ht c⟩

end Toric

section NoetherNormalization

open MvPolynomial Singularity.Algebra

variable {K M : Type*} [Field K] [AddCommMonoid M]

/-- **Noether normalization of a graded monoid algebra at its monomial ideal.** Let `M` be a finitely generated monoid with a grading `deg` that vanishes only at `0`. Then there are `d` and an injective finite map `K[y_1, ..., y_d] → K[M]` that sends each `y_i` into the ideal of the monomials of positive degree. Noether normalization gives the map, and subtracting from each `y_i` its constant term moves it into this ideal. -/
theorem exists_finite_inj_algHom_mem_degIdeal [AddMonoid.FG M] (deg : M →+ ℕ)
    (hdeg : ∀ m, deg m = 0 → m = 0) :
    ∃ (d : ℕ) (g : MvPolynomial (Fin d) K →ₐ[K] AddMonoidAlgebra K M), Function.Injective g ∧
      g.Finite ∧ ∀ i, g (X i) ∈ degIdeal (k := K) deg 1 := by
  obtain ⟨d, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg K (AddMonoidAlgebra K M)
  let a : Fin d → K := fun i => (g (X i)).coeff 0
  let τ : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K := aeval fun i => X i - C (a i)
  let τ' : MvPolynomial (Fin d) K →ₐ[K] MvPolynomial (Fin d) K := aeval fun i => X i + C (a i)
  have h1 : τ'.comp τ = AlgHom.id K _ := algHom_ext fun i => by
    simp [τ, τ']
  have h2 : τ.comp τ' = AlgHom.id K _ := algHom_ext fun i => by
    simp [τ, τ']
  have hinj : Function.Injective τ := Function.LeftInverse.injective (g := τ') fun x => by
    rw [← AlgHom.comp_apply, h1, AlgHom.id_apply]
  have hsurj : Function.Surjective τ := Function.RightInverse.surjective (g := τ') fun x => by
    rw [← AlgHom.comp_apply, h2, AlgHom.id_apply]
  refine ⟨d, g.comp τ, hg.comp hinj, hfin.comp (AlgHom.Finite.of_surjective τ hsurj),
    fun i => ?_⟩
  rw [mem_degIdeal]
  intro m hm
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  obtain rfl := hdeg m h0
  apply Finsupp.mem_support_iff.mp hm
  simp [τ, a, coe_algebraMap]

end NoetherNormalization

end Singularity
