/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasisSeparable
import Singularity.Valuation.T7UnobstructedStep
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.GroupTheory.IndexNSmul

/-!
# The pair criterion (Target T7)

TODO module doc.
-/

open Module

namespace Singularity

namespace T7PairCriterion

open Singularity.Algebra

/-! ### One field with a finite `p`-basis -/

section OneField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
  {B : Finset K}

/-- A field with a finite `p`-basis is finite dimensional over `k K^p`. -/
theorem finiteDimensional_of_isPBasis (hB : IsPBasis k p B) :
    FiniteDimensional (pSubring (K := K) k p) K :=
  Module.Finite.of_basis (Module.Basis.mk hB.1 hB.2)

/-- The basis of `K` over `k K^p` that the `p`-monomials in a finite `p`-basis `B` give. -/
noncomputable def monBasis (hB : IsPBasis k p B) :
    Module.Basis (B → Fin p) (pSubring (K := K) k p) K :=
  Module.Basis.mk hB.1 hB.2

theorem monBasis_apply (hB : IsPBasis k p B) (α : B → Fin p) : monBasis hB α = pMonomial B α :=
  Module.Basis.mk_apply _ _ _

/-- The `p`-monomial with the exponent `0` is `1`. -/
theorem pMonomial_zero (B : Finset K) : pMonomial (p := p) B 0 = 1 := by
  simp [pMonomial]

/-- An element of `k K^p` has no coordinate at a `p`-monomial other than `1`. -/
theorem monBasis_repr_of_mem (hB : IsPBasis k p B) {x : K} (hx : x ∈ pSubring (K := K) k p)
    {α : B → Fin p} (hα : α ≠ 0) : (monBasis hB).repr x α = 0 := by
  have h : x = (⟨x, hx⟩ : pSubring (K := K) k p) • monBasis hB 0 := by
    rw [monBasis_apply, pMonomial_zero, Subring.smul_def, smul_eq_mul, mul_one]
  rw [h, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    if_neg (Ne.symm hα), smul_zero]

/-- The basis `(db)_{b ∈ B}` of `Ω_{K/k}` for a finite `p`-basis `B` of `K` over `k`
(Volume 1, Theorem 6.2.3 of the handbook). -/
noncomputable def dBasis (hB : IsPBasis k p B) : Module.Basis B K Ω[K⁄k] :=
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  Module.Basis.mk (linearIndependent_D_pBasis hB) (span_D_pBasis hB).ge

theorem dBasis_apply (hB : IsPBasis k p B) (b : B) :
    dBasis hB b = KaehlerDifferential.D k K b :=
  Module.Basis.mk_apply _ _ _

/-- The empty set is `p`-independent. -/
theorem isPIndependent_empty : IsPIndependent k p (∅ : Finset K) := by
  rw [isPIndependent_iff_finrank]
  simp [IntermediateField.adjoin_empty]

/-- If `S` is `p`-independent and `b ∉ k K^p(S)`, then `S ∪ {b}` is `p`-independent. -/
theorem isPIndependent_insert [DecidableEq K] {S : Finset K} (hS : IsPIndependent k p S) {b : K}
    (hb : b ∉ IntermediateField.adjoin (pSubring (K := K) k p) (S : Set K)) :
    IsPIndependent k p (insert b S) := by
  have hbS : b ∉ S := fun h => hb (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr h))
  rw [isPIndependent_iff_finrank] at hS ⊢
  rw [finrank_adjoin_insert hb, hS, Finset.card_insert_of_notMem hbS, pow_succ']

/-- An element `g ∉ k K^p` is `p`-independent. -/
theorem isPIndependent_singleton {g : K} (hg : g ∉ pSubring (K := K) k p) :
    IsPIndependent k p ({g} : Finset K) := by
  classical
  have h : g ∉ IntermediateField.adjoin (pSubring (K := K) k p) ((∅ : Finset K) : Set K) := by
    rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot]
    rintro ⟨y, rfl⟩
    exact hg y.2
  have := isPIndependent_insert isPIndependent_empty h
  rwa [insert_empty_eq] at this

/-- For `g ∉ k K^p` the degree `[k K^p(g) : k K^p]` is `p`. -/
theorem finrank_adjoin_simple {g : K} (hg : g ∉ pSubring (K := K) k p) :
    finrank (pSubring (K := K) k p) (IntermediateField.adjoin (pSubring (K := K) k p) {g}) = p := by
  have := (isPIndependent_iff_finrank _).mp (isPIndependent_singleton hg)
  rwa [Finset.coe_singleton, Finset.card_singleton, pow_one] at this

/-- The differentials of a `p`-independent set are linearly independent over `K`. -/
theorem linearIndependent_D_of_isPIndependent (hB : IsPBasis k p B) {S : Finset K}
    (hS : IsPIndependent k p S) :
    LinearIndependent K fun s : S => KaehlerDifferential.D k K s := by
  haveI := finiteDimensional_of_isPBasis hB
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨B', hSB', hB'⟩ := hS.exists_isPBasis_superset
  exact (linearIndependent_D_pBasis hB').comp (fun s : S => (⟨s, hSB' s.2⟩ : B'))
    fun s t h => Subtype.ext (Subtype.ext_iff.mp h)

/-- **The kernel of `d`** ([Mat, Section 26], used in Volume 9, Section 11.44 of the handbook). For a
field `K` with a finite `p`-basis over `k`, an element `g` has `dg = 0` if and only if
`g ∈ k K^p`. -/
theorem D_eq_zero_iff (hB : IsPBasis k p B) (g : K) :
    KaehlerDifferential.D k K g = 0 ↔ g ∈ pSubring (K := K) k p := by
  refine ⟨fun h => ?_, fun h => derivation_map_pSubring _ h⟩
  by_contra hg
  exact (linearIndependent_D_of_isPIndependent hB (isPIndependent_singleton hg)).ne_zero
    ⟨g, Finset.mem_singleton_self g⟩ h

/-- **Lemma 11.29.1, statement 3** (Volume 9 of the handbook). Let `K` have a finite `p`-basis over
`k`, and let `a ∉ k K^p`. Then `g ∈ k K^p(a)` if and only if `dg ∈ K · da`. -/
theorem mem_adjoin_iff (hB : IsPBasis k p B) {a : K} (ha : a ∉ pSubring (K := K) k p) (g : K) :
    g ∈ IntermediateField.adjoin (pSubring (K := K) k p) {a} ↔
      KaehlerDifferential.D k K g ∈ K ∙ KaehlerDifferential.D k K a := by
  classical
  constructor
  · intro hg
    have hg' : g ∈ Algebra.adjoin (pSubring (K := K) k p) {a} := by
      rw [← adjoin_toSubalgebra_pSubring]
      exact hg
    induction hg' using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact Submodule.mem_span_singleton_self _
    | algebraMap r =>
      rw [derivation_map_pSubring (KaehlerDifferential.D k K) (x := algebraMap _ K r) r.2]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]
      exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  · intro hg
    by_contra hga
    have h2 : IsPIndependent k p (insert g {a}) :=
      isPIndependent_insert (isPIndependent_singleton ha) (by rwa [Finset.coe_singleton])
    have hne : g ≠ a := fun h => hga (by rw [h]; exact IntermediateField.mem_adjoin_simple_self _ a)
    have := (linearIndependent_D_of_isPIndependent hB h2).notMem_span_image
      (s := {⟨a, by simp⟩}) (x := ⟨g, by simp⟩) (by simpa using hne)
    rw [Set.image_singleton] at this
    exact this hg

/-- The map `Φ(g)_b = c_{b₀} ∂_b g - c_b ∂_{b₀} g` of the proof of Theorem 11.44.4 (Volume 9 of
the handbook), for a basis `d` of `Ω_{K/k}` with the dual coordinates `∂_b`. It is linear over
`k K^p`. -/
noncomputable def phi {ι : Type*} (d : Module.Basis ι K Ω[K⁄k]) (c : ι → K) (b0 : ι) :
    K →ₗ[pSubring (K := K) k p] (ι → K) where
  toFun y b := c b0 * d.repr (KaehlerDifferential.D k K y) b -
    c b * d.repr (KaehlerDifferential.D k K y) b0
  map_add' y z := by
    funext b
    simp only [map_add, Finsupp.add_apply, Pi.add_apply]
    ring
  map_smul' r y := by
    funext b
    simp only [Subring.smul_def, smul_eq_mul, derivation_map_pSubring_mul, map_smul,
      Finsupp.smul_apply, RingHom.id_apply, Pi.smul_apply]
    ring

theorem phi_apply {ι : Type*} (d : Module.Basis ι K Ω[K⁄k]) (c : ι → K) (b0 : ι) (y : K) (b : ι) :
    phi d c b0 y b = c b0 * d.repr (KaehlerDifferential.D k K y) b -
      c b * d.repr (KaehlerDifferential.D k K y) b0 :=
  rfl

/-- For `c_{b₀} ≠ 0`, the form `dg` lies on the line of `ω = ∑_b c_b d_b` if and only if
`Φ(g) = 0`. -/
theorem mem_span_singleton_iff_phi_eq_zero {ι : Type*} [Fintype ι] (d : Module.Basis ι K Ω[K⁄k])
    {c : ι → K} {b0 : ι} (hc : c b0 ≠ 0) (y : K) :
    KaehlerDifferential.D k K y ∈ K ∙ (∑ b, c b • d b) ↔ phi d c b0 y = 0 := by
  constructor
  · rintro ⟨e, he⟩
    funext b
    rw [phi_apply, ← he, map_smul, Module.Basis.repr_sum_self, Finsupp.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    ring
  · intro h
    refine ⟨d.repr (KaehlerDifferential.D k K y) b0 / c b0, d.ext_elem fun b => ?_⟩
    have hb := congrFun h b
    rw [phi_apply, Pi.zero_apply, sub_eq_zero] at hb
    rw [map_smul, Module.Basis.repr_sum_self, Finsupp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination hb.symm

end OneField

/-! ### A separable extension `E / L` -/

section Pair

variable {k L E : Type*} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E] [Algebra L E]
  [IsScalarTower k L E] {p : ℕ} [hp : Fact p.Prime] [CharP L p] [CharP E p]
  [Algebra.IsSeparable L E] {B : Finset L}

/-- The image of a `p`-basis of `L` is a `p`-basis of `E`. -/
theorem isPBasis_image [DecidableEq E] (hB : IsPBasis k p B) :
    IsPBasis k p (B.image (algebraMap L E)) :=
  hB.image_of_isSeparable

/-- The map `k L^p → k E^p`. -/
noncomputable def pSubringMap (k L E : Type*) [Field k] [Field L] [Field E] [Algebra k L]
    [Algebra k E] [Algebra L E] [IsScalarTower k L E] (p : ℕ) :
    pSubring (K := L) k p →+* pSubring (K := E) k p :=
  ((algebraMap L E).comp (pSubring (K := L) k p).subtype).codRestrict _
    fun x => algebraMap_mem_pSubring x.2

theorem coe_pSubringMap (x : pSubring (K := L) k p) :
    (pSubringMap k L E p x : E) = algebraMap L E x :=
  rfl

/-- The bijection of `B` with its image in `E`, and of the exponents. -/
theorem exists_equiv_pMonomial [DecidableEq E] (B : Finset L) :
    ∃ e : (B → Fin p) ≃ (B.image (algebraMap L E) → Fin p),
      ∀ α, pMonomial (B.image (algebraMap L E)) (e α) = algebraMap L E (pMonomial B α) := by
  let f : B → B.image (algebraMap L E) :=
    fun b => ⟨algebraMap L E b, Finset.mem_image_of_mem _ b.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun b c h => Subtype.ext ((algebraMap L E).injective (Subtype.ext_iff.mp h)), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨b, hb⟩, rfl⟩
  let eB := Equiv.ofBijective f hf
  refine ⟨eB.arrowCongr (Equiv.refl _), fun α => ?_⟩
  simp only [pMonomial, map_prod, map_pow]
  symm
  refine Fintype.prod_equiv eB _ _ fun b => ?_
  simp [Equiv.arrowCongr_apply, eB, f]

/-- The images of the `p`-monomials of `L` are linearly independent over `k E^p`. -/
theorem linearIndependent_pMonomial_algebraMap (hB : IsPBasis k p B) :
    LinearIndependent (pSubring (K := E) k p) fun α : B → Fin p =>
      algebraMap L E (pMonomial B α) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_pMonomial (E := E) (p := p) B
  have := (isPBasis_image (E := E) hB).1.comp e e.injective
  convert this using 1
  funext α
  exact (he α).symm

/-- The images of the `p`-monomials of `L` span `E` over `k E^p`. -/
theorem span_pMonomial_algebraMap (hB : IsPBasis k p B) :
    ⊤ ≤ Submodule.span (pSubring (K := E) k p)
      (Set.range fun α : B → Fin p => algebraMap L E (pMonomial B α)) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_pMonomial (E := E) (p := p) B
  have hrange : (Set.range fun α : B → Fin p => algebraMap L E (pMonomial B α)) =
      Set.range (pMonomial (p := p) (B.image (algebraMap L E))) := by
    rw [← e.surjective.range_comp]
    congr 1
    funext α
    exact (he α).symm
  rw [hrange]
  exact (isPBasis_image (E := E) hB).2

/-- The basis of `E` over `k E^p` of the images of the `p`-monomials of `L`. -/
noncomputable def monBasisExt (hB : IsPBasis k p B) :
    Module.Basis (B → Fin p) (pSubring (K := E) k p) E :=
  Module.Basis.mk (linearIndependent_pMonomial_algebraMap hB) (span_pMonomial_algebraMap hB)

theorem monBasisExt_apply (hB : IsPBasis k p B) (α : B → Fin p) :
    monBasisExt (E := E) hB α = algebraMap L E (pMonomial B α) :=
  Module.Basis.mk_apply _ _ _

/-- **Theorem 11.44.4, part 1, the direct sum** (Volume 9 of the handbook). The coordinates of
`x ∈ L` in the basis of `E` over `k E^p` are the images of its coordinates in the basis of `L`
over `k L^p`. So `E = ⊕_α E^p u^α` and `L = ⊕_α L^p u^α` for the same monomials `u^α`. -/
theorem monBasisExt_repr (hB : IsPBasis k p B) (x : L) (α : B → Fin p) :
    (monBasisExt (E := E) hB).repr (algebraMap L E x) α =
      pSubringMap k L E p ((monBasis hB).repr x α) := by
  have h : algebraMap L E x =
      ∑ β, pSubringMap k L E p ((monBasis hB).repr x β) • monBasisExt (E := E) hB β := by
    conv_lhs => rw [← (monBasis hB).sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [monBasisExt_apply, monBasis_apply, Subring.smul_def, Subring.smul_def, smul_eq_mul,
      smul_eq_mul, map_mul, coe_pSubringMap]
  rw [h, Module.Basis.repr_sum_self]

/-- The differentials of the images of a `p`-basis of `L` are linearly independent over `E`. -/
theorem linearIndependent_D_algebraMap (hB : IsPBasis k p B) :
    LinearIndependent E fun b : B => KaehlerDifferential.D k E (algebraMap L E b) := by
  classical
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  exact (linearIndependent_D_pBasis (isPBasis_image (E := E) hB)).comp
    (fun b : B => (⟨algebraMap L E b, Finset.mem_image_of_mem _ b.2⟩ :
      B.image (algebraMap L E)))
    fun b c h => Subtype.ext ((algebraMap L E).injective (Subtype.ext_iff.mp h))

/-- The differentials of the images of a `p`-basis of `L` span `Ω_{E/k}`. -/
theorem span_D_algebraMap (hB : IsPBasis k p B) :
    ⊤ ≤ Submodule.span E
      (Set.range fun b : B => KaehlerDifferential.D k E (algebraMap L E b)) := by
  classical
  have hrange : (Set.range fun b : B => KaehlerDifferential.D k E (algebraMap L E b)) =
      Set.range fun b : B.image (algebraMap L E) => KaehlerDifferential.D k E b := by
    ext ω
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨⟨algebraMap L E b, Finset.mem_image_of_mem _ b.2⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨⟨b, hb⟩, rfl⟩
  rw [hrange, span_D_pBasis (isPBasis_image (E := E) hB)]

/-- The basis `(db)_{b ∈ B}` of `Ω_{E/k}` for a finite `p`-basis `B` of `L`. -/
noncomputable def dBasisExt (hB : IsPBasis k p B) : Module.Basis B E Ω[E⁄k] :=
  Module.Basis.mk (linearIndependent_D_algebraMap hB) (span_D_algebraMap hB)

theorem dBasisExt_apply (hB : IsPBasis k p B) (b : B) :
    dBasisExt (E := E) hB b = KaehlerDifferential.D k E (algebraMap L E b) :=
  Module.Basis.mk_apply _ _ _

/-- The derivations `∂_b` of `E` map `L` into `L`: the coordinates of `dx` for `x ∈ L` in the
basis `(db)` of `Ω_{E/k}` are the images of its coordinates in `Ω_{L/k}`. -/
theorem dBasisExt_repr (hB : IsPBasis k p B) (x : L) (b : B) :
    (dBasisExt (E := E) hB).repr (KaehlerDifferential.D k E (algebraMap L E x)) b =
      algebraMap L E ((dBasis hB).repr (KaehlerDifferential.D k L x) b) := by
  have h : KaehlerDifferential.D k E (algebraMap L E x) =
      ∑ c, algebraMap L E ((dBasis hB).repr (KaehlerDifferential.D k L x) c) •
        dBasisExt (E := E) hB c := by
    conv_lhs => rw [← KaehlerDifferential.map_D k k L E x,
      ← (dBasis hB).sum_repr (KaehlerDifferential.D k L x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, dBasis_apply, KaehlerDifferential.map_D, dBasisExt_apply, algebraMap_smul]
  rw [h, Module.Basis.repr_sum_self]

/-- For `x ∈ L`, `dx = 0` in `Ω_{E/k}` if and only if `dx = 0` in `Ω_{L/k}`. -/
theorem D_algebraMap_eq_zero_iff (hB : IsPBasis k p B) (x : L) :
    KaehlerDifferential.D k E (algebraMap L E x) = 0 ↔ KaehlerDifferential.D k L x = 0 := by
  rw [(dBasisExt (E := E) hB).ext_elem_iff, (dBasis hB).ext_elem_iff]
  simp only [dBasisExt_repr, map_zero, Finsupp.coe_zero, Pi.zero_apply, map_eq_zero]

/-- **Theorem 11.44.4, part 1, `L ∩ E^p = L^p`** (Volume 9 of the handbook). Let `B` be a finite
`p`-basis of `L` over `k`, and let `E / L` be finite separable. Then `x ∈ L` lies in `k E^p` if and
only if `x ∈ k L^p`. -/
theorem algebraMap_mem_pSubring_iff (hB : IsPBasis k p B) (x : L) :
    algebraMap L E x ∈ pSubring (K := E) k p ↔ x ∈ pSubring (K := L) k p := by
  classical
  rw [← D_eq_zero_iff (isPBasis_image (E := E) hB), ← D_eq_zero_iff hB,
    D_algebraMap_eq_zero_iff hB]

/-- The space `Ω_L ⊆ Ω_{E/k}`: the `L`-span of the `dx` for `x ∈ L`. -/
def omegaImage (k L E : Type*) [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
    [Algebra L E] [IsScalarTower k L E] : Submodule L Ω[E⁄k] :=
  Submodule.span L (Set.range fun x : L => KaehlerDifferential.D k E (algebraMap L E x))

/-- A form lies in `Ω_L` if and only if its coordinates in the basis `(db)` lie in `L`. -/
theorem mem_omegaImage_iff (hB : IsPBasis k p B) (ω : Ω[E⁄k]) :
    ω ∈ omegaImage k L E ↔ ∃ c : B → L, ∀ b, (dBasisExt hB).repr ω b = algebraMap L E (c b) := by
  constructor
  · intro hω
    induction hω using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      exact ⟨fun b => (dBasis hB).repr (KaehlerDifferential.D k L x) b, dBasisExt_repr hB x⟩
    | zero => exact ⟨0, fun b => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨c, hc⟩ := hy
      obtain ⟨c', hc'⟩ := hz
      exact ⟨c + c', fun b => by simp [hc, hc']⟩
    | smul r y _ hy =>
      obtain ⟨c, hc⟩ := hy
      refine ⟨r • c, fun b => ?_⟩
      rw [← algebraMap_smul E r y, map_smul, Finsupp.smul_apply, hc, smul_eq_mul, Pi.smul_apply,
        smul_eq_mul, map_mul]
  · rintro ⟨c, hc⟩
    rw [← (dBasisExt hB).sum_repr ω]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [hc b, algebraMap_smul, dBasisExt_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

/-- The map `Φ` of `E` on the image of `L` is the image of the map `Φ` of `L`. -/
theorem phi_algebraMap (hB : IsPBasis k p B) (c : B → L) (b0 : B) (y : L) :
    phi (dBasisExt (E := E) hB) (algebraMap L E ∘ c) b0 (algebraMap L E y) =
      algebraMap L E ∘ phi (dBasis hB) c b0 y := by
  funext b
  simp only [phi_apply, Function.comp_apply, dBasisExt_repr, map_sub, map_mul]

/-- **The descent in the proof of Theorem 11.44.4, (c) implies (b)** (Volume 9 of the handbook).
Let `c : B → L`. If some `a ∈ E \ k E^p` has `Φ(a) = 0` for the map `Φ` of `E`, then some
`h ∈ L \ k L^p` has `Φ(h) = 0` for the map `Φ` of `L`. The map `Φ` is linear over `k E^p`, and
`E = ⊕_α E^p u^α` with the monomials `u^α` of `L`. A linear relation over `k E^p` between the
vectors `Φ(u^α)`, which have their coordinates in `k L^p`, gives a relation over `k L^p`. -/
theorem exists_phi_eq_zero (hB : IsPBasis k p B) {c : B → L} {b0 : B} {a : E}
    (ha : a ∉ pSubring (K := E) k p)
    (h0 : phi (dBasisExt (E := E) hB) (algebraMap L E ∘ c) b0 a = 0) :
    ∃ h : L, h ∉ pSubring (K := L) k p ∧ phi (dBasis hB) c b0 h = 0 := by
  classical
  set bL := monBasis hB
  set bE := monBasisExt (E := E) hB
  set TL := phi (dBasis hB) c b0
  set TE := phi (dBasisExt (E := E) hB) (algebraMap L E ∘ c) b0
  set ιF := pSubringMap k L E p
  letI : Algebra (pSubring (K := L) k p) (pSubring (K := E) k p) := ιF.toAlgebra
  haveI : FaithfulSMul (pSubring (K := L) k p) (pSubring (K := E) k p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr ιF.injective
  -- The coordinates of the vectors `Φ(u^α)` in `k L^p`.
  let V : (B → Fin p) → (B × (B → Fin p)) → pSubring (K := L) k p :=
    fun α i => bL.repr (TL (bL α) i.1) i.2
  have hV0 : V 0 = 0 := by
    funext i
    simp only [V, bL, monBasis_apply, pMonomial_zero, TL, phi_apply, Derivation.map_one_eq_zero,
      map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero, sub_self]
    rfl
  -- The coordinates of `a`.
  set f := bE.repr a
  have hfa : a = ∑ α, f α • bE α := (bE.sum_repr a).symm
  -- The relation over `k E^p`.
  have hrel : ∀ i : B × (B → Fin p), ∑ α, f α * ιF (V α i) = 0 := by
    intro i
    have h1 : bE.repr (TE a i.1) i.2 = 0 := by rw [h0]; simp
    rw [hfa, map_sum] at h1
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, map_sum, Finsupp.coe_finset_sum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    have h2 : TE (bE α) = algebraMap L E ∘ TL (bL α) := by
      rw [monBasisExt_apply, monBasis_apply]
      exact phi_algebraMap hB c b0 _
    rw [h2, Function.comp_apply, monBasisExt_repr]
  -- Some coordinate of `a` at a monomial other than `1` is not zero.
  have hf : ∃ α : {α : B → Fin p // α ≠ 0}, f α ≠ 0 := by
    by_contra! H
    apply ha
    rw [hfa, Finset.sum_eq_single (0 : B → Fin p)]
    · rw [monBasisExt_apply, pMonomial_zero, map_one, Subring.smul_def, smul_eq_mul, mul_one]
      exact (f 0).2
    · intro α _ hα
      rw [H ⟨α, hα⟩, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- The vectors `Φ(u^α)` for `α ≠ 0` are linearly dependent over `k E^p`.
  have hdepE : ¬ LinearIndependent (pSubring (K := E) k p)
      (fun α : {α : B → Fin p // α ≠ 0} =>
        algebraMap (pSubring (K := L) k p) (pSubring (K := E) k p) ∘ V α) := by
    rw [Fintype.not_linearIndependent_iff]
    refine ⟨fun α => f α, ?_, hf⟩
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
    have := hrel i
    rw [← Fintype.sum_subtype_add_sum_subtype (fun α : B → Fin p => α ≠ 0)] at this
    rw [← this, self_eq_add_right]
    refine Finset.sum_eq_zero fun α _ => ?_
    have hα : (α : B → Fin p) = 0 := not_not.mp α.2
    rw [hα, hV0]
    simp
  rw [linearIndependent_algebraMap_comp_iff, Fintype.not_linearIndependent_iff] at hdepE
  obtain ⟨r, hr, α0, hα0⟩ := hdepE
  -- The element `h = ∑ r_α u^α`.
  refine ⟨∑ α, r α • bL α, fun hh => hα0 ?_, ?_⟩
  · have := monBasis_repr_of_mem hB hh α0.2
    rw [map_sum] at this
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, Subtype.coe_inj, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this
  · funext b
    refine bL.ext_elem fun β => ?_
    have := congrFun hr (b, β)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.coe_finset_sum,
      Finsupp.smul_apply, smul_eq_mul, Pi.zero_apply, map_zero, Finsupp.coe_zero]
    exact this

/-- For `x, g ∈ L` with `dg ≠ 0`, the form `dx` lies on the line `E · dg` of `Ω_{E/k}` if and
only if it lies on the line `L · dg` of `Ω_{L/k}`. -/
theorem D_algebraMap_mem_span_iff (hB : IsPBasis k p B) (x g : L)
    (hg : KaehlerDifferential.D k L g ≠ 0) :
    KaehlerDifferential.D k E (algebraMap L E x) ∈ E ∙ KaehlerDifferential.D k E (algebraMap L E g) ↔
      KaehlerDifferential.D k L x ∈ L ∙ KaehlerDifferential.D k L g := by
  constructor
  · rintro ⟨e, he⟩
    have hcoord : ∀ b, e * algebraMap L E ((dBasis hB).repr (KaehlerDifferential.D k L g) b) =
        algebraMap L E ((dBasis hB).repr (KaehlerDifferential.D k L x) b) := by
      intro b
      have := congrArg (fun ω => (dBasisExt (E := E) hB).repr ω b) he
      simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, dBasisExt_repr] using this
    obtain ⟨b1, hb1⟩ : ∃ b1, (dBasis hB).repr (KaehlerDifferential.D k L g) b1 ≠ 0 := by
      by_contra! H
      exact hg ((dBasis hB).ext_elem fun b => by simp [H b])
    refine ⟨(dBasis hB).repr (KaehlerDifferential.D k L x) b1 /
      (dBasis hB).repr (KaehlerDifferential.D k L g) b1, (dBasis hB).ext_elem fun b => ?_⟩
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    apply (algebraMap L E).injective
    have hne : algebraMap L E ((dBasis hB).repr (KaehlerDifferential.D k L g) b1) ≠ 0 :=
      (map_ne_zero _).mpr hb1
    rw [map_mul, map_div₀, ← hcoord b1, ← hcoord b, mul_div_cancel_right₀ _ hne]
  · rintro ⟨l, hl⟩
    refine ⟨algebraMap L E l, ?_⟩
    rw [algebraMap_smul, ← KaehlerDifferential.map_D k k L E g, ← KaehlerDifferential.map_D k k L E x,
      ← map_smul, hl]

/-- **Theorem 11.44.4, part 2, (b) implies (c)** (Volume 9 of the handbook). If `g ∈ L` lies in
`k E^p(a) \ k E^p`, then `dg` is a nonzero form in `E · da ∩ Ω_L`. -/
theorem exists_mem_omegaImage_of_mem_adjoin (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) {g : L}
    (hg : algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a})
    (hg' : algebraMap L E g ∉ pSubring (K := E) k p) :
    ∃ ω : Ω[E⁄k], ω ≠ 0 ∧ ω ∈ E ∙ KaehlerDifferential.D k E a ∧ ω ∈ omegaImage k L E := by
  classical
  have hB' := isPBasis_image (E := E) hB
  exact ⟨KaehlerDifferential.D k E (algebraMap L E g), by rwa [Ne, D_eq_zero_iff hB'],
    (mem_adjoin_iff hB' ha _).mp hg, Submodule.subset_span ⟨g, rfl⟩⟩

/-- **Theorem 11.44.4, part 2, (c) implies (b)** (Volume 9 of the handbook). If `E · da ∩ Ω_L`
has a nonzero form, then some `g ∈ L` lies in `k E^p(a) \ k E^p`. -/
theorem exists_mem_adjoin_of_mem_omegaImage (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) {ω : Ω[E⁄k]} (hω0 : ω ≠ 0)
    (hωa : ω ∈ E ∙ KaehlerDifferential.D k E a) (hωL : ω ∈ omegaImage k L E) :
    ∃ g : L, algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
      algebraMap L E g ∉ pSubring (K := E) k p := by
  classical
  have hB' := isPBasis_image (E := E) hB
  obtain ⟨c, hc⟩ := (mem_omegaImage_iff hB ω).mp hωL
  have hωsum : ω = ∑ b, (algebraMap L E ∘ c) b • dBasisExt (E := E) hB b := by
    conv_lhs => rw [← (dBasisExt (E := E) hB).sum_repr ω]
    simp only [hc, Function.comp_apply]
  obtain ⟨b0, hb0⟩ : ∃ b0, c b0 ≠ 0 := by
    by_contra! H
    exact hω0 (by rw [hωsum]; simp [H])
  have hcb0 : (algebraMap L E ∘ c) b0 ≠ 0 := by simpa using hb0
  obtain ⟨e, he⟩ := Submodule.mem_span_singleton.mp hωa
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hω0 (by rw [← he, zero_smul])
  have hDa : KaehlerDifferential.D k E a ∈ E ∙ ω :=
    Submodule.mem_span_singleton.mpr ⟨e⁻¹, by rw [← he, smul_smul, inv_mul_cancel₀ he0, one_smul]⟩
  rw [hωsum, mem_span_singleton_iff_phi_eq_zero _ hcb0] at hDa
  obtain ⟨h, hh, hT⟩ := exists_phi_eq_zero hB ha hDa
  refine ⟨h, ?_, fun hmem => hh ((algebraMap_mem_pSubring_iff hB h).mp hmem)⟩
  rw [mem_adjoin_iff hB' ha]
  have h1 : KaehlerDifferential.D k E (algebraMap L E h) ∈ E ∙ ω := by
    rw [hωsum, mem_span_singleton_iff_phi_eq_zero _ hcb0, phi_algebraMap, hT]
    funext b
    simp
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hωa h1

/-- **Theorem 11.44.4, part 2, (b) if and only if (c)** (Volume 9 of the handbook), the pair
criterion. Let `B` be a finite `p`-basis of `L` over `k`, let `E / L` be finite separable, and let
`a ∈ E \ k E^p`. Then `k E^p(a) ∩ L ⊄ k E^p` if and only if `E · da ∩ Ω_L ≠ 0`. -/
theorem pair_criterion (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p) :
    (∃ g : L, algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
      algebraMap L E g ∉ pSubring (K := E) k p) ↔
      ∃ ω : Ω[E⁄k], ω ≠ 0 ∧ ω ∈ E ∙ KaehlerDifferential.D k E a ∧ ω ∈ omegaImage k L E := by
  constructor
  · rintro ⟨g, hg, hg'⟩
    exact exists_mem_omegaImage_of_mem_adjoin hB ha hg hg'
  · rintro ⟨ω, hω0, hωa, hωL⟩
    exact exists_mem_adjoin_of_mem_omegaImage hB ha hω0 hωa hωL

/-- **Theorem 11.44.4, part 2, (a) if and only if (b)** (Volume 9 of the handbook). Let `L` be the
field of fractions of a domain `A`, for example `A = k[x, t]`. Then some `f ∈ A` lies in
`k E^p(a) \ k E^p` if and only if some `g ∈ L` does. For `g = g₁ / g₂` take
`f = g₁ g₂ ^ (p - 1) = g g₂ ^ p`. -/
theorem exists_pair_iff (A : Type*) [CommRing A] [IsDomain A] [Algebra A L] [IsFractionRing A L]
    (a : E) :
    (∃ f : A, algebraMap L E (algebraMap A L f) ∈
        IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
        algebraMap L E (algebraMap A L f) ∉ pSubring (K := E) k p) ↔
      ∃ g : L, algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
        algebraMap L E g ∉ pSubring (K := E) k p := by
  constructor
  · rintro ⟨f, hf, hf'⟩
    exact ⟨_, hf, hf'⟩
  · rintro ⟨g, hg, hg'⟩
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective A g
    have hy0 : algebraMap A L y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    set Y := algebraMap L E (algebraMap A L y) with hYdef
    have hY0 : Y ≠ 0 := (map_ne_zero _).mpr hy0
    have hfx : algebraMap L E (algebraMap A L (x * y ^ (p - 1))) =
        algebraMap L E (algebraMap A L x / algebraMap A L y) * Y ^ p := by
      rw [map_mul, map_pow, map_mul, map_pow, map_div₀, ← hYdef]
      conv_rhs => rw [← Nat.sub_add_cancel hp.out.one_le, pow_succ]
      field_simp
    refine ⟨x * y ^ (p - 1), ?_, ?_⟩
    · rw [hfx]
      exact mul_mem hg (IntermediateField.algebraMap_mem _ ⟨Y ^ p, pow_mem_pSubring Y⟩)
    · rw [hfx]
      intro hmem
      apply hg'
      have := Subring.mul_mem _ hmem (pow_mem_pSubring (k := k) (Y⁻¹))
      rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ hY0, one_pow, mul_one] at this

/-- **Theorem 11.44.4, part 3, the field `E^p(a)`** (Volume 9 of the handbook). If `g ∈ L` lies in
`k E^p(a) \ k E^p`, then `k E^p(g) = k E^p(a)`. Both fields have the degree `p` over `k E^p`. -/
theorem adjoin_algebraMap_eq {a : E} (ha : a ∉ pSubring (K := E) k p) {g : L}
    (hg : algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a})
    (hg' : algebraMap L E g ∉ pSubring (K := E) k p) :
    IntermediateField.adjoin (pSubring (K := E) k p) {algebraMap L E g} =
      IntermediateField.adjoin (pSubring (K := E) k p) {a} := by
  haveI : FiniteDimensional (pSubring (K := E) k p)
      (IntermediateField.adjoin (pSubring (K := E) k p) {a}) :=
    Module.finite_of_finrank_pos (by rw [finrank_adjoin_simple ha]; exact hp.out.pos)
  exact IntermediateField.eq_of_le_of_finrank_eq (IntermediateField.adjoin_simple_le_iff.mpr hg)
    (by rw [finrank_adjoin_simple hg', finrank_adjoin_simple ha])

/-- **Theorem 11.44.4, part 3, the field `K''`** (Volume 9 of the handbook). If `g ∈ L` lies in
`k E^p(a) \ k E^p`, then `K'' = k E^p(a) ∩ L` is the field `k L^p(g)`: an element `x ∈ L` lies in
`k E^p(a)` if and only if `x ∈ k L^p(g)`. -/
theorem algebraMap_mem_adjoin_iff (hB : IsPBasis k p B) {a : E} (ha : a ∉ pSubring (K := E) k p)
    {g : L} (hg : algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a})
    (hg' : algebraMap L E g ∉ pSubring (K := E) k p) (x : L) :
    algebraMap L E x ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} ↔
      x ∈ IntermediateField.adjoin (pSubring (K := L) k p) {g} := by
  classical
  have hgL : g ∉ pSubring (K := L) k p := fun h => hg' ((algebraMap_mem_pSubring_iff hB g).mpr h)
  rw [← adjoin_algebraMap_eq ha hg hg', mem_adjoin_iff (isPBasis_image (E := E) hB) hg',
    mem_adjoin_iff hB hgL]
  exact D_algebraMap_mem_span_iff hB x g (by rwa [Ne, D_eq_zero_iff hB])

/-- **Theorem 11.44.4, part 3, the degree and the base change** (Volume 9 of the handbook). If
`g ∈ L` lies in `k E^p(a) \ k E^p`, then `[k L^p(g) : k L^p] = p`, and `k E^p(a)` is generated over
`k E^p` by `K'' = k L^p(g)`. -/
theorem finrank_adjoin_eq_and_adjoin_eq (hB : IsPBasis k p B) {a : E}
    (ha : a ∉ pSubring (K := E) k p) {g : L}
    (hg : algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a})
    (hg' : algebraMap L E g ∉ pSubring (K := E) k p) :
    finrank (pSubring (K := L) k p) (IntermediateField.adjoin (pSubring (K := L) k p) {g}) = p ∧
      IntermediateField.adjoin (pSubring (K := E) k p) {a} =
        IntermediateField.adjoin (pSubring (K := E) k p)
          (algebraMap L E '' (IntermediateField.adjoin (pSubring (K := L) k p) {g} : Set L)) := by
  have hgL : g ∉ pSubring (K := L) k p := fun h => hg' ((algebraMap_mem_pSubring_iff hB g).mpr h)
  refine ⟨finrank_adjoin_simple hgL, le_antisymm ?_ ?_⟩
  · rw [← adjoin_algebraMap_eq ha hg hg', IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin _ _
      ⟨g, IntermediateField.mem_adjoin_simple_self _ g, rfl⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact (algebraMap_mem_adjoin_iff hB ha hg hg' x).mpr hx

/-- **Corollary 11.44.7, the field part** (Volume 9 of the handbook). If `L → E` is onto, as for
`E = k(x, t)`, then for each `a ∈ E \ k E^p` the conditions of the pair criterion hold: `a` itself
comes from `L`, and `da ∈ E · da ∩ Ω_L` is not zero. -/
theorem pair_of_surjective (hB : IsPBasis k p B) (hι : Function.Surjective (algebraMap L E)) {a : E}
    (ha : a ∉ pSubring (K := E) k p) :
    (∃ g : L, algebraMap L E g ∈ IntermediateField.adjoin (pSubring (K := E) k p) {a} ∧
      algebraMap L E g ∉ pSubring (K := E) k p) ∧
      ∃ ω : Ω[E⁄k], ω ≠ 0 ∧ ω ∈ E ∙ KaehlerDifferential.D k E a ∧ ω ∈ omegaImage k L E := by
  obtain ⟨g, rfl⟩ := hι a
  have h : ∃ g' : L, algebraMap L E g' ∈ IntermediateField.adjoin (pSubring (K := E) k p)
      {algebraMap L E g} ∧ algebraMap L E g' ∉ pSubring (K := E) k p :=
    ⟨g, IntermediateField.mem_adjoin_simple_self _ _, ha⟩
  exact ⟨h, (pair_criterion hB ha).mp h⟩

end Pair

end T7PairCriterion

end Singularity
