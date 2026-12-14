/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.DegreeCount

/-!
# `p`-bases over a perfect ground field

This file proves Proposition 3.2.5 of Volume 10 of the handbook. Let `k` be a perfect field of characteristic `p`. Then `k` is F-finite with empty `p`-basis (`Singularity.isPBasis_empty_iff`). If `L / k` is finitely generated, a finite subset of `L` is a `p`-basis of `L` if and only if it is a separating transcendence basis of `L / k`. In particular `pdeg L = trdeg_k L`.

## Main results

* `Singularity.pSubring_eq_pSubring_bot_of_perfectField`, `Singularity.isPBasis_bot_iff_of_perfectField`: over a perfect field `k`, the ring `k L^p` is `L^p`, so a `p`-basis of `L` over `k` is the same as a `p`-basis of `L`.
* `Singularity.isPBasis_of_algebraicIndependent_of_isSeparable`: a separating transcendence basis is a `p`-basis.
* `Singularity.exists_isPBasis_card_eq_trdeg`: `L` has a finite `p`-basis with `trdeg_k L` elements.
* `Singularity.isTranscendenceBasis_of_isPBasis`, `Singularity.isSeparable_of_isPBasis`: a `p`-basis is a separating transcendence basis.
* `Singularity.isPBasis_iff_isTranscendenceBasis_and_isSeparable`: Proposition 3.2.5.
* `Singularity.pDegree_eq_trdeg_of_perfectField`: `pdeg L = trdeg_k L`.

## The proof

A separating transcendence basis is a `p`-basis by Volume 1, Proposition 6.2.5 (`Singularity.Algebra.isPBasis_of_algebraicIndependent`).

The converse follows the book. Let `B` be a `p`-basis of `L` with `d` elements, and let `E = k(B)`. The field `E` has a separating transcendence basis `T`, which is a `p`-basis of `E`, so `E ⊆ L^p[T]`. Hence `L = L^p[B] ⊆ L^p[E] ⊆ L^p[T]`, and the `p^|T|` monomials in `T` span `L` over `L^p`. Since `[L : L^p] = p^d`, this gives `d ≤ |T| = trdeg_k E ≤ d`. So `B` is a transcendence basis of `E`, hence algebraically independent, and since `d = trdeg_k L` it is a transcendence basis of `L`.

Let `E_s` be the separable closure of `E` in `L`. The extension `L / E_s` is purely inseparable, and `L / k` is finitely generated, so `L^{p^N} ⊆ E_s` for some `N`. If `L^{p^{m+1}} ⊆ E_s`, then `L^{p^m} ⊆ E_s`: the elements `y` with `y^{p^m} ∈ E_s` form a subring that contains `L^p` and `B`, and `L = L^p[B]`. Going down from `N` to `0` gives `L = E_s`, so `L / E` is separable.
-/

open Module Singularity.Algebra

namespace Singularity

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {p : ℕ}

/-- Over a perfect field `k`, the ring `k L^p` is the ring `L^p` of the `p`-th powers (Proposition 3.2.5, proof). -/
theorem pSubring_eq_pSubring_bot_of_perfectField [hp : Fact p.Prime] [PerfectField k] [CharP L p] :
    pSubring (K := L) k p = pSubring (⊥ : Subfield L) p := by
  have : CharP k p := (Algebra.charP_iff k L p).mpr inferInstance
  have : ExpChar k p := .prime hp.out
  rw [pSubring_eq_frobenius_range, pSubring_bot]

/-- Over a perfect field `k`, a finite subset of `L` is a `p`-basis of `L` if and only if it is a `p`-basis of `L` over `k` (Proposition 3.2.5, proof). -/
theorem isPBasis_bot_iff_of_perfectField [Fact p.Prime] [PerfectField k] [CharP L p]
    (B : Finset L) : IsPBasis (⊥ : Subfield L) p B ↔ IsPBasis k p B := by
  have key : ∀ S T : Subring L, S = T →
      (LinearIndependent S (pMonomial (p := p) B) ∧
          ⊤ ≤ Submodule.span S (Set.range (pMonomial (p := p) B)) ↔
        LinearIndependent T (pMonomial (p := p) B) ∧
          ⊤ ≤ Submodule.span T (Set.range (pMonomial (p := p) B))) := by
    rintro S T rfl
    rfl
  exact key _ _ (pSubring_eq_pSubring_bot_of_perfectField (k := k)).symm

/-- A finite `p`-basis `B` of `L` gives `L = L^p[B]`. -/
theorem adjoin_eq_top_of_isPBasis [Fact p.Prime] {B : Finset L}
    (hB : IsPBasis (⊥ : Subfield L) p B) :
    Algebra.adjoin (pSubring (K := L) (⊥ : Subfield L) p) (B : Set L) = ⊤ := by
  have h := hB.2
  rw [span_pMonomial_eq] at h
  exact eq_top_iff.mpr fun x _ => h Submodule.mem_top

/-- Proposition 3.2.5 of Volume 10 of the handbook, the first direction. Let `k` be a perfect field, and let `B` be a finite subset of `L` that is algebraically independent over `k` and such that `L` is separable algebraic over `k(B)`. Then `B` is a `p`-basis of `L`. -/
theorem isPBasis_of_algebraicIndependent_of_isSeparable [Fact p.Prime] [PerfectField k]
    [CharP L p] {B : Finset L} (hB : AlgebraicIndependent k ((↑) : B → L))
    [Algebra.IsSeparable (IntermediateField.adjoin k (B : Set L)) L] :
    IsPBasis (⊥ : Subfield L) p B := by
  classical
  have key : ∀ S T : Set L, S = T → Algebra.IsSeparable (IntermediateField.adjoin k S) L →
      Algebra.IsSeparable (IntermediateField.adjoin k T) L := by
    rintro S T rfl h
    exact h
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : B → L))) L :=
    key (B : Set L) _ (by ext x; simp) inferInstance
  have h := isPBasis_of_algebraicIndependent (p := p) hB
  rw [Finset.univ_eq_attach, Finset.attach_image_val] at h
  exact (isPBasis_bot_iff_of_perfectField B).mpr h

/-- Proposition 3.2.5 of Volume 10 of the handbook, existence. Let `k` be a perfect field and let `L / k` be finitely generated. Then `L` has a finite `p`-basis with `trdeg_k L` elements: a separating transcendence basis, which exists by the theorem of Mathlib that finitely generated extensions of a perfect field are separably generated. -/
theorem exists_isPBasis_card_eq_trdeg [Fact p.Prime] [PerfectField k] [CharP L p]
    [Algebra.EssFiniteType k L] :
    ∃ B : Finset L, IsPBasis (⊥ : Subfield L) p B ∧ Algebra.trdeg k L = B.card := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  exact ⟨s, isPBasis_of_algebraicIndependent_of_isSeparable hs.1,
    by rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_coe_finset]⟩

/-- Proposition 3.2.5 of Volume 10 of the handbook, the converse, first half. Let `k` be a perfect field and let `L / k` be finitely generated. Then a finite `p`-basis `B` of `L` is a transcendence basis of `L / k`. The proof compares `[L : L^p] = p^|B|` with a separating transcendence basis of `k(B)`. -/
theorem isTranscendenceBasis_of_isPBasis [hp : Fact p.Prime] [PerfectField k] [CharP L p]
    [Algebra.EssFiniteType k L] {B : Finset L} (hB : IsPBasis (⊥ : Subfield L) p B) :
    IsTranscendenceBasis k ((↑) : B → L) := by
  classical
  have : CharP k p := (Algebra.charP_iff k L p).mpr inferInstance
  have : ExpChar k p := .prime hp.out
  set R := pSubring (K := L) (⊥ : Subfield L) p
  set E := IntermediateField.adjoin k (B : Set L)
  have : CharP E p := (Algebra.charP_iff k E p).mp inferInstance
  have : Algebra.EssFiniteType k E :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_finset B)
  obtain ⟨T, hT, hTdeg⟩ := exists_isPBasis_card_eq_trdeg (k := k) (L := E) (p := p)
  set T' : Finset L := T.image ((↑) : E → L)
  set A := Algebra.adjoin R (T' : Set L)
  -- `E ⊆ L^p[T]`, since `E = E^p[T]`
  have hEA : ∀ y : E, (y : L) ∈ A := by
    intro y
    have hy : y ∈ Submodule.span (pSubring (K := E) (⊥ : Subfield E) p)
        (Set.range (pMonomial (p := p) T)) :=
      hT.2 Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      change E.val (∏ b : T, (b : E) ^ (α b : ℕ)) ∈ A
      rw [map_prod]
      refine prod_mem fun b _ => ?_
      rw [map_pow]
      exact pow_mem (Algebra.subset_adjoin
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem ((↑) : E → L) b.2))) _
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul r x _ hx =>
      have hr : ((r : E) : L) ∈ A := by
        have h1 : (r : E) ∈ (frobenius E p).range := by
          rw [← pSubring_bot]
          exact r.2
        obtain ⟨z, hz⟩ := h1
        have hz' : ((r : E) : L) = (z : L) ^ p := by
          rw [← hz, frobenius_def]
          rfl
        rw [hz']
        exact Subalgebra.algebraMap_mem A (⟨(z : L) ^ p, pow_mem_pSubring (z : L)⟩ : R)
      show ((r : E) : L) * (x : L) ∈ A
      exact mul_mem hr hx
  -- so `L = L^p[B] ⊆ L^p[T]`
  have hA : A = ⊤ := by
    have h : Algebra.adjoin R (B : Set L) ≤ A :=
      Algebra.adjoin_le fun b hb => hEA ⟨b, IntermediateField.subset_adjoin k _ hb⟩
    rw [adjoin_eq_top_of_isPBasis hB] at h
    exact top_le_iff.mp h
  -- the count `p^|B| = [L : L^p] ≤ p^|T|`
  have hle : p ^ B.card ≤ p ^ T.card := by
    rw [← finrank_pSubring_eq hB]
    have h1 : finrank R (Submodule.span R (Set.range (pMonomial (p := p) T'))) ≤
        Fintype.card (T' → Fin p) := finrank_range_le_card (R := R) _
    have hA' : Algebra.adjoin (pSubring (K := L) (⊥ : Subfield L) p) (T' : Set L) = ⊤ := hA
    rw [span_pMonomial_eq, hA', Algebra.top_toSubmodule, finrank_top, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe] at h1
    exact h1.trans (Nat.pow_le_pow_right hp.out.pos Finset.card_image_le)
  have hcard : B.card ≤ T.card := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle
  -- `B` is a transcendence basis of `E`
  let b : B → E := fun x => ⟨x, IntermediateField.subset_adjoin k _ x.2⟩
  have hbtop : IntermediateField.adjoin k (Set.range b) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact a.2
    · intro hx
      exact ⟨b ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range b)) E := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨fun x => by
      have hx : x ∈ IntermediateField.adjoin k (Set.range b) := hbtop ▸ IntermediateField.mem_top
      exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range b))⟩
  have hbE : IsTranscendenceBasis k b :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k b (by
      rw [hTdeg, Cardinal.mk_coe_finset]
      exact_mod_cast hcard)
  -- so `B` is algebraically independent in `L`, with `trdeg_k L` elements
  have hind : AlgebraicIndependent k ((↑) : B → L) := hbE.1.map' (f := E.val) E.val.injective
  obtain ⟨S, hS, hScard⟩ := exists_isPBasis_card_eq_trdeg (k := k) (L := L) (p := p)
  have hBS : B.card = S.card := IsPBasis.card_eq hp.out.two_le hB hS
  exact hind.isTranscendenceBasis_of_trdeg_le (by rw [hScard]; exact Cardinal.natCast_lt_aleph0)
    (by rw [hScard, Cardinal.mk_coe_finset, hBS])

/-- Proposition 3.2.5 of Volume 10 of the handbook, the converse, second half. Let `k` be a perfect field and let `L / k` be finitely generated. If `B` is a finite `p`-basis of `L`, then `L` is separable algebraic over `k(B)`. The proof shows `L^{p^m} ⊆ E_s` for the separable closure `E_s` of `k(B)` in `L`, going down from a large `m` to `m = 0`. -/
theorem isSeparable_of_isPBasis [hp : Fact p.Prime] [PerfectField k] [CharP L p]
    [Algebra.EssFiniteType k L] {B : Finset L} (hB : IsPBasis (⊥ : Subfield L) p B) :
    Algebra.IsSeparable (IntermediateField.adjoin k (B : Set L)) L := by
  classical
  set R := pSubring (K := L) (⊥ : Subfield L) p
  set E := IntermediateField.adjoin k (B : Set L)
  have : Algebra.IsAlgebraic E L := by
    have key : ∀ S T : Set L, S = T → Algebra.IsAlgebraic (IntermediateField.adjoin k S) L →
        Algebra.IsAlgebraic (IntermediateField.adjoin k T) L := by
      rintro S T rfl h
      exact h
    exact key _ _ (by ext x; simp) (isTranscendenceBasis_of_isPBasis (k := k) hB).isAlgebraic_field
  set K := separableClosure E L
  have : ExpChar L p := .prime hp.out
  have : CharP K p := (Algebra.charP_iff K L p).mpr inferInstance
  have : ExpChar K p := .prime hp.out
  -- each element of `E` lies in `K`
  have hEK : ∀ x ∈ E, x ∈ K := fun x hx => K.algebraMap_mem (⟨x, hx⟩ : E)
  -- the step from `m + 1` to `m`
  have hstep : ∀ m : ℕ, (∀ y : L, y ^ p ^ (m + 1) ∈ K) → ∀ y : L, y ^ p ^ m ∈ K := by
    intro m hm y
    let G : Subring L := K.toSubalgebra.toSubring.comap (iterateFrobenius L p m)
    have hG : ∀ x : L, x ^ p ^ m ∈ K → x ∈ G := fun x hx => by
      rw [Subring.mem_comap, iterateFrobenius_def]
      exact hx
    suffices hyG : y ∈ G by
      rw [Subring.mem_comap, iterateFrobenius_def] at hyG
      exact hyG
    have hy : y ∈ Algebra.adjoin R (B : Set L) := by
      rw [adjoin_eq_top_of_isPBasis hB]
      exact Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hG x (hEK _ (pow_mem (IntermediateField.subset_adjoin k _ hx) _))
    | algebraMap r =>
      refine hG _ ?_
      have hr : algebraMap R L r ∈ (frobenius L p).range := by
        rw [← pSubring_bot]
        exact r.2
      obtain ⟨z, hz⟩ := hr
      rw [← hz, frobenius_def, ← pow_mul, ← pow_succ']
      exact hm z
    | add x y _ _ hx hy => exact G.add_mem hx hy
    | mul x y _ _ hx hy => exact G.mul_mem hx hy
  -- a large `m` works, by the generators of `L / k`
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k L
  have hpow : ∀ z : L, ∃ n : ℕ, z ^ p ^ n ∈ K := fun z => by
    obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem (F := K) (q := p) z
    exact ⟨n, hc ▸ c.2⟩
  choose n hn using hpow
  have hN : ∀ y : L, y ^ p ^ (0 + s.sup n) ∈ K := by
    let Fs : Subfield L := K.toSubfield.comap (iterateFrobenius L p (s.sup n))
    have hle : (IntermediateField.adjoin k (s : Set L)).toSubfield ≤ Fs := by
      refine IntermediateField.adjoin_le_subfield (F := k) (S := (s : Set L)) (K := Fs) ?_ ?_
      · rintro _ ⟨c, rfl⟩
        change algebraMap k L c ^ p ^ s.sup n ∈ K
        rw [← map_pow]
        exact hEK _ (E.algebraMap_mem _)
      · intro z hz
        change z ^ p ^ s.sup n ∈ K
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) hz)
        rw [hj, pow_add, pow_mul]
        exact pow_mem (hn z) _
    intro y
    have hy : y ∈ IntermediateField.adjoin k (s : Set L) := hs ▸ IntermediateField.mem_top
    have := hle hy
    rw [Subfield.mem_comap, iterateFrobenius_def] at this
    rwa [zero_add]
  -- going down to `m = 0`
  have hdown : ∀ j m : ℕ, (∀ y : L, y ^ p ^ (m + j) ∈ K) → ∀ y : L, y ^ p ^ m ∈ K := by
    intro j
    induction j with
    | zero => exact fun m h => h
    | succ j ih =>
      intro m h
      exact hstep m (ih (m + 1) fun y => by rw [Nat.add_right_comm]; exact h y)
  have hall : ∀ y : L, y ∈ K := fun y => by
    simpa using hdown (s.sup n) 0 hN y
  exact (separableClosure.eq_top_iff E L).mp (eq_top_iff.mpr fun y _ => hall y)

/-- **Proposition 3.2.5 of Volume 10 of the handbook.** Let `k` be a perfect field of characteristic `p` and let `L / k` be finitely generated. A finite subset `B` of `L` is a `p`-basis of `L` if and only if it is a separating transcendence basis of `L / k`: a transcendence basis such that `L` is separable algebraic over `k(B)`. -/
theorem isPBasis_iff_isTranscendenceBasis_and_isSeparable [Fact p.Prime] [PerfectField k]
    [CharP L p] [Algebra.EssFiniteType k L] (B : Finset L) :
    IsPBasis (⊥ : Subfield L) p B ↔ IsTranscendenceBasis k ((↑) : B → L) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (B : Set L)) L :=
  ⟨fun hB => ⟨isTranscendenceBasis_of_isPBasis hB, isSeparable_of_isPBasis hB⟩,
    fun ⟨hT, _⟩ => isPBasis_of_algebraicIndependent_of_isSeparable hT.1⟩

/-- Proposition 3.2.5 of Volume 10 of the handbook, last claim. Let `k` be a perfect field of characteristic `p` and let `L / k` be finitely generated. Then `pdeg L = trdeg_k L`. -/
theorem pDegree_eq_trdeg_of_perfectField [hp : Fact p.Prime] [PerfectField k] [CharP L p]
    [Algebra.EssFiniteType k L] : pDegree L p = (Algebra.trdeg k L).toNat := by
  obtain ⟨B, hB, hcard⟩ := exists_isPBasis_card_eq_trdeg (k := k) (L := L) (p := p)
  rw [IsPBasis.pDegree_eq hB, hcard, Cardinal.toNat_natCast]

end Singularity
