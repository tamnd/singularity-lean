/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BoundaryLaw
import Singularity.Charts.Proof.StableBase

/-!
# Signed words act on the hull

This file is the third part of the stable base of Lemma AB for Statement C (Volume 10, Section 21.3, #1435). It proves that the signed words act on the hulls by automorphisms. At a Gauss family `α`, every signed word maps the hull `E(α)^{perf, h}` of a stable base `E` onto itself, and also its relative algebraic closure `Ẽ(α)` in `Ω`. Every letter maps the hull `K(a)(α)^{perf, h}` onto itself, and a signed word there depends only on the indices of its letters. The stable base does not shrink when generators are dropped.

## Main definitions and results

* `Charts.IsStableBase.image_hensPerf_eq`: a signed word maps the hull of a stable base onto itself.
* `Charts.tildeBase`, `Charts.IsStableBase.image_tildeBase_eq`: the same for the relative algebraic closure of the hull.
* `Charts.IsStableBase.comp`, `Charts.flatBase_le_flatBase_comp`: a stable base for a family of generators is one for each subfamily.
* `Charts.wordOf`: the signed word with letters `φ_i` and signs `s_i`.
* `Charts.IsLetterAt.image_hensPerf_eq`: a letter maps the hull `K(a)(α)^{perf, h}` onto itself.
* `Charts.wordOf_eqOn`: on that hull, a signed word depends only on the indices of its letters.

## The choices

The letter `φ` at the index `(i, l)` agrees on `K` with `j ∘ g`, where `g` is the generator `l` and `j` is an isometric automorphism that is the identity on `K` and sends `a` to `α_i`. The proof that `φ` maps the hull onto itself uses that `g` is isometric, which holds for every allowed automorphism in Statement C (`hGiso`), and that `g` maps `K(a)^h` onto itself. It does not use that `α` is a Gauss tuple. The lemmas that take `p`-th roots ask that `κ` is perfect of characteristic `p`, as in `Singularity/Charts/Proof/StableBaseHull.lean`.
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {N q M : ℕ} {K F : IntermediateField k (HahnSeries ℝ κ)} {a : Fin N → HahnSeries ℝ κ}
  {gen : Fin q → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-! ### Words on the hull of a stable base -/

/-- A signed word at a Gauss family maps the hull of a stable base onto itself, when `κ` is perfect of characteristic `p`: it and its inverse are signed words, and each maps the hull into itself. -/
theorem IsStableBase.image_hensPerf_eq (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing κ p]
    {E : IntermediateField k Ω} (hE : IsStableBase K F a gen E) {α : Fin M → Fin N → Ω}
    (hα : IsGaussTuple (adjoinTuple K a) (flatTuple α) (fun _ => 1)) {w : RingAut Ω}
    (hw : w ∈ wordGroup K a gen α) :
    w '' (hensPerf E (flatTuple α) : Set Ω) = hensPerf E (flatTuple α) := by
  have key : ∀ w ∈ wordGroup K a gen α, ∀ x ∈ hensPerf E (flatTuple α),
      w x ∈ hensPerf E (flatTuple α) := fun w hw => by
    obtain ⟨h1, h2, -, h4⟩ := wordGroup_spec hw
    exact image_hensPerf_subset p h1 h2 (fun x => h4 x.1 x.2) (hE.2 M α hα w hw)
  refine (Set.image_subset_iff.2 (key w hw)).antisymm fun x hx =>
    ⟨w⁻¹ x, key _ (inv_mem hw) x hx, w.apply_symm_apply x⟩

/-- The relative algebraic closure `Ẽ(α)` of the hull of `E` at `α` in `Ω`. -/
noncomputable def tildeBase (E : IntermediateField k Ω) {ι : Type*} (α : ι → Ω) :
    IntermediateField k Ω :=
  (algebraicClosure (hensPerf E α) Ω).restrictScalars k

theorem mem_tildeBase {E : IntermediateField k Ω} {ι : Type*} {α : ι → Ω} {x : Ω} :
    x ∈ tildeBase E α ↔ IsIntegral (hensPerf E α) x := by
  rw [tildeBase, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff,
    isAlgebraic_iff_isIntegral]

/-- An element integral over `F` is mapped by a ring automorphism `g` of `Ω` with `g(F) ⊆ F'` to an element integral over `F'`. -/
theorem isIntegral_image_of_image_subset {F F' : IntermediateField k Ω} (g : Ω ≃+* Ω)
    (hgF : g '' (F : Set Ω) ⊆ F') {f : Ω} (hf : IsIntegral F f) : IsIntegral F' (g f) := by
  let φ : F →+* F' :=
    ((g : Ω →+* Ω).comp (algebraMap F Ω)).codRestrict F' fun x => hgF ⟨x, x.2, rfl⟩
  have hφ : (algebraMap F' Ω).comp φ = (g : Ω →+* Ω).comp (algebraMap F Ω) :=
    RingHom.ext fun _ => rfl
  obtain ⟨P, hPm, hP⟩ := hf
  refine ⟨P.map φ, hPm.map φ, ?_⟩
  rw [Polynomial.eval₂_map, hφ]
  have h := Polynomial.hom_eval₂ P (algebraMap F Ω) (g : Ω →+* Ω) f
  rw [hP, map_zero] at h
  exact h.symm

/-- A signed word at a Gauss family maps `Ẽ(α)` onto itself for a stable base `E`, when `κ` is perfect of characteristic `p`. -/
theorem IsStableBase.image_tildeBase_eq (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing κ p]
    {E : IntermediateField k Ω} (hE : IsStableBase K F a gen E) {α : Fin M → Fin N → Ω}
    (hα : IsGaussTuple (adjoinTuple K a) (flatTuple α) (fun _ => 1)) {w : RingAut Ω}
    (hw : w ∈ wordGroup K a gen α) :
    w '' (tildeBase E (flatTuple α) : Set Ω) = tildeBase E (flatTuple α) := by
  have key : ∀ w ∈ wordGroup K a gen α, ∀ x ∈ tildeBase E (flatTuple α),
      w x ∈ tildeBase E (flatTuple α) := fun w hw x hx => mem_tildeBase.2
    (isIntegral_image_of_image_subset w (hE.image_hensPerf_eq p hα hw).subset (mem_tildeBase.1 hx))
  refine (Set.image_subset_iff.2 (key w hw)).antisymm fun x hx =>
    ⟨w⁻¹ x, key _ (inv_mem hw) x hx, w.apply_symm_apply x⟩

/-! ### Fewer generators -/

/-- The signed words in a subfamily of the generators are signed words in the family. -/
theorem wordGroup_comp_le {q' : ℕ} (ι : Fin q' → Fin q) (α : Fin M → Fin N → Ω) :
    wordGroup K a (gen ∘ ι) α ≤ wordGroup K a gen α :=
  Subgroup.closure_mono fun _ ⟨il, h⟩ => ⟨(il.1, ι il.2), h⟩

/-- A stable base for a family of generators is a stable base for each subfamily. -/
theorem IsStableBase.comp {q' : ℕ} (ι : Fin q' → Fin q) {E : IntermediateField k Ω}
    (h : IsStableBase K F a gen E) : IsStableBase K F a (gen ∘ ι) E :=
  ⟨h.1, fun M α hα w hw => h.2 M α hα w (wordGroup_comp_le ι α hw)⟩

/-- The stable base does not shrink when generators are dropped. -/
theorem flatBase_le_flatBase_comp {q' : ℕ} (ι : Fin q' → Fin q) :
    flatBase K F a gen ≤ flatBase K F a (gen ∘ ι) :=
  le_flatBase (isStableBase_flatBase.comp ι)

/-! ### Letters on the hull of `K(a)` -/

/-- The signed word `φ_0^{±1} ⋯ φ_{m-1}^{±1}`, with `φ_i` when `s_i` is true and `φ_i⁻¹` when it is false. -/
noncomputable def wordOf {m : ℕ} (φ : Fin m → RingAut Ω) (s : Fin m → Bool) : RingAut Ω :=
  (List.ofFn fun i => if s i then φ i else (φ i)⁻¹).prod

/-- A signed word in letters at `α` lies in the word group at `α`. -/
theorem wordOf_mem_wordGroup {m : ℕ} {α : Fin M → Fin N → Ω} {φ : Fin m → RingAut Ω}
    (hφ : ∀ i, φ i ∈ letterSet K a gen α) (s : Fin m → Bool) : wordOf φ s ∈ wordGroup K a gen α :=
  list_prod_mem fun _ hu => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
    split_ifs
    exacts [Subgroup.subset_closure (hφ i), inv_mem (Subgroup.subset_closure (hφ i))]

/-- Two ring automorphisms of `Ω` that fix `k` and agree on `E` and on each `α i` agree on `E(α)`. -/
theorem eqOn_adjoinTuple {E : IntermediateField k Ω} {ι : Type*} {α : ι → Ω} {w w' : Ω ≃+* Ω}
    (hk : FixesGround k w) (hk' : FixesGround k w') (hE : ∀ e ∈ E, w e = w' e)
    (hα : ∀ i, w (α i) = w' (α i)) : ∀ x ∈ adjoinTuple E α, w x = w' x := by
  let T : IntermediateField k Ω :=
    (RingHom.eqLocusField (w : Ω →+* Ω) (w' : Ω →+* Ω)).toIntermediateField fun c =>
      (hk c).trans (hk' c).symm
  have hT : adjoinTuple E α ≤ T :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun e he => hE e he)
      (Set.range_subset_iff.2 hα))
  exact fun x hx => hT hx

/-- The facts about a letter `φ` at the index `(i, l)` that the proofs below use: with `j` the automorphism of `Moves`, `φ = j ∘ g` on `K` for the generator `g = gen l`, which fixes `k`, and `j ∘ g` maps `K(a)` and `K(a)^h` into the hull `K(a)(α)^{perf, h}`. -/
theorem IsLetterAt.exists_factor {α : Fin M → Fin N → Ω} {il : Fin M × Fin q}
    {φ : RingAut Ω} (hφ : IsLetterAt K a gen α il φ) :
    ∃ j : Ω ≃+* Ω, IsIsometric j ∧ FixesGround k j ∧ (∀ f ∈ K, j f = f) ∧
      (∀ n, j (a n) = α il.1 n) ∧ (∀ f ∈ K, φ f = j (gen il.2 f)) ∧
      FixesGround k (gen il.2) ∧ ∀ x ∈ henselization (adjoinTuple K a),
        j x ∈ hensPerf (adjoinTuple K a) (flatTuple α) := by
  obtain ⟨-, hk, -, -, j, hj, hjK, hja, hφK⟩ := hφ
  have hKL : K ≤ adjoinTuple K a := fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  have hjk : FixesGround k j := fun c => hjK _ (K.algebraMap_mem c)
  have hjL : ∀ x ∈ adjoinTuple K a, j x ∈ hensPerf (adjoinTuple K a) (flatTuple α) :=
    apply_mem_of_mem_adjoinTuple hjk (fun e he => (hjK e he).symm ▸ le_hensPerf _ _ (hKL he))
      fun n => (hja n).symm ▸ apply_mem_hensPerf _ (flatTuple α) (il.1, n)
  refine ⟨j, hj, hjk, hjK, hja, hφK, fun c => j.injective ?_, fun x hx => ?_⟩
  · rw [← hφK _ (K.algebraMap_mem c), hk c, hjk c]
  · have h := image_henselization_subset_of_subset hj (F' := hensPerf (adjoinTuple K a) (flatTuple α))
      (fun _ ⟨y, hy, hyx⟩ => hyx ▸ hjL y hy) ⟨x, hx, rfl⟩
    rwa [henselization_hensPerf] at h

/-- **A letter maps the hull of `K(a)` onto itself.** A letter `φ` at a family `α` maps `K(a)(α)^{perf, h}` onto itself, when `κ` is perfect of characteristic `p` and the generators are isometric. On `K`, `φ = j ∘ g` maps into `j(K(a)^h)`, which lies in the hull. For the inverse, `ψ = φ⁻¹ ∘ j ∘ g` is isometric, fixes `K` and sends `a` to `α_i`, so it maps `K(a)^h` into the hull, and `φ⁻¹(f) = ψ(g⁻¹ f)` with `g⁻¹ f ∈ K(a)^h`. -/
theorem IsLetterAt.image_hensPerf_eq (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing κ p]
    {G : (Ω ≃+* Ω) → Prop} (hGiso : ∀ g, G g → IsIsometric g)
    (hgen : ∀ l, IsGenericFlow G K a (gen l)) {α : Fin M → Fin N → Ω} {il : Fin M × Fin q}
    {φ : RingAut Ω} (hφ : IsLetterAt K a gen α il φ) :
    φ '' (hensPerf (adjoinTuple K a) (flatTuple α) : Set Ω) =
      hensPerf (adjoinTuple K a) (flatTuple α) := by
  set H := hensPerf (adjoinTuple K a) (flatTuple α)
  obtain ⟨j, hj, -, hjK, hja, hφK, hgk, hjH⟩ := hφ.exists_factor
  obtain ⟨hiso, hk, ha, hα, -⟩ := hφ
  obtain ⟨hG, hga, hgh⟩ := hgen il.2
  set g := gen il.2
  have hKL : K ≤ adjoinTuple K a := fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  have haL : ∀ n, a n ∈ adjoinTuple K a := fun n =>
    IntermediateField.subset_adjoin k _ (Or.inr (Set.mem_range_self n))
  have hLh : ∀ x ∈ adjoinTuple K a, x ∈ henselization (adjoinTuple K a) := fun x hx =>
    mem_henselizationField.1 (le_henselizationField _ hx)
  -- `φ` maps the hull into itself.
  have hfwd : ∀ x ∈ H, φ x ∈ H := image_hensPerf_subset_of_le p hiso
    (apply_mem_of_mem_adjoinTuple hk
      (apply_mem_of_mem_adjoinTuple hk (fun f hf => (hφK f hf).symm ▸
          hjH _ (hgh.subset ⟨f, hLh f (hKL hf), rfl⟩))
        fun n => (ha n).symm ▸ le_hensPerf _ _ (haL n))
      fun x => (hα x.1 x.2).symm ▸ apply_mem_hensPerf _ _ x)
  -- `φ⁻¹` maps the hull into itself.
  have hk' : FixesGround k φ.symm := fun c => (φ.symm_apply_eq).2 (hk c).symm
  have hα' : ∀ i n, φ.symm (α i n) = α i n := fun i n => (φ.symm_apply_eq).2 (hα i n).symm
  set ψ := (g.trans j).trans φ.symm
  have hψL : ∀ x ∈ adjoinTuple K a, ψ x ∈ H := apply_mem_of_mem_adjoinTuple
    (fun c => by simp only [ψ, RingEquiv.trans_apply, hgk c, hjK _ (K.algebraMap_mem c), hk' c])
    (fun f hf => by
      rw [show ψ f = f by simp only [ψ, RingEquiv.trans_apply, ← hφK f hf, φ.symm_apply_apply]]
      exact le_hensPerf _ _ (hKL hf))
    fun n => by
      rw [show ψ (a n) = α il.1 n by simp only [ψ, RingEquiv.trans_apply, hga n, hja n, hα']]
      exact apply_mem_hensPerf _ (flatTuple α) (il.1, n)
  have hψiso : IsIsometric ψ := fun f => (hiso.symm _).trans ((hj _).trans (hGiso g hG f))
  have hψ : ∀ x ∈ henselization (adjoinTuple K a), ψ x ∈ H := fun x hx => by
    have h := image_henselization_subset_of_subset hψiso (F' := H)
      (fun _ ⟨y, hy, hyx⟩ => hyx ▸ hψL y hy) ⟨x, hx, rfl⟩
    rwa [henselization_hensPerf] at h
  have hbwd : ∀ x ∈ H, φ.symm x ∈ H := image_hensPerf_subset_of_le p hiso.symm
    (apply_mem_of_mem_adjoinTuple hk'
      (apply_mem_of_mem_adjoinTuple hk' (fun f hf => by
          obtain ⟨y, hy, hyf⟩ := hgh.symm.subset (hLh f (hKL hf))
          rw [show φ.symm f = ψ y by simp only [ψ, RingEquiv.trans_apply, hyf, hjK f hf]]
          exact hψ y hy)
        fun n => by
          rw [show φ.symm (a n) = a n from (φ.symm_apply_eq).2 (ha n).symm]
          exact le_hensPerf _ _ (haL n))
      fun x => (hα' x.1 x.2).symm ▸ apply_mem_hensPerf _ _ x)
  exact (Set.image_subset_iff.2 hfwd).antisymm fun x hx =>
    ⟨φ.symm x, hbwd x hx, φ.apply_symm_apply x⟩

/-- Two letters at the same index agree on the hull `K(a)(α)^{perf, h}`. Their automorphisms `j` and `j'` of `Moves` agree on `K(a)`, hence on `K(a)^h`, so the letters agree on `K`, hence on `K(a)(α)`, hence on the hull (`Charts.eqOn_hensPerf`). -/
theorem IsLetterAt.eqOn_hensPerf {G : (Ω ≃+* Ω) → Prop}
    (hgen : ∀ l, IsGenericFlow G K a (gen l)) {α : Fin M → Fin N → Ω} {il : Fin M × Fin q}
    {φ φ' : RingAut Ω} (hφ : IsLetterAt K a gen α il φ) (hφ' : IsLetterAt K a gen α il φ') :
    ∀ x ∈ hensPerf (adjoinTuple K a) (flatTuple α), φ x = φ' x := by
  obtain ⟨j, hj, hjk, hjK, hja, hφK, -, -⟩ := hφ.exists_factor
  obtain ⟨j', hj', hjk', hjK', hja', hφK', -, -⟩ := hφ'.exists_factor
  have hjj : ∀ x ∈ henselization (adjoinTuple K a), j x = j' x :=
    eqOn_henselization (φ := (j : Ω →+* Ω)) (ψ := (j' : Ω →+* Ω)) hj hj'
      (eqOn_adjoinTuple hjk hjk' (fun f hf => (hjK f hf).trans (hjK' f hf).symm)
        fun n => (hja n).trans (hja' n).symm)
  have hgK : ∀ f ∈ K, gen il.2 f ∈ henselization (adjoinTuple K a) := fun f hf =>
    (hgen il.2).2.2.subset ⟨f, mem_henselizationField.1 (le_henselizationField _
      (IntermediateField.subset_adjoin k _ (Or.inl hf))), rfl⟩
  exact Charts.eqOn_hensPerf hφ.1 hφ'.1 (eqOn_adjoinTuple hφ.2.1 hφ'.2.1
    (eqOn_adjoinTuple hφ.2.1 hφ'.2.1 (fun f hf => by rw [hφK f hf, hφK' f hf, hjj _ (hgK f hf)])
      fun n => (hφ.2.2.1 n).trans (hφ'.2.2.1 n).symm)
    fun x => (hφ.2.2.2.1 x.1 x.2).trans (hφ'.2.2.2.1 x.1 x.2).symm)

/-- Signed words in automorphisms that map a set `H` onto itself and agree pairwise on `H` agree on `H` and map it into itself. -/
theorem wordOf_eqOn_of {H : Set Ω} : ∀ {m : ℕ} (φ φ' : Fin m → RingAut Ω) (s : Fin m → Bool),
    (∀ i, ∀ x ∈ H, φ i x = φ' i x) → (∀ i, φ i '' H = H) →
      ∀ x ∈ H, wordOf φ s x = wordOf φ' s x ∧ wordOf φ s x ∈ H
  | 0, _, _, _, _, _, x, hx => ⟨rfl, hx⟩
  | m + 1, φ, φ', s, heq, him, x, hx => by
    obtain ⟨h1, h2⟩ := wordOf_eqOn_of (fun i => φ i.succ) (fun i => φ' i.succ) (fun i => s i.succ)
      (fun i => heq i.succ) (fun i => him i.succ) x hx
    simp only [wordOf, List.ofFn_succ, List.prod_cons, RingAut.mul_apply] at h1 h2 ⊢
    rw [← h1]
    set y := (List.ofFn fun i : Fin m => if s i.succ then φ i.succ else (φ i.succ)⁻¹).prod x
    split_ifs
    · exact ⟨heq 0 y h2, (him 0).subset ⟨y, h2, rfl⟩⟩
    · obtain ⟨z, hz, hzy⟩ := (him 0).symm.subset h2
      refine ⟨?_, ?_⟩
      · show (φ 0).symm y = (φ' 0).symm y
        rw [← hzy, (φ 0).symm_apply_apply, heq 0 z hz, (φ' 0).symm_apply_apply]
      · show (φ 0).symm y ∈ H
        rwa [← hzy, (φ 0).symm_apply_apply]

/-- **Words depend only on their indices.** On the hull `K(a)(α)^{perf, h}`, a signed word in letters at `α` depends only on the indices of its letters and its signs, when `κ` is perfect of characteristic `p` and the generators are isometric. -/
theorem wordOf_eqOn (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing κ p]
    {G : (Ω ≃+* Ω) → Prop} (hGiso : ∀ g, G g → IsIsometric g)
    (hgen : ∀ l, IsGenericFlow G K a (gen l)) {α : Fin M → Fin N → Ω} {m : ℕ}
    {idx : Fin m → Fin M × Fin q} {φ φ' : Fin m → RingAut Ω}
    (hφ : ∀ i, IsLetterAt K a gen α (idx i) (φ i)) (hφ' : ∀ i, IsLetterAt K a gen α (idx i) (φ' i))
    (s : Fin m → Bool) :
    ∀ x ∈ hensPerf (adjoinTuple K a) (flatTuple α), wordOf φ s x = wordOf φ' s x :=
  fun x hx => (wordOf_eqOn_of φ φ' s (fun i => (hφ i).eqOn_hensPerf hgen (hφ' i))
    (fun i => (hφ i).image_hensPerf_eq p hGiso hgen) x hx).1

end Singularity.Charts
