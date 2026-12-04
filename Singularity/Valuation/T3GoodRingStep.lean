/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7GoodRing
import Singularity.Valuation.T3RationalDense
import Singularity.Valuation.T3StepDerivationAlgebra

/-!
# From a good ring to HR

MODULE DOC
-/

open IntermediateField IsLocalRing Polynomial

namespace Singularity

namespace T3GoodRingStep

open T1DescentAssembly T3Assembly T3LogDerivationModule T3StepDerivationAlgebra

/-! ### The finiteness of the derivatives -/

section Finite

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K)

open KaehlerDifferential in
/-- **Lemma 6.7.3, the finiteness hypothesis.** Let `R ⊆ K` be essentially of finite type over `k`, and let `D` be a derivation of `K` over `k`. Then the `R`-span of `D(R)` is finitely generated. It is the image of the finite module `Ω_{R/k}`. This is the hypothesis `hfg` of `T3LogDerivationModule.apply_mem_logModule`. -/
theorem fg_span_range_apply [Algebra.EssFiniteType k R] (D : Derivation k K K) :
    (Submodule.span R (Set.range fun f : R => D f)).FG := by
  set D' : Derivation k R K := D.compAlgebraMap R
  have e : (fun f : R => D f) = D'.liftKaehlerDifferential ∘ KaehlerDifferential.D k R := by
    funext f
    rw [Function.comp_apply, Derivation.liftKaehlerDifferential_comp_D]
    rfl
  rw [e, Set.range_comp, ← Submodule.map_span, span_range_derivation]
  exact Module.Finite.fg_top.map _

end Finite

/-! ### Density from a system of parameters -/

section Dense

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

/-- **The parameters of a local ring make a dense field.** Volume 9, Proposition 7.5.34 of the handbook, the density part. Let `V` have rank 1, and let `A ⊆ K` be a local `k`-algebra with fraction field `K` and residue field `k`, whose elements lie in `V`. Let the finite set `S` generate the maximal ideal of `A`, with `v(s) < 1` for `s ∈ S`. Then each subfield `E` that contains `S` is dense in `K`. Each element of `A` is congruent modulo `m ^ n` to a polynomial in `S` (`T7GoodRing.exists_mem_sub_mem_pow`), and the elements of `m ^ n` have small values because `V` has rank 1. -/
theorem denseSubfield_of_span_eq (hV : ringKrullDim V = 1) {A : Subalgebra k K} [IsLocalRing A]
    [IsFractionRing A K] (hmem : ∀ a : A, (a : K) ∈ V)
    (hres : ∀ y : A, ∃ c : k, y - algebraMap k A c ∈ maximalIdeal A) {S : Finset A}
    (hne : S.Nonempty) (hS : Ideal.span (S : Set A) = maximalIdeal A)
    (hlt : ∀ s ∈ S, V.valuation (s : K) < 1) (E : IntermediateField k K)
    (hSE : ∀ s ∈ S, (s : K) ∈ E) : DenseSubfield V.valuation E.toSubfield := by
  set B : Subalgebra k A := E.toSubalgebra.comap A.val
  have hSB : (S : Set A) ⊆ B := fun s hs => hSE s hs
  obtain ⟨g, hgS, hg⟩ := S.exists_max_image (fun s => V.valuation (s : K)) hne
  have hlimA : ∀ b : A, (b : K) ∈ T1CompleteCase.limits V.valuation E := by
    intro b
    refine T4PBasis.mem_limits_of_forall fun y hy => ?_
    obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_ringKrullDim_eq_one V hV (hlt g hgS) hy
    obtain ⟨P, hPB, hP⟩ := T7GoodRing.exists_mem_sub_mem_pow B hres hS hSB n b
    refine ⟨(P : K), hPB, lt_of_le_of_lt ?_ hn⟩
    have h1 := T7GoodRing.valuation_le_pow_of_mem_pow hmem hS (fun s hs => hg s hs) n _ hP
    rwa [Subalgebra.coe_sub] at h1
  intro z y hy
  obtain ⟨b, s, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have hz : algebraMap A K b / algebraMap A K s ∈ T1CompleteCase.limits V.valuation E :=
    div_mem (hlimA b) (hlimA s)
  obtain ⟨c, hc, hzc⟩ := T1CompleteCase.mem_limits_iff.mp hz (V.valuation y)
    ((Valuation.ne_zero_iff _).mpr hy)
  exact ⟨c, hc, hzc⟩

/-- Elements with the same values as elements with free values have free values. -/
theorem hasFreeValues_of_valuation_eq {n : ℕ} {y z : Fin n → K} (hy : HasFreeValues V y)
    (h : ∀ i, V.valuation (z i) = V.valuation (y i)) : HasFreeValues V z := by
  intro a ha
  refine hy a ?_
  simpa only [laurentMonomial, map_prod, map_zpow₀, h] using ha

end Dense

/-! ### HR for an intermediate field -/

section HR

variable {r : ℕ} {k L Ω : Type*} [Field k] [Field L] [Algebra k L] [Field Ω] [IsAlgClosed Ω]
  [Algebra L Ω] [Algebra k Ω] [IsScalarTower k L Ω] {V : ValuationSubring L}
  {W : ValuationSubring Ω}

omit [IsAlgClosed Ω] in
/-- **Separability passes to the image in `Ω`.** -/
theorem isSeparable_map_of_isSeparable (E : IntermediateField k L) {a : L}
    (h : IsSeparable E a) :
    IsSeparable (E.map (IsScalarTower.toAlgHom k L Ω)) (algebraMap L Ω a) := by
  set f := IsScalarTower.toAlgHom k L Ω
  let ψ : E →+* E.map f := (E.equivMap f).toAlgHom.toRingHom
  refine Polynomial.Separable.of_dvd (Polynomial.Separable.map (p := minpoly E a) h (f := ψ))
    (minpoly.dvd _ _ ?_)
  rw [aeval_def, eval₂_map]
  have e : (algebraMap (E.map f) Ω).comp ψ = (algebraMap L Ω).comp (algebraMap E L) := rfl
  rw [e, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

/-- **HR for an intermediate field.** Volume 9, Lemma 7.5.7 of the handbook, the direction to HR. Let `F` be an intermediate field of `L/k`, let `W` extend the valuation of `L`, and let `x_1, ..., x_r, t ∈ F` with `x_i ≠ 0` and free values. Let each `a ∈ F` be separable over `E = k(x, t)` and a limit of elements of `E`. Then HR(`F`) holds for the restriction of the valuation, with `x` and `t`. The proof is Krasner's lemma (`Singularity.mem_henselization_of_isSeparable`). -/
theorem hasRationalHenselianSubfield_of_le (F : IntermediateField k L) [Algebra F Ω]
    [IsScalarTower F L Ω] [IsScalarTower k F Ω] (hW : W.comap (algebraMap L Ω) = V)
    {x : Fin r → L} {t : L} (hxF : ∀ i, x i ∈ F) (htF : t ∈ F) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x)
    (hsep : ∀ a ∈ F, IsSeparable (adjoin k (insert t (Set.range x))) a)
    (hd : ∀ a ∈ F, ∀ y : L, y ≠ 0 →
      ∃ e ∈ adjoin k (insert t (Set.range x)), V.valuation (a - e) < V.valuation y) :
    HasRationalHenselianSubfield r k F (V.comap (algebraMap F L)) W := by
  set x' : Fin r → F := fun i => ⟨x i, hxF i⟩
  set t' : F := ⟨t, htF⟩
  have e : ∀ a : F, IsScalarTower.toAlgHom k F Ω a = IsScalarTower.toAlgHom k L Ω (a : L) :=
    fun a => by
      rw [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply,
        IsScalarTower.algebraMap_apply F L Ω]
      rfl
  refine ⟨x', t', fun i h => hx i (congrArg Subtype.val h), fun a ha => hfree a ?_, ?_⟩
  · have := (valuation_eq_one_iff_of_comap_eq
      (rfl : V.comap (algebraMap F L) = V.comap (algebraMap F L)) _).mp ha
    rw [T1DescentAssembly.map_laurentMonomial] at this
    exact this
  have hmap : (adjoin k (insert t' (Set.range x'))).map (IsScalarTower.toAlgHom k F Ω) =
      (adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k L Ω) := by
    rw [adjoin_map, adjoin_map, Set.image_insert_eq, Set.image_insert_eq, ← Set.range_comp,
      ← Set.range_comp]
    congr 2
    · exact e t'
    · funext i
      exact e (x' i)
  rw [hmap]
  intro α hα
  obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hα
  rw [e]
  refine mem_henselization_of_isSeparable W _ (isSeparable_map_of_isSeparable _ (hsep a a.2))
    fun c hc hc0 => ?_
  obtain ⟨c', hc', rfl⟩ := (IntermediateField.mem_map _).mp hc
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    exact hc0 (map_zero _)
  obtain ⟨e', he', hae⟩ := hd a a.2 c' hc'0
  refine ⟨IsScalarTower.toAlgHom k L Ω e', (IntermediateField.mem_map _).mpr ⟨e', he', rfl⟩, ?_⟩
  rw [valuation_lt_iff_of_comap_eq hW, map_sub] at hae
  exact hae

end HR

/-! ### The descent through a step by a `p`-th root -/

section Descent

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

variable (p) in
/-- The elements `c` with `c ^ p ∈ E`. They form an intermediate field. -/
def powPreimage (E : IntermediateField k L) : IntermediateField k L where
  carrier := {c | c ^ p ∈ E}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_setOf_eq, mul_pow]
    exact mul_mem ha hb
  one_mem' := by
    rw [Set.mem_setOf_eq, one_pow]
    exact one_mem E
  add_mem' {a b} ha hb := by
    rw [Set.mem_setOf_eq, add_pow_char]
    exact add_mem ha hb
  zero_mem' := by
    rw [Set.mem_setOf_eq, zero_pow hp.out.ne_zero]
    exact zero_mem E
  algebraMap_mem' c := by
    rw [Set.mem_setOf_eq, ← map_pow]
    exact E.algebraMap_mem _
  inv_mem' x hx := by
    rw [Set.mem_setOf_eq, inv_pow]
    exact inv_mem hx

theorem mem_powPreimage {E : IntermediateField k L} {c : L} : c ∈ powPreimage p E ↔ c ^ p ∈ E :=
  Iff.rfl

/-- **The `p`-th power of a separable element.** Let `E` and `E'` be intermediate fields with `c ^ p ∈ E` for each `c ∈ E'`. If `b` is separable over `E'`, then `b ^ p` is separable over `E`. The minimal polynomial of `b` over `E'` with its coefficients raised to the power `p` has coefficients in `E` and the root `b ^ p`. -/
theorem isSeparable_pow {E E' : IntermediateField k L} (hE'p : ∀ c ∈ E', c ^ p ∈ E) {b : L}
    (hb : IsSeparable E' b) : IsSeparable E (b ^ p) := by
  let φ : E' →+* E := ((frobenius L p).comp (algebraMap E' L)).codRestrict E fun c => hE'p c c.2
  refine Polynomial.Separable.of_dvd (Polynomial.Separable.map (p := minpoly E' b) hb (f := φ))
    (minpoly.dvd _ _ ?_)
  rw [aeval_def, eval₂_map]
  have hcomp : (algebraMap E L).comp φ = (frobenius L p).comp (algebraMap E' L) := by
    ext c
    rfl
  rw [hcomp, ← frobenius_def, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

/-- **The descent lemma.** Volume 9, Theorem 6.7.4 of the handbook, Case 1, Step 6, and Case 2, Steps 7 and 8, in one form. Let `F ⊆ L` with `L ^ p ⊆ F` and `s ∉ F`. Let `E ⊆ F` and `E'` be intermediate fields with `E' ⊆ E(s)` and `c ^ p ∈ E` for `c ∈ E'`. If `L` is separable over `E'` and `E'` is dense in `L`, then each `a ∈ F` is separable over `E` and a limit of elements of `E`.

Let `M = E(L ^ p)`. Each element of `M` is separable over `E` (`isSeparable_pow`) and a limit of elements of `E`. Since `L` is separable over `E'`, `L = E'(L ^ p) ⊆ M(s)`. The field `F` has degree `p` over `s`, so a polynomial of degree less than `p` in `s` with coefficients in `M` that lies in `F` is a constant. So `F ⊆ M`. -/
theorem isSeparable_and_limit_of_le (V : ValuationSubring L) {F E E' : IntermediateField k L}
    (hEF : E ≤ F) (hpF : ∀ b : L, b ^ p ∈ F) {s : L} (hs : s ∉ F)
    (hE's : E' ≤ adjoin k (insert s (E : Set L))) (hE'p : ∀ c ∈ E', c ^ p ∈ E)
    [Algebra.IsSeparable E' L] (hd : DenseSubfield V.valuation E'.toSubfield) :
    ∀ a ∈ F, IsSeparable E a ∧
      ∀ y : L, y ≠ 0 → ∃ e ∈ E, V.valuation (a - e) < V.valuation y := by
  set M := adjoin k ((E : Set L) ∪ Set.range fun b : L => b ^ p)
  have hEM : (E : Set L) ⊆ M := fun e he => subset_adjoin k _ (Or.inl he)
  have hpM : ∀ b : L, b ^ p ∈ M := fun b => subset_adjoin k _ (Or.inr ⟨b, rfl⟩)
  have hMF : M ≤ F := adjoin_le_iff.mpr (Set.union_subset hEF (by
    rintro _ ⟨b, rfl⟩
    exact hpF b))
  -- The elements of `M` are separable over `E`.
  have hMsep : ∀ a ∈ M, IsSeparable E a := by
    have hle : M ≤ (separableClosure E L).restrictScalars k := by
      refine adjoin_le_iff.mpr (Set.union_subset (fun e he => ?_) ?_)
      · exact mem_separableClosure_iff.mpr (isSeparable_algebraMap (⟨e, he⟩ : E))
      · rintro _ ⟨b, rfl⟩
        exact mem_separableClosure_iff.mpr
          (isSeparable_pow hE'p (Algebra.IsSeparable.isSeparable E' b))
    exact fun a ha => mem_separableClosure_iff.mp (hle ha)
  -- The elements of `M` are limits of elements of `E`.
  have hMlim : M ≤ T1CompleteCase.limits V.valuation E := by
    refine adjoin_le_iff.mpr (Set.union_subset (fun e he => T1CompleteCase.le_limits _ _ he) ?_)
    rintro _ ⟨b, rfl⟩
    refine T4PBasis.mem_limits_of_forall fun y hy => ?_
    obtain ⟨y', hy'0, hy'1, hy'y⟩ : ∃ y' : L, y' ≠ 0 ∧ V.valuation y' ≤ 1 ∧
        V.valuation y' ≤ V.valuation y := by
      rcases le_total (V.valuation y) 1 with h | h
      · exact ⟨y, hy, h, le_rfl⟩
      · exact ⟨1, one_ne_zero, by rw [map_one], by rwa [map_one]⟩
    obtain ⟨c, hc, hbc⟩ := hd b y' hy'0
    refine ⟨c ^ p, hE'p c hc, ?_⟩
    rw [← sub_pow_char, map_pow]
    calc V.valuation (b - c) ^ p ≤ V.valuation (b - c) :=
          pow_le_of_le_one zero_le' (hbc.le.trans hy'1) hp.out.ne_zero
      _ < V.valuation y' := hbc
      _ ≤ V.valuation y := hy'y
  -- The degree count: `F ⊆ M`.
  have hFM : F ≤ M := by
    have : CharP E' p := (algebraMap E' L).charP (algebraMap E' L).injective p
    have : ExpChar E' p := ExpChar.prime hp.out
    have h1 : adjoin E' (Set.range fun b : L => b ^ p) = ⊤ := by
      have := adjoin_eq_adjoin_pow_expChar_of_isSeparable' E' L (Set.univ : Set L) p
      rw [adjoin_univ, Set.image_univ] at this
      exact this.symm
    have h2 := congrArg (IntermediateField.restrictScalars k) h1
    rw [restrictScalars_adjoin, restrictScalars_top] at h2
    have htop : (M⟮s⟯).restrictScalars k = ⊤ := by
      rw [restrictScalars_adjoin, eq_top_iff, ← h2]
      refine adjoin_le_iff.mpr (Set.union_subset (fun c hc => ?_) ?_)
      · refine (adjoin.mono k _ _ ?_) (hE's hc)
        exact Set.insert_subset (Or.inr rfl) fun e he => Or.inl (hEM he)
      · rintro _ ⟨b, rfl⟩
        exact subset_adjoin k _ (Or.inl (hpM b))
    set g : M := ⟨s ^ p, hpM s⟩
    have hg : algebraMap M L g = s ^ p := rfl
    have hint : IsIntegral M s := ⟨X ^ p - C g, monic_X_pow_sub_C g hp.out.ne_zero,
      by rw [← aeval_def]; exact aeval_X_pow_sub_C hg⟩
    intro a ha
    have haM : a ∈ (M⟮s⟯).toSubalgebra := by
      have : a ∈ (M⟮s⟯).restrictScalars k := by rw [htop]; trivial
      exact this
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at haM
    obtain ⟨P, rfl⟩ := haM
    change aeval s P ∈ M
    change aeval s P ∈ F at ha
    set q : M[X] := X ^ p - C g
    have hqm : q.Monic := monic_X_pow_sub_C g hp.out.ne_zero
    set Q := P %ₘ q
    have hQ : aeval s Q = aeval s P := aeval_modByMonic_eq_self_of_root (aeval_X_pow_sub_C hg)
    have hQdeg : Q.degree < p := by
      have := degree_modByMonic_lt P hqm
      rwa [degree_X_pow_sub_C hp.out.pos] at this
    set ι : M →+* F := (IntermediateField.inclusion hMF).toRingHom
    set a' : F := ⟨aeval s P, ha⟩
    have hcomp : (algebraMap F L).comp ι = algebraMap M L := by
      ext m
      rfl
    have hroot : aeval s (Q.map ι - C a') = 0 := by
      rw [map_sub, aeval_C, aeval_def, eval₂_map, hcomp, ← aeval_def, hQ]
      exact sub_self _
    have hsF : s ∉ Set.range (algebraMap F L) := by
      rintro ⟨f, hf⟩
      exact hs (hf ▸ f.2)
    have hmin : minpoly F s = X ^ p - C (⟨s ^ p, hpF s⟩ : F) := minpoly_eq hsF rfl
    have hzero : Q.map ι - C a' = 0 := by
      by_contra hne
      have h3 := minpoly.degree_le_of_ne_zero F s hne hroot
      rw [hmin, degree_X_pow_sub_C hp.out.pos] at h3
      have h4 : (Q.map ι - C a').degree < p := by
        refine (degree_sub_le _ _).trans_lt (max_lt (degree_map_le.trans_lt hQdeg) ?_)
        exact degree_C_le.trans_lt (by exact_mod_cast hp.out.pos)
      exact h4.not_ge h3
    have h5 := congrArg (fun P : F[X] => P.coeff 0) hzero
    simp only [coeff_sub, coeff_map, coeff_C_zero, coeff_zero, sub_eq_zero] at h5
    have h6 : aeval s P = ((Q.coeff 0 : M) : L) := (congrArg Subtype.val h5).symm
    rw [h6]
    exact (Q.coeff 0).2
  intro a ha
  exact ⟨hMsep a (hFM ha), fun y hy =>
    hMlim (hFM ha) (V.valuation y) ((Valuation.ne_zero_iff _).2 hy)⟩

end Descent

/-! ### Step 5 of Case 2: the element `t` is not in `(ξ) + m ^ 2` -/

section Parameters

/-- **Theorem 6.7.4, Case 2, Step 5, the hypothesis.** Let `R` be a Noetherian local ring of dimension `m + 1` whose maximal ideal is generated by `t, ξ_1, ..., ξ_m`. Then `t ∉ (ξ) + m ^ 2`. Otherwise Nakayama's lemma gives `m = (ξ)`, and `m` would have `m` generators. -/
theorem notMem_span_range_sup_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {m : ℕ} (ξ : Fin m → R) (t : R) (hm : Ideal.span (insert t (Set.range ξ)) = maximalIdeal R)
    (hdim : ringKrullDim R = ((m + 1 : ℕ) : WithBot ℕ∞)) :
    t ∉ Ideal.span (Set.range ξ) ⊔ maximalIdeal R ^ 2 := by
  classical
  intro ht
  have hle : maximalIdeal R ≤ Ideal.span (Set.range ξ) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson _) ?_
    conv_lhs => rw [← hm]
    rw [Ideal.span_le, Set.insert_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [pow_two] at ht
      exact ht
    · rintro _ ⟨i, rfl⟩
      exact Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have heq : maximalIdeal R = Ideal.span (Set.range ξ) := by
    refine le_antisymm hle (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← hm]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have h1 : (maximalIdeal R).spanFinrank ≤ m := by
    rw [heq]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range ξ)).trans ?_
    have e : Set.range ξ = ↑(Finset.univ.image ξ) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [e, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have h2 := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [hdim] at h2
  have h3 : m + 1 ≤ (maximalIdeal R).spanFinrank := by exact_mod_cast h2
  omega

end Parameters

/-! ### Theorem 6.7.4: the two cases -/

section Cases

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The powers of a restricted derivation are the restrictions of the powers. -/
theorem coe_pow_restrictDerivation_apply (R : Subalgebra k K) (D : Derivation k K K)
    (hD : ∀ f ∈ R, D f ∈ R) (n : ℕ) (f : R) :
    (((restrictDerivation R D hD).toLinearMap ^ n) f : K) = (D.toLinearMap ^ n) (f : K) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
    rfl

/-- The powers of `derivationOfApplyEqZero D` are the powers of `D`. -/
theorem pow_derivationOfApplyEqZero_apply {F : IntermediateField k K} (D : Derivation k K K)
    (hD : ∀ c : F, D (algebraMap F K c) = 0) (n : ℕ) (f : K) :
    ((derivationOfApplyEqZero D hD).toLinearMap ^ n) f = (D.toLinearMap ^ n) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ih]
    rfl

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {F : IntermediateField k K}

/-- **The kernel of a derivation that kills `F`.** Let `K/F` be a step of degree `p`, and let `E` be a nonzero derivation of `K` that kills `F`. Then `E f = 0` only for `f ∈ F`. -/
theorem mem_of_apply_eq_zero (hF : IsPStep F K p) (E : Derivation k K K)
    (hEF : ∀ c ∈ F, E c = 0) {θ : K} (hθ : E θ ≠ 0) {f : K} (hf : E f = 0) : f ∈ F := by
  have hθF : θ ∉ Set.range (algebraMap F K) := by
    rintro ⟨c, rfl⟩
    exact hθ (hEF c c.2)
  set E' := derivationOfApplyEqZero E (F := F) fun c => hEF c c.2
  have hE'0 : E' ≠ 0 := by
    intro h
    apply hθ
    rw [← derivationOfApplyEqZero_apply E (F := F) (fun c => hEF c c.2), h]
    rfl
  obtain ⟨c, hc⟩ := (apply_eq_zero_iff hF hθF hE'0).mp
    (by rw [derivationOfApplyEqZero_apply]; exact hf)
  rw [← hc]
  exact c.2

/-- **Theorem 6.7.4, the relation `E ^ p = c E`.** Let `K/F` be a step of degree `p`, and let `E` be a nonzero derivation of `K` that kills `F`. Then `E ^ p = c E` for some `c ∈ K`. -/
theorem exists_pow_apply_eq_mul (hF : IsPStep F K p) (E : Derivation k K K)
    (hEF : ∀ c ∈ F, E c = 0) {θ : K} (hθ : E θ ≠ 0) :
    ∃ c : K, ∀ f, (E.toLinearMap ^ p) f = c * E f := by
  have hθF : θ ∉ Set.range (algebraMap F K) := by
    rintro ⟨c, rfl⟩
    exact hθ (hEF c c.2)
  set E' := derivationOfApplyEqZero E (F := F) fun c => hEF c c.2
  have hE'0 : E' ≠ 0 := by
    intro h
    apply hθ
    rw [← derivationOfApplyEqZero_apply E (F := F) (fun c => hEF c c.2), h]
    rfl
  obtain ⟨c, hc⟩ := exists_pow_eq_smul hF hθF hE'0
  refine ⟨algebraMap F K c, fun f => ?_⟩
  rw [← pow_derivationOfApplyEqZero_apply E (fun c => hEF c c.2), hc,
    derivationOfApplyEqZero_apply]

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} {W : ValuationSubring Ω} {m : ℕ}

/-- **The final step of both cases.** Let `K/F` be a step of degree `p`. Let `x_1, ..., x_m, t₀ ∈ F` with `x_i ≠ 0` and free values, let `E = k(x, t₀)`, and let `s ∉ F`. Let `E'` be a dense subfield with `K/E'` separable, `E' ⊆ E(s)` and `c ^ p ∈ E` for `c ∈ E'`. Then HR(`F`) holds with `x` and `t₀`. -/
theorem hasRationalHenselianSubfield_of_descent [Algebra F Ω] [IsScalarTower F K Ω]
    [IsScalarTower k F Ω] (hW : W.comap (algebraMap K Ω) = V) (hF : IsPStep F K p)
    {x : Fin m → K} {t₀ s : K} (hxF : ∀ i, x i ∈ F) (htF : t₀ ∈ F) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hs : s ∉ F) (E' : IntermediateField k K)
    (hE's : E' ≤ adjoin k (insert s (adjoin k (insert t₀ (Set.range x)) : Set K)))
    (hE'p : ∀ c ∈ E', c ^ p ∈ adjoin k (insert t₀ (Set.range x)))
    [Algebra.IsSeparable E' K] (hd : DenseSubfield V.valuation E'.toSubfield) :
    HasRationalHenselianSubfield m k F (V.comap (algebraMap F K)) W := by
  have hEF : adjoin k (insert t₀ (Set.range x)) ≤ F :=
    adjoin_le_iff.mpr (Set.insert_subset htF (Set.range_subset_iff.mpr hxF))
  have hpF : ∀ b : K, b ^ p ∈ F := fun b => by
    obtain ⟨c, hc⟩ := hF.exists_pow b
    rw [← hc]
    exact c.2
  have h := isSeparable_and_limit_of_le V hEF hpF hs hE's hE'p hd
  exact hasRationalHenselianSubfield_of_le F hW hxF htF hx hfree (fun a ha => (h a ha).1)
    fun a ha => (h a ha).2

end Cases

/-! ### Theorem 6.7.4: the good ring -/

section GoodRing

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K} {m : ℕ}

/-- The parameters of a good ring generate its maximal ideal. -/
theorem span_eq_maximalIdeal {R : Subalgebra k K} [IsLocalRing R] {ξ : Fin m → R} {t : R}
    (hA : IsGoodRing V R ξ t) : Ideal.span (insert t (Set.range ξ)) = maximalIdeal R := by
  classical
  obtain ⟨-, -, -, -, -, -, -, hrsp, -⟩ := id hA
  have h := hrsp.1
  rwa [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ] at h

/-- A good ring with `m` parameters `ξ` and the parameter `t` has dimension `m + 1`. -/
theorem ringKrullDim_eq {R : Subalgebra k K} {ξ : Fin m → R} {t : R}
    (hA : IsGoodRing V R ξ t) : ringKrullDim R = ((m + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  obtain ⟨hreg, -, -, -, -, hinj, htx, hrsp, -⟩ := id hA
  have h := hrsp.2
  have hcard : (insert t (Finset.univ.image ξ)).card = m + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]
    simpa using htx
  rw [← h, hcard]

/-- **The derivation maps `R` into `R`.** If `J_R(E) = R`, then `E(R) ⊆ J_R(E) = R`. -/
theorem apply_mem_of_logModule_eq {R : Subalgebra k K} [IsLocalRing R]
    [Algebra.EssFiniteType k R] {ξ : Fin m → R} {t : R} (hξ : ∀ i, (ξ i : K) ≠ 0)
    (hm : Ideal.span (insert t (Set.range ξ)) = maximalIdeal R)
    (hres : ∀ y : R, ∃ c : k, y - algebraMap k R c ∈ maximalIdeal R) (E : Derivation k K K)
    (hJ : logModule R E (fun i => (ξ i : K)) t = Submodule.span R {1}) :
    ∀ f ∈ R, E f ∈ R := by
  intro f hf
  have h := apply_mem_logModule R E ξ hξ t (hm ▸ maximalIdeal_le_jacobson _)
    (by rw [hm]; exact hres) (fg_span_range_apply R E) ⟨f, hf⟩
  rw [hJ] at h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  change E f ∈ R
  rw [← ha]
  change (a : K) * 1 ∈ R
  rw [mul_one]
  exact a.2

/-- **The parameters are eigenvectors up to `R`.** If `J_R(E) = R`, then `E ξ_i = r_i ξ_i` with `r_i ∈ R`. -/
theorem exists_apply_eq_mul {R : Subalgebra k K} {ξ : Fin m → R} {t : K}
    (hξ : ∀ i, (ξ i : K) ≠ 0) (E : Derivation k K K)
    (hJ : logModule R E (fun i => (ξ i : K)) t = Submodule.span R {1}) (i : Fin m) :
    ∃ r : R, E (ξ i) = r * ξ i := by
  obtain ⟨r, hr⟩ := exists_eq_logGen_of_logModule_eq R hJ (some i)
  refine ⟨r, ?_⟩
  change (r : K) = E (ξ i) / ξ i at hr
  rw [hr, div_mul_cancel₀ _ (hξ i)]

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {F : IntermediateField k K}
  {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {W : ValuationSubring Ω} [Algebra F Ω] [IsScalarTower F K Ω] [IsScalarTower k F Ω]

/-- **Theorem 6.7.4, Case 1.** Volume 9, Theorem 6.7.4 of the handbook, Case 1, Steps 1 to 6. Let `R` be a good ring with parameters `ξ` and `t`, let `K/F` be a step of degree `p`, and let `E` be a derivation of `K` that kills `F`, with `E(R) ⊆ R`, `E ξ_i ∈ ξ_i R` and `E t = 1`. Then HR(`F`) holds.

Then `E ^ p = 0`, and there are units `w_i` with `E (ξ_i w_i) = 0`. So `ξ'_i = ξ_i w_i ∈ F`. The field `E_1 = k(t, ξ')` is dense in `K`, and `K/E_1` is separable (Proposition 7.5.34). The descent lemma, with `E = k(t ^ p, ξ')` and `s = t`, gives HR(`F`). -/
theorem caseOne (hW : W.comap (algebraMap K Ω) = V) (hV : ringKrullDim V = 1)
    {R : Subalgebra k K} [IsLocalRing R] {ξ : Fin m → R} {t : R}
    (hres : ∀ y : R, ∃ c : k, y - algebraMap k R c ∈ maximalIdeal R) (hA : IsGoodRing V R ξ t)
    (hF : IsPStep F K p) (E : Derivation k K K) (hEF : ∀ c ∈ F, E c = 0)
    (hER : ∀ f ∈ R, E f ∈ R) (hEξ : ∀ i, ∃ r : R, E (ξ i) = r * ξ i) (hEt : E t = 1) :
    HasRationalHenselianSubfield m k F (V.comap (algebraMap F K)) W := by
  classical
  obtain ⟨hreg, hess, hfr, hmem, hdom, hinj, htx, hrsp, hfree⟩ := id hA
  have := hess
  have := hfr
  have hm := span_eq_maximalIdeal hA
  set ER := restrictDerivation R E hER
  have hθ : E (t : K) ≠ 0 := by
    rw [hEt]
    exact one_ne_zero
  obtain ⟨c, hc⟩ := exists_pow_apply_eq_mul hF E hEF hθ
  have hpow : E.toLinearMap ^ p = 0 := pow_eq_zero_of_apply_eq_one E hc hEt
  have hpowR : ER.toLinearMap ^ p = 0 := LinearMap.ext fun f => Subtype.ext (by
    rw [coe_pow_restrictDerivation_apply, hpow]
    rfl)
  have htR : ER t = 1 := Subtype.ext hEt
  have htm : t ∈ maximalIdeal R := by
    rw [← hm]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hξ : ∀ i, ER (ξ i) ∈ Ideal.span {ξ i} := fun i => by
    obtain ⟨r, hr⟩ := hEξ i
    exact Ideal.mem_span_singleton'.mpr ⟨r, Subtype.ext hr.symm⟩
  choose w hwu hw1 hw0 using fun i => exists_isUnit_apply_mul_eq_zero ER hpowR htR htm (hξ i)
  set ξ' : Fin m → R := fun i => ξ i * w i
  have hξ'F : ∀ i, (ξ' i : K) ∈ F := fun i =>
    mem_of_apply_eq_zero hF E hEF hθ (congrArg Subtype.val (hw0 i))
  have hval : ∀ i, V.valuation (ξ' i : K) = V.valuation (ξ i : K) := fun i => by
    change V.valuation ((ξ i : K) * (w i : K)) = _
    rw [map_mul, hA.isState.valuation_eq_one_of_isUnit (hwu i), mul_one]
  have hfree' : HasFreeValues V (fun i => (ξ' i : K)) :=
    hasFreeValues_of_valuation_eq hA.hasFreeValues hval
  have hx0 : ∀ i, (ξ' i : K) ≠ 0 := fun i => by
    change (ξ i : K) * (w i : K) ≠ 0
    exact mul_ne_zero (hA.coe_ne_zero i) (by simpa using (hwu i).ne_zero)
  have hm' : Ideal.span (insert t (Set.range ξ')) = maximalIdeal R := by
    rw [span_insert_range_mul_eq t ξ w hwu, hm]
  set S : Finset R := insert t (Finset.univ.image ξ')
  have hS : Ideal.span (S : Set R) = maximalIdeal R := by
    rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ, hm']
  set E1 := adjoin k (insert (t : K) (Set.range fun i => (ξ' i : K)))
  have hSE : ∀ s ∈ S, (s : K) ∈ E1 := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact subset_adjoin k _ (Set.mem_insert _ _)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      exact subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hlt : ∀ s ∈ S, V.valuation (s : K) < 1 := fun s hs => by
    refine hdom s fun hu => ?_
    have hsm : s ∈ maximalIdeal R := by
      rw [← hS]
      exact Ideal.subset_span hs
    exact (mem_maximalIdeal _).mp hsm hu
  have : Algebra.IsSeparable E1 K := T7GoodRing.isSeparable_of_span_eq hres hS E1 hSE
  have hd := denseSubfield_of_span_eq hV hmem hres ⟨t, Finset.mem_insert_self _ _⟩ hS hlt E1 hSE
  have htpF : (t : K) ^ p ∈ F := mem_of_apply_eq_zero hF E hEF hθ (apply_pow_char_eq_zero E _)
  have hsF : (t : K) ∉ F := fun h => hθ (hEF _ h)
  refine hasRationalHenselianSubfield_of_descent hW hF hξ'F htpF hx0 hfree' hsF E1 ?_ ?_ hd
  · refine adjoin_le_iff.mpr (Set.insert_subset (subset_adjoin k _ (Set.mem_insert _ _)) ?_)
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin k _ (Set.mem_insert_of_mem _
      (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  · have hle : E1 ≤ powPreimage p (adjoin k (insert ((t : K) ^ p)
        (Set.range fun i => (ξ' i : K)))) := by
      refine adjoin_le_iff.mpr (Set.insert_subset
        (mem_powPreimage.mpr (subset_adjoin k _ (Set.mem_insert _ _))) ?_)
      rintro _ ⟨i, rfl⟩
      exact mem_powPreimage.mpr (pow_mem (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) p)
    exact fun c hc => mem_powPreimage.mp (hle hc)

/-- **Theorem 6.7.4, Case 2.** Volume 9, Theorem 6.7.4 of the handbook, Case 2, Steps 1 to 8. Let `R` be a good ring with parameters `ξ` and `t`, let `K/F` be a step of degree `p`, and let `E` be a derivation of `K` that kills `F`, with `E(R) ⊆ R`, `E ξ_i ∈ ξ_i R`, `E ξ_(i_1) = ξ_(i_1)` and `E t ∈ m_R`. Then HR(`F`) holds.

Then `E ^ p = E`, and the eigenvectors `ξ'_i = e_(a_i)(ξ_i) = ξ_i w_i` and `t'` with `m_R = (t', ξ')` exist (Steps 3 to 5). The monomials `x_i = caseTwoMonomial ξ' a i_1 i` and `t* = t' s ^ (-a_0)`, with `s = ξ'_(i_1)`, are in `F`, and their values are free. The field `E_1 = k(t', ξ')` is dense in `K`, and `K/E_1` is separable. The descent lemma, with `E = k(t*, x)` and `s`, gives HR(`F`). -/
theorem caseTwo (hW : W.comap (algebraMap K Ω) = V) (hV : ringKrullDim V = 1)
    {R : Subalgebra k K} [IsLocalRing R] {ξ : Fin m → R} {t : R}
    (hres : ∀ y : R, ∃ c : k, y - algebraMap k R c ∈ maximalIdeal R) (hA : IsGoodRing V R ξ t)
    (hF : IsPStep F K p) (E : Derivation k K K) (hEF : ∀ c ∈ F, E c = 0)
    (hER : ∀ f ∈ R, E f ∈ R) (hEξ : ∀ i, ∃ r : R, E (ξ i) = r * ξ i) (i₁ : Fin m)
    (hE1 : E (ξ i₁) = ξ i₁) (hEt : ∃ b ∈ maximalIdeal R, (b : K) = E t) :
    HasRationalHenselianSubfield m k F (V.comap (algebraMap F K)) W := by
  classical
  obtain ⟨hreg, hess, hfr, hmem, hdom, hinj, htx, hrsp, hfree⟩ := id hA
  have := hess
  have := hfr
  have : IsNoetherianRing R := T2MonomialTransform.isNoetherianRing_of_essFiniteType k R
  have : CharP R p := (algebraMap R K).charP (IsFractionRing.injective R K) p
  have hm := span_eq_maximalIdeal hA
  have hξ0 : ∀ i, (ξ i : K) ≠ 0 := hA.coe_ne_zero
  set ER := restrictDerivation R E hER
  have hθ : E (ξ i₁ : K) ≠ 0 := by
    rw [hE1]
    exact hξ0 i₁
  obtain ⟨c, hc⟩ := exists_pow_apply_eq_mul hF E hEF hθ
  have hpow : E.toLinearMap ^ p = E.toLinearMap := pow_eq_self_of_apply_eq_self E hc hE1 (hξ0 i₁)
  have hpowR : ER.toLinearMap ^ p = ER.toLinearMap := LinearMap.ext fun f => Subtype.ext (by
    rw [coe_pow_restrictDerivation_apply, hpow]
    rfl)
  choose r hr using hEξ
  have hu : ∀ i, ER (ξ i) = r i * ξ i := fun i => Subtype.ext (hr i)
  have hξ : ∀ i, ER (ξ i) ∈ Ideal.span {ξ i} := fun i =>
    Ideal.mem_span_singleton'.mpr ⟨r i, (hu i).symm⟩
  have hb : ER t ∈ maximalIdeal R := by
    obtain ⟨b, hbm, hbE⟩ := hEt
    have : ER t = b := Subtype.ext hbE.symm
    rw [this]
    exact hbm
  have hEm : ∀ f ∈ maximalIdeal R, ER f ∈ maximalIdeal R := fun f hf =>
    apply_mem_maximalIdeal_of_mem ER ξ t hm.symm hξ hb hf
  have hER' : ∀ f, ER f ∈ maximalIdeal R := apply_mem_maximalIdeal ER hres hEm
  have hr1 : r i₁ = 1 := by
    have h1 : (r i₁ : K) * ξ i₁ = 1 * ξ i₁ := by rw [← hr, hE1, one_mul]
    exact Subtype.ext (mul_right_cancel₀ (hξ0 i₁) h1)
  have hne : ∀ i, ξ i ≠ 0 := fun i h => hξ0 i (by rw [h]; rfl)
  choose a₁ ha₁ using fun i => exists_sub_cast_mem_maximalIdeal ER hpowR hres hER' (hne i) (hu i)
  set a : Fin m → ZMod p := fun i => if i = i₁ then 1 else a₁ i
  have ha1 : a i₁ = 1 := if_pos rfl
  have hcast : ∀ i, r i - (ZMod.cast (a i) : R) ∈ maximalIdeal R := by
    intro i
    by_cases hi : i = i₁
    · subst hi
      rw [ha1, ZMod.cast_one', hr1, sub_self]
      exact zero_mem _
    · change r i - (ZMod.cast (if i = i₁ then 1 else a₁ i) : R) ∈ maximalIdeal R
      rw [if_neg hi]
      exact ha₁ i
  choose w hwu hw using fun i => exists_isUnit_gradingProj_eq_mul ER hER' (hu i) (hcast i)
  set ξ' : Fin m → R := fun i => ξ i * w i
  have hξ'w : ∀ i, ξ' i ∈ weightSpace ER (a i) := fun i => by
    change ξ i * w i ∈ _
    rw [← hw i]
    exact gradingProj_mem ER hpowR (a i) (ξ i)
  have hm' : maximalIdeal R = Ideal.span (insert t (Set.range ξ')) := by
    rw [span_insert_range_mul_eq t ξ w hwu, hm]
  have hnot := notMem_span_range_sup_sq ξ' t hm'.symm (ringKrullDim_eq hA)
  obtain ⟨a₀, t', ht'w, hm''⟩ := exists_weightSpace_span_eq ER hpowR hEm ξ' t hm' hnot
  -- The values and the field elements.
  have hval : ∀ i, V.valuation (ξ' i : K) = V.valuation (ξ i : K) := fun i => by
    change V.valuation ((ξ i : K) * (w i : K)) = _
    rw [map_mul, hA.isState.valuation_eq_one_of_isUnit (hwu i), mul_one]
  have hξ'0 : ∀ i, (ξ' i : K) ≠ 0 := fun i => by
    change (ξ i : K) * (w i : K) ≠ 0
    exact mul_ne_zero (hξ0 i) (by simpa using (hwu i).ne_zero)
  have hfree' : HasFreeValues V (fun i => (ξ' i : K)) :=
    hasFreeValues_of_valuation_eq hA.hasFreeValues hval
  set s : K := ξ' i₁
  have hs0 : s ≠ 0 := hξ'0 i₁
  have hs1 : ER (ξ' i₁) = ξ' i₁ := by
    have h := hξ'w i₁
    rw [mem_weightSpace, ha1, ZMod.cast_one', one_mul] at h
    exact h
  have hEs : E s = s := congrArg Subtype.val hs1
  set x : Fin m → R := caseTwoMonomial ξ' a i₁
  set ts : R := t' * ξ' i₁ ^ (-a₀).val
  have hxF : ∀ i, (x i : K) ∈ F := fun i =>
    mem_of_apply_eq_zero hF E hEF hθ (congrArg Subtype.val (apply_caseTwoMonomial_eq_zero ER hξ'w ha1 i))
  have htsF : (ts : K) ∈ F :=
    mem_of_apply_eq_zero hF E hEF hθ (congrArg Subtype.val (apply_mul_pow_val_neg_eq_zero ER ht'w (by rw [← ha1]; exact hξ'w i₁)))
  have hsF : s ∉ F := fun h => hs0 (by rw [← hEs]; exact hEF _ h)
  have hxK : ∀ i, (x i : K) = if i = i₁ then s ^ p else (ξ' i : K) * s ^ (-a i).val := by
    intro i
    change ((if i = i₁ then ξ' i₁ ^ p else ξ' i * ξ' i₁ ^ (-a i).val : R) : K) = _
    split_ifs <;> simp [s]
  have htsK : (ts : K) = (t' : K) * s ^ (-a₀).val := by simp [ts, s]
  have hx0 : ∀ i, (x i : K) ≠ 0 := fun i => by
    rw [hxK]
    split_ifs
    · exact pow_ne_zero _ hs0
    · exact mul_ne_zero (hξ'0 i) (pow_ne_zero _ hs0)
  -- The values of the monomials are free.
  have hfreex : HasFreeValues V (fun i => (x i : K)) := by
    rw [T3InseparableBase.hasFreeValues_iff' hx0]
    rw [T3InseparableBase.hasFreeValues_iff' hξ'0] at hfree'
    have h := linearIndependent_caseTwoValues hfree' i₁ (fun i => ((-a i).val : ℤ))
      (q := (p : ℤ)) (by exact_mod_cast hp.out.ne_zero)
    convert h using 2 with i
    split_ifs with hi
    · have e : Units.mk0 (x i : K) (hx0 i) = Units.mk0 s hs0 ^ p := by
        ext
        rw [hxK, if_pos hi]
        rfl
      rw [e, T3InseparableBase.addValue_pow, natCast_zsmul]
    · have e : Units.mk0 (x i : K) (hx0 i) =
          Units.mk0 (ξ' i : K) (hξ'0 i) * Units.mk0 s hs0 ^ (-a i).val := by
        ext
        rw [hxK, if_neg hi]
        rfl
      rw [e, T3InseparableBase.addValue_mul, T3InseparableBase.addValue_pow, natCast_zsmul]
  -- The fields.
  set S : Finset R := insert t' (Finset.univ.image ξ')
  have hS : Ideal.span (S : Set R) = maximalIdeal R := by
    rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ, hm'']
  set E1 := adjoin k (insert (t' : K) (Set.range fun i => (ξ' i : K)))
  have hSE : ∀ s ∈ S, (s : K) ∈ E1 := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact subset_adjoin k _ (Set.mem_insert _ _)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      exact subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hlt : ∀ s ∈ S, V.valuation (s : K) < 1 := fun s hs => by
    refine hdom s fun hu => ?_
    have hsm : s ∈ maximalIdeal R := by
      rw [← hS]
      exact Ideal.subset_span hs
    exact (mem_maximalIdeal _).mp hsm hu
  have : Algebra.IsSeparable E1 K := T7GoodRing.isSeparable_of_span_eq hres hS E1 hSE
  have hd := denseSubfield_of_span_eq hV hmem hres ⟨t', Finset.mem_insert_self _ _⟩ hS hlt E1 hSE
  set E0 := adjoin k (insert (ts : K) (Set.range fun i => (x i : K)))
  have hxE0 : ∀ i, (x i : K) ∈ E0 := fun i => subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have htsE0 : (ts : K) ∈ E0 := subset_adjoin k _ (Set.mem_insert _ _)
  have hx1 : (x i₁ : K) = s ^ p := by rw [hxK, if_pos rfl]
  -- Each `ξ'_i` and `t'` is a monomial of `E0` divided by a power of `s`.
  have hmono : ∀ y ∈ insert (t' : K) (Set.range fun i => (ξ' i : K)),
      y = s ∨ ∃ n : ℕ, y * s ^ n ∈ E0 := by
    rintro y (rfl | ⟨i, rfl⟩)
    · exact Or.inr ⟨(-a₀).val, htsK ▸ htsE0⟩
    · by_cases hi : i = i₁
      · subst hi
        exact Or.inl rfl
      · refine Or.inr ⟨(-a i).val, ?_⟩
        have := hxE0 i
        rwa [hxK, if_neg hi] at this
  refine hasRationalHenselianSubfield_of_descent hW hF hxF htsF hx0 hfreex hsF E1 ?_ ?_ hd
  · refine adjoin_le_iff.mpr fun y hy => ?_
    set Z := adjoin k (insert s (E0 : Set K))
    have hsZ : s ∈ Z := subset_adjoin k _ (Set.mem_insert _ _)
    rcases hmono y hy with rfl | ⟨n, hn⟩
    · exact hsZ
    · have hyZ : y * s ^ n ∈ Z := subset_adjoin k _ (Set.mem_insert_of_mem _ hn)
      have e : y = y * s ^ n * (s ^ n)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs0), mul_one]
      rw [e]
      exact mul_mem hyZ (inv_mem (pow_mem hsZ n))
  · have hle : E1 ≤ powPreimage p E0 := by
      refine adjoin_le_iff.mpr fun y hy => ?_
      rw [SetLike.mem_coe, mem_powPreimage]
      rcases hmono y hy with rfl | ⟨n, hn⟩
      · rw [← hx1]
        exact hxE0 i₁
      · have e : y ^ p = (y * s ^ n) ^ p * ((x i₁ : K) ^ n)⁻¹ := by
          rw [hx1, mul_pow, ← pow_mul, ← pow_mul, mul_comm n p, mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hs0)), mul_one]
        rw [e]
        exact mul_mem (pow_mem hn p) (inv_mem (pow_mem (hxE0 i₁) n))
    exact fun c hc => mem_powPreimage.mp (hle hc)

/-- **Theorem 6.7.4: from a good ring to HR.** Volume 9, Theorem 6.7.4 of the handbook, with Proposition 7.5.34 and Lemma 7.5.7 (the main route, Steps 4 to 8). Let `V` have rank 1, with residue field `k`, and let `W` extend `V` to `Ω`. Let `R` be a good ring for `V` with parameters `ξ_1, ..., ξ_m` and `t`. Let `K/F` be a step of degree `p`, and let `D` be a derivation of `K` that kills `F`, with `J_R(D) = R`. Then HR(`F`) holds: there are `x_1, ..., x_m, t ∈ F` with free values such that `F` lies in the henselization of `k(x, t)`.

The derivation maps `R` into `R` (Lemma 6.7.3). If `D t` generates `J_R(D)`, then Case 1 applies to `E = D / D t`. If not, some `D ξ_(i_1) / ξ_(i_1)` generates `J_R(D)`, and Case 2 applies to `E = (ξ_(i_1) / D ξ_(i_1)) D`. -/
theorem hasRationalHenselianSubfield_of_isGoodRing (hW : W.comap (algebraMap K Ω) = V)
    (hV : ringKrullDim V = 1) [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (ResidueField V))) {R : Subalgebra k K}
    {ξ : Fin m → R} {t : R} (hA : IsGoodRing V R ξ t) (hF : IsPStep F K p)
    (D : Derivation k K K) (hDF : ∀ c ∈ F, D c = 0)
    (hJ : logModule R D (fun i => (ξ i : K)) t = Submodule.span R {1}) :
    HasRationalHenselianSubfield m k F (V.comap (algebraMap F K)) W := by
  classical
  obtain ⟨hreg, hess, hfr, -, -, -, -, -, -⟩ := id hA
  have := hreg
  have := hess
  have hresR := T7GoodRing.IsGoodRing.exists_sub_mem_maximalIdeal hres hA
  have hm := span_eq_maximalIdeal hA
  have hξ0 : ∀ i, (ξ i : K) ≠ 0 := hA.coe_ne_zero
  have hsmul : ∀ f : K, ∀ c ∈ F, (f • D) c = 0 := fun f c hc => by
    rw [Derivation.smul_apply, hDF c hc, smul_zero]
  have hone : (Submodule.span R {(1 : K)}) ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]
    exact one_ne_zero
  by_cases hcase : logModule R D (fun i => (ξ i : K)) t = Submodule.span R {D t}
  · have ht0 : D t ≠ 0 := by
      intro h
      rw [h, Submodule.span_singleton_eq_bot.mpr rfl, hJ] at hcase
      exact hone hcase
    obtain ⟨hJ1, hEt⟩ := caseOne_normalForm R D _ _ hcase ht0
    exact caseOne hW hV hresR hA hF _ (hsmul _)
      (apply_mem_of_logModule_eq hξ0 hm hresR _ hJ1) (exists_apply_eq_mul hξ0 _ hJ1) hEt
  · obtain ⟨o, ho⟩ := exists_span_range_eq_span_singleton (R := R)
      (logGen D (fun i => (ξ i : K)) t) hJ
    cases o with
    | none => exact (hcase ho).elim
    | some i₁ =>
      change logModule R D (fun i => (ξ i : K)) t =
        Submodule.span R {D (ξ i₁) / ξ i₁} at ho
      have hD1 : D (ξ i₁) ≠ 0 := by
        intro h
        rw [h, zero_div, Submodule.span_singleton_eq_bot.mpr rfl, hJ] at ho
        exact hone ho
      obtain ⟨hJ1, hE1⟩ := caseTwo_normalForm R D _ _ (hξ0 i₁) hD1 ho
      obtain ⟨b, hbm, hb⟩ := caseTwo_apply_mem_maximalIdeal R D _ _
        (div_ne_zero (hξ0 i₁) hD1) hJ1 hcase
      exact caseTwo hW hV hresR hA hF _ (hsmul _)
        (apply_mem_of_logModule_eq hξ0 hm hresR _ hJ1) (exists_apply_eq_mul hξ0 _ hJ1) i₁ hE1
        ⟨b, hbm, hb⟩

end GoodRing

end T3GoodRingStep

end Singularity
