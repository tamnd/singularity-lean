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
          pow_le_of_le_one zero_le (hbc.le.trans hy'1) hp.out.ne_zero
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

end T3GoodRingStep

end Singularity
