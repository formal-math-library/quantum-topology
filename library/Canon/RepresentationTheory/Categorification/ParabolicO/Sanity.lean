import Canon.Lemmas.ComplementaryLemmas.EnrightSheltonGlOne
import Canon.RepresentationTheory.Categorification.ParabolicO
import Mathlib.CategoryTheory.Adjunction.Unique

universe u

open CategoryTheory TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ArikiKoikeAlgebra

variable {R : Type*} [CommRing R]

/-- Level one, rank one: the cyclotomic relation forces `T_0 = Q_0`.
Catalogue: qt-def-ariki-koike-algebra. -/
theorem gen_zero_eq_of_rank_one (q a : R) :
    gen q ![a] 1 0 = algebraMap R (ArikiKoikeAlgebra R q ![a] 1) a := by
  have h := RingQuot.mkAlgHom_rel (S := R) (Rel.cyclotomic (q := q) (Q := ![a]) (n := 1) 0 rfl)
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, map_sub,
    AlgHom.commutes, map_zero, Matrix.cons_val_zero] at h
  simp only [gen, zero_lt_one, dite_true]
  exact sub_eq_zero.mp (by simpa using h)

/-- The sign character: `T_0 ↦ Q_0`, `T_i ↦ -1` (`i ≥ 1`) is an algebra map to `R`.
Catalogue: qt-def-ariki-koike-algebra. -/
theorem exists_signCharacter (q : R) {r : ℕ} (Q : Fin (r + 1) → R) (n : ℕ) :
    ∃ φ : ArikiKoikeAlgebra R q Q n →ₐ[R] R, ∀ i : Fin n,
      φ (RingQuot.mkAlgHom R _ (FreeAlgebra.ι R i)) = if i.val = 0 then Q 0 else -1 := by
  classical
  let χ : Fin n → R := fun i => if i.val = 0 then Q 0 else -1
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R χ, ?_⟩, fun i => ?_⟩
  · intro x y h
    cases h with
    | cyclotomic i hi =>
      rw [map_list_prod, List.map_ofFn, List.prod_ofFn, map_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [χ, hi])
    | quadratic i hi => simp [χ, hi]
    | fourBraid i j hi hj => simp only [map_mul, FreeAlgebra.lift_ι_apply]; ring
    | braid i j hi hj =>
      have hj0 : (j : ℕ) ≠ 0 := by omega
      simp [χ, hi, hj0]
    | comm i j h => simp only [map_mul, FreeAlgebra.lift_ι_apply]; ring
  · simp [χ, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `x_{(2)} = 1 + T_1` is a `q`-symmetriser: `T_1 x = q x`.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
theorem gen_mul_blockSum_two (q : R) {r : ℕ} (Q : Fin r → R) :
    gen q Q 2 1 * blockSum q Q 2 0 2 = q • blockSum q Q 2 0 2 := by
  have h :=
    RingQuot.mkAlgHom_rel (S := R) (Rel.quadratic (q := q) (Q := Q) (n := 2) 1 (by decide))
  have hb : blockSum q Q 2 0 2 = 1 + gen q Q 2 1 := by
    simp [blockSum, List.range_succ]
  set T := gen q Q 2 1 with hT
  have hT' : T = RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (1 : Fin 2)) := by
    simp [hT, gen]
  rw [map_mul, map_sub, map_add, map_one, AlgHom.commutes, map_zero, ← hT'] at h
  have h2 : T * T + T = algebraMap R _ q * T + algebraMap R _ q := by
    have := h; rw [sub_mul, mul_add, mul_add, mul_one, mul_one] at this
    exact (sub_eq_zero.mp this).trans (by abel)
  rw [hb, Algebra.smul_def, mul_add, mul_add, mul_one, mul_one, add_comm T, h2, add_comm]

/-- Level two, `λ = ((1), ∅)`: `T_0` acts on `m_λ = T_0 - Q_1` by `Q_0`.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
theorem gen_zero_mul_permutationElement (q : Rˣ) (Q : Fin 2 → R) :
    gen (q : R) Q 1 0 * permutationElement q Q 1 ![[1], []] =
      Q 0 • permutationElement q Q 1 ![[1], []] := by
  have h :=
    RingQuot.mkAlgHom_rel (S := R) (Rel.cyclotomic (q := (q : R)) (Q := Q) (n := 1) 0 rfl)
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, map_sub,
    AlgHom.commutes, map_mul, map_zero] at h
  have hg : gen (q : R) Q 1 0 = RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (0 : Fin 1)) := by
    simp [gen]
  simp [permutationElement, youngSum, blockSum, jucysMurphy, List.ofFn_succ, List.range_succ]
  rw [hg, Algebra.smul_def, ← sub_eq_zero, ← sub_mul]
  simpa [Fin.succ_zero_eq_one] using h

/-- Degenerate case: for `Λ = ∅`, `S(∅) = End_H(0)` is the zero ring.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
theorem cyclotomicQSchurAlgebra_empty (q : Rˣ) {r : ℕ} (Q : Fin r → R) (n : ℕ) :
    Subsingleton (CyclotomicQSchurAlgebra q Q n ∅) :=
  ⟨fun f g => LinearMap.ext fun x => funext fun lam => (Finset.notMem_empty lam.1 lam.2).elim⟩

/-- Structural lemma: `S(Λ)` is a ring and an `R`-algebra (both instances are found by instance
search).
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
theorem cyclotomicQSchurAlgebra_ring_algebra (q : Rˣ) {r : ℕ} (Q : Fin r → R) (n : ℕ)
    (Λ : Finset (Fin r → List ℕ)) :
    Nonempty (Ring (CyclotomicQSchurAlgebra q Q n Λ)) ∧
      Nonempty (Algebra R (CyclotomicQSchurAlgebra q Q n Λ)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

end ArikiKoikeAlgebra

/-- Level one, `λ = ω_i` (`α = δ_i`), one strand: the cyclotomic relation forces `X_1 = ζ^i`.
Catalogue: qt-def-ariki-koike-algebra. -/
theorem CyclotomicAffineHecke.X_eq_of_single (k : Type*) [CommRing k] (ζ : kˣ) (i : ℤ) :
    ((AffineHecke.Cyclotomic.X k ζ _ (0 : Fin 1) :
      (CyclotomicAffineHecke k ζ (Finsupp.single i 1) 1)ˣ) : CyclotomicAffineHecke k ζ
        (Finsupp.single i 1) 1) = algebraMap k _ ((ζ ^ i : kˣ) : k) := by
  have h := RingQuot.mkAlgHom_rel k (AffineHecke.Cyclotomic.Rel.cyc
    (q := ζ) (d := (Finsupp.single i 1).mapDomain fun j => ζ ^ j) (0 : Fin 1) rfl)
  have hp : ((Finsupp.single i 1).mapDomain fun j => ζ ^ j).prod
      (fun c m => (Polynomial.X - Polynomial.C (c : k)) ^ m) =
        Polynomial.X - Polynomial.C ((ζ ^ i : kˣ) : k) := by
    rw [Finsupp.mapDomain_single, Finsupp.prod_single_index (by rw [pow_zero]), pow_one]
  rw [hp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_sub, AlgHom.commutes,
    map_zero] at h
  exact sub_eq_zero.mp h

/-- Degenerate form, `λ = ω_i` (`α = δ_i`), one strand: the cyclotomic relation forces
`X_1 = ζ + i`.
Catalogue: qt-def-ariki-koike-algebra. -/
theorem DegenerateCyclotomicAffineHecke.X_eq_of_single (k : Type*) [CommRing k] (ζ i : ℤ) :
    (RingQuot.mkAlgHom k _ (DegenerateAffineHecke.X k (0 : Fin 1)) :
      DegenerateCyclotomicAffineHecke k ζ (Finsupp.single i 1) 1) =
        algebraMap k _ ((ζ + i : ℤ) : k) := by
  have h := RingQuot.mkAlgHom_rel k (s := fun a b : DegenerateAffineHecke k 1 =>
    (∃ a₀ : Fin 1, a₀.1 = 0 ∧ a = Polynomial.aeval (DegenerateAffineHecke.X k a₀)
      (DegenerateAffineHecke.cyclotomicPoly k
        ((Finsupp.single i 1).mapDomain fun j => ((ζ + j : ℤ) : k)))) ∧ b = 0)
    ⟨⟨0, rfl, rfl⟩, rfl⟩
  have hp : Polynomial.aeval (DegenerateAffineHecke.X k (0 : Fin 1))
      (DegenerateAffineHecke.cyclotomicPoly k
        ((Finsupp.single i 1).mapDomain fun j => ((ζ + j : ℤ) : k))) =
        DegenerateAffineHecke.X k 0 - algebraMap k _ ((ζ + i : ℤ) : k) := by
    rw [DegenerateAffineHecke.cyclotomicPoly, Finsupp.mapDomain_single,
      Finsupp.prod_single_index (by rw [pow_zero]), pow_one, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C]
  rw [hp, map_sub, AlgHom.commutes, map_zero] at h
  exact sub_eq_zero.mp h

namespace Pyramid

/-- Structural lemma: in the pyramid `[1, …, 1]` box `i` lies in column `i`.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem columnOf_replicate_one (N : ℕ) (i : Fin N) :
    Pyramid.columnOf (List.replicate N 1) i = i := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨m, rfl⟩ : ∃ m, N = i + m := ⟨N - i, by omega⟩
  simp only [Pyramid.columnOf, Pyramid.colStart, List.length_replicate, List.take_replicate,
    List.sum_replicate, smul_eq_mul, mul_one]
  rw [List.range_add, List.filter_append, List.length_append,
    List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.length_range, List.length_nil,
    add_zero]
  · intro c hc
    simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨c, -, rfl⟩ := hc
    simp only [decide_eq_true_eq, not_le]
    omega
  · intro c hc
    simp only [List.mem_range] at hc
    simp only [decide_eq_true_eq]
    omega

/-- For `ℓ = 1`, `λ₁ = ω_k`: the tableaux for one column are the column-strict ones in
`[1,n]`, the labels of `O^p_n` (Corollary 9.10).
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem isSemistandardInBlocks_single (k n : ℕ) (a : ℕ → ℤ) :
    IsSemistandardInBlocks [[k]] n a ↔ IsColumnStrict [k] a ∧ ∀ i < k, 1 ≤ a i ∧ a i ≤ n := by
  refine ⟨fun h => ⟨by simpa using h.1, by simpa using h.2.1⟩,
    fun h => ⟨by simpa using h.1, by simpa using h.2, fun c s _ hs => ?_⟩⟩
  simp at hs

/-- Non-instance: reading `(2, 1)` on one Young diagram `2ω₁` is not semi-standard.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem not_isSemistandardInBlocks_row :
    ¬ IsSemistandardInBlocks [[1, 1]] 2 (fun i => if i = 0 then 2 else 1) := by
  intro h
  have := h.2.2 0 0 (by decide) (by decide)
  simp [colStart] at this

/-- The same reading on two diagrams `ω₁, ω₁` is allowed: rows are compared inside blocks only.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem isSemistandardInBlocks_two_blocks :
    IsSemistandardInBlocks [[1], [1]] 2 (fun i => if i = 0 then 2 else 1) := by
  refine ⟨fun c r hr => ?_, fun i hi => ?_, fun c s hc hs => ?_⟩
  · rcases c with _ | _ | c <;> simp at hr
  · simp at hi
    interval_cases i <;> simp
  · rcases c with _ | c
    · exact (hc (by decide)).elim
    · simp at hs

/-- `ζ` on the ground state of `π = [2,1]`: deleting the height-2 column leaves the entry `1`.
Catalogue: qt-def-enright-shelton-equivalence. -/
theorem removeColumn_groundState :
    removeColumn [2, 1] 0 (fun i => if i = 0 then 2 else 1) 0 = 1 := by
  decide

/-- Deleting the second column of `[1,2]` keeps the first box.
Catalogue: qt-def-enright-shelton-equivalence. -/
theorem removeColumn_second :
    removeColumn [1, 2] 1 (fun i => if i = 0 then 1 else if i = 1 then 2 else 1) 0 = 1 := by
  decide

/-- Merging: the two columns of `[1,1]` become one of height `2`; merging columns `1, 2` of
`[2,1,1,3]` gives `[2,2,3]`; merging the last column with nothing keeps its height.
Catalogue: qt-def-the-es-cup-functor-k-and-the-es-cap-functor-t. -/
theorem mergeColumns_small :
    mergeColumns [1, 1] 0 = [2] ∧ mergeColumns [2, 1, 1, 3] 1 = [2, 2, 3] ∧
      mergeColumns [2, 1] 1 = [2, 1] := by
  decide

end Pyramid

namespace ModuleCat

section Induction

variable {K : Type u} [Field K] {A B : Type u} [Ring A] [Ring B] [Algebra K A] [Algebra K B]

open scoped ModuleCat

/-- Structural lemma: in `B ⊗_A M`, `f(a) ⊗ m = 1 ⊗ a m`.
Catalogue: qt-def-parabolic-induction-functor-category-o. -/
theorem induction_tmul (f : A →ₐ[K] B) (M : ModuleCat.{u} A) (a : A) (m : M) :
    (Submodule.Quotient.mk (f a ⊗ₜ[K] m) : (inductionFunctor f).obj M) =
      Submodule.Quotient.mk ((1 : B) ⊗ₜ[K] (a • m)) :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨(a, m), rfl⟩)

/-- Degenerate case: inducing the zero module gives the zero module.
Catalogue: qt-def-parabolic-induction-functor-category-o. -/
theorem inductionFunctor_zero (f : A →ₐ[K] B) :
    Subsingleton ((inductionFunctor f).obj (ModuleCat.of A PUnit)) := by
  dsimp [inductionFunctor]
  infer_instance

end Induction

section Derived

variable {A : Type u} [Ring A]

/-- Structural lemma: quasi-isomorphisms of bounded complexes in `P` become isomorphisms in
`D^b(P)`.
Catalogue: qt-def-zuckerman-functor-2. -/
theorem isIso_of_quasiIso (P : ObjectProperty (ModuleCat.{u} A))
    {X Y : (boundedComplexesIn P).FullSubcategory} (f : X ⟶ Y)
    (hf : HomologicalComplex.quasiIso _ _ ((boundedComplexesIn P).ι.map f)) :
    IsIso ((derivedW P).Q.map f) :=
  (derivedW P).Q_inverts _ hf

/-- Structural lemma: the derived Zuckerman functor `derivedZuckerman h` is left adjoint to
`derivedInclusion h`, whenever the inclusion is a right adjoint.
Catalogue: qt-def-zuckerman-functor-2. -/
theorem derivedZuckerman_adj {P P' : ObjectProperty (ModuleCat.{u} A)} (h : P' ≤ P)
    [(derivedInclusion h).IsRightAdjoint] :
    Nonempty (derivedZuckerman h ⊣ derivedInclusion h) :=
  ⟨Adjunction.ofIsRightAdjoint _⟩

/-- Exclusion: the module `ℚ` in degree `0` is not a complex with terms in the empty property.
Catalogue: qt-def-zuckerman-functor-2. -/
theorem single_not_mem_boundedComplexesIn_bot :
    ¬ boundedComplexesIn (⊥ : ObjectProperty (ModuleCat.{0} ℚ))
      ((HomologicalComplex.single (ModuleCat ℚ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of ℚ ℚ)) := by
  rintro ⟨h, -⟩
  rcases h 0 with h0 | h0
  · exact h0
  · have := (h0.of_iso (HomologicalComplex.singleObjXSelf _ _ _).symm)
    rw [ModuleCat.isZero_iff_subsingleton] at this
    exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

/-- For `P' = P` the forgetful functor `D^b(P) → D^b(P)` is the identity.
Catalogue: qt-def-zuckerman-functor-2. -/
theorem derivedInclusion_refl (P : ObjectProperty (ModuleCat.{u} A)) :
    derivedInclusion (le_refl P) = 𝟭 _ :=
  Localization.Construction.uniq _ _ (by
    rw [Functor.comp_id]
    exact Localization.Construction.fac _ _)

/-- For `P' = P` the forgetful functor has a left adjoint.
Catalogue: qt-def-zuckerman-functor-2. -/
instance derivedInclusion_refl_isRightAdjoint (P : ObjectProperty (ModuleCat.{u} A)) :
    (derivedInclusion (le_refl P)).IsRightAdjoint := by
  rw [derivedInclusion_refl]
  infer_instance

/-- Degenerate case: for `P' = P` the Zuckerman functor is the identity.
Catalogue: qt-def-zuckerman-functor-2. -/
theorem derivedZuckerman_refl (P : ObjectProperty (ModuleCat.{u} A)) :
    Nonempty (derivedZuckerman (le_refl P) ≅ 𝟭 _) :=
  ⟨(Adjunction.ofIsRightAdjoint (derivedInclusion (le_refl P))).leftAdjointUniq
    (by rw [derivedInclusion_refl]; exact Adjunction.id)⟩

end Derived

end ModuleCat

namespace ComplementaryLemmas

open ModuleCat (BoundedDerived boundedComplexesIn derivedW)

variable {A B : Type u} [Ring A] [Ring B] {P : ObjectProperty (ModuleCat.{u} A)}

/-- A functor on `D^b(P)` is determined by its values on the complexes of objects of `P`, natural
isomorphisms included, when `P` holds for the zero modules. -/
theorem nonempty_iso_of_toBoundedDerived {D : Type*} [Category D]
    (hP : ∀ M, Limits.IsZero M → P M) {F G : BoundedDerived P ⥤ D}
    (e : toBoundedDerived P ⋙ F ≅ toBoundedDerived P ⋙ G) : Nonempty (F ≅ G) := by
  let L : (boundedComplexes P).FullSubcategory ⥤ (boundedComplexesIn P).FullSubcategory :=
    (boundedComplexesIn P).lift ((boundedComplexes P).ι ⋙ P.ι.mapHomologicalComplex _) fun C =>
      ⟨fun i => .inl (C.obj.X i).property, C.property.imp fun _ h => h.imp fun _ h i hi =>
        P.ι.map_isZero (h i hi)⟩
  have : L.EssSurj := ⟨fun C => by
    have h (i : ℤ) : P (C.obj.X i) := (C.property.1 i).elim id (hP _)
    let K : CochainComplex P.FullSubcategory ℤ :=
      { X := fun i => ⟨C.obj.X i, h i⟩
        d := fun i j => ObjectProperty.homMk (C.obj.d i j)
        shape := fun i j hij => by ext1; exact C.obj.shape i j hij
        d_comp_d' := fun i j k _ _ => by ext1; exact C.obj.d_comp_d i j k }
    refine ⟨⟨K, C.property.2.imp fun _ h => h.imp fun _ h i hi => ?_⟩,
      ⟨(boundedComplexesIn P).isoMk (HomologicalComplex.Hom.isoOfComponents fun i => Iso.refl _)⟩⟩
    exact Limits.IsZero.of_full_of_faithful_of_isZero P.ι _ (h i hi)⟩
  have : L.Faithful := Functor.Faithful.of_comp_iso ((boundedComplexesIn P).liftCompιIso _ _)
  have : L.Full :=
    Functor.Full.of_comp_faithful_iso ((boundedComplexesIn P).liftCompιIso _ _)
  have : L.IsEquivalence := { }
  let e' : L ⋙ (derivedW P).Q ⋙ F ≅ L ⋙ (derivedW P).Q ⋙ G := e
  let e'' : (derivedW P).Q ⋙ F ≅ (derivedW P).Q ⋙ G :=
    ((Functor.whiskeringLeft _ _ _).obj L).preimageIso e'
  exact ⟨Localization.liftNatIso (derivedW P).Q (derivedW P) _ _ F G e''⟩

/-- Isomorphic functors act on complexes by isomorphic functors. -/
noncomputable def mapBoundedComplexesIso {P' : ObjectProperty (ModuleCat.{u} B)}
    {E E' : P.FullSubcategory ⥤ P'.FullSubcategory} [E.PreservesZeroMorphisms]
    [E'.PreservesZeroMorphisms] (e : E ≅ E') : mapBoundedComplexes E ≅ mapBoundedComplexes E' :=
  NatIso.ofComponents (fun C => (boundedComplexes P').isoMk
    ((NatIso.mapHomologicalComplex e _).app C.obj)) fun f => by
      ext1
      exact (NatIso.mapHomologicalComplex e _).hom.naturality f.hom

/-- The identity functor acts on complexes by the identity functor. -/
noncomputable def mapBoundedComplexesId : mapBoundedComplexes (𝟭 P.FullSubcategory) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun C => (boundedComplexes P).isoMk
    ((Functor.mapHomologicalComplexIdIso P.FullSubcategory _).app C.obj)) fun f => by
      ext1
      exact (Functor.mapHomologicalComplexIdIso P.FullSubcategory _).hom.naturality f.hom

section Block

open UniversalEnvelopingAlgebra

open scoped ModuleCat

variable {K : Type u} [Field K]

/-- The zero modules lie in every block. -/
theorem glBlock_of_isZero (N : ℕ) (π : List ℕ)
    (θ : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K))))
    (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)))
    (hM : Limits.IsZero M) : glBlock K N π θ M := by
  have := ModuleCat.subsingleton_of_isZero hM
  have hf (𝔭 : LieSubalgebra K (Matrix (Fin N) (Fin N) K)) : IsLocallyFinite M 𝔭 := fun m =>
    ⟨⊥, by rw [Subsingleton.elim m 0]; exact zero_mem _, inferInstance, fun _ _ v _ => by
      rw [Subsingleton.elim (_ • v) 0]; exact zero_mem _⟩
  exact ⟨⟨⟨inferInstance, Subsingleton.elim _ _, hf _⟩, hf _⟩, Subsingleton.elim _ _⟩

/-- The equivalence of derived categories is determined by the equivalence of blocks. -/
theorem enrightShelton_equiv_unique {N N' k n : ℕ} {π : List ℕ}
    (ζ ζ' : EnrightSheltonEquivalence K N N' π k n)
    (e : ζ.blockEquiv.functor ≅ ζ'.blockEquiv.functor) :
    Nonempty (ζ.equiv.functor ≅ ζ'.equiv.functor) := by
  obtain ⟨a⟩ := ζ.equiv_complex
  obtain ⟨b⟩ := ζ'.equiv_complex
  exact nonempty_iso_of_toBoundedDerived (glBlock_of_isZero N π _)
    (a ≪≫ Functor.isoWhiskerRight (mapBoundedComplexesIso e) _ ≪≫ b.symm)

/-- On a module in degree `j` the equivalence of derived categories is that of blocks, and the
degree stays: no two degrees are exchanged. -/
theorem enrightShelton_single {N N' k n : ℕ} {π : List ℕ}
    (ζ : EnrightSheltonEquivalence K N N' π k n)
    (M : (glBlock K N π (glTruncationIdeal K N n)).FullSubcategory) (j : ℤ) (hM) (hM') :
    Nonempty (ζ.equiv.functor.obj ((derivedW _).Q.obj
        ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj M.obj, hM⟩) ≅
      (derivedW _).Q.obj ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj
        (ζ.blockEquiv.functor.obj M).obj, hM'⟩) := by
  have h0 (N : ℕ) (π : List ℕ) (θ) : Limits.HasZeroObject (glBlock K N π θ).FullSubcategory :=
    have : (glBlock K N π θ).ContainsZero := ⟨⟨_, Limits.isZero_zero _,
      glBlock_of_isZero N π θ _ (Limits.isZero_zero _)⟩⟩
    inferInstance
  have := h0 N π (glTruncationIdeal K N n)
  have := h0 N' (π.eraseIdx k) (glTruncationIdeal K N' n)
  obtain ⟨a⟩ := ζ.equiv_complex
  have hb : boundedComplexes (glBlock K N π (glTruncationIdeal K N n))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj M) :=
    ⟨j, j, fun i hi => HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩
  refine ⟨ζ.equiv.functor.mapIso ?_ ≪≫ a.app ⟨_, hb⟩ ≪≫ ?_⟩
  · exact (derivedW _).Q.mapIso ((boundedComplexesIn _).isoMk
      ((HomologicalComplex.singleMapHomologicalComplex (ObjectProperty.ι _)
        (ComplexShape.up ℤ) j).app M).symm)
  · exact (derivedW _).Q.mapIso ((boundedComplexesIn _).isoMk
      ((Functor.mapHomologicalComplex (ObjectProperty.ι _) _).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex ζ.blockEquiv.functor
          (ComplexShape.up ℤ) j).app M) ≪≫
        (HomologicalComplex.singleMapHomologicalComplex (ObjectProperty.ι _)
          (ComplexShape.up ℤ) j).app (ζ.blockEquiv.functor.obj M)))

/-- An endomorphism of a module in the block is multiplication by `c` if and only if its image under
the equivalence is. -/
theorem enrightShelton_map_eq_smul_iff {N N' k n : ℕ} {π : List ℕ}
    (ζ : EnrightSheltonEquivalence K N N' π k n)
    {M : (glBlock K N π (glTruncationIdeal K N n)).FullSubcategory} (f : M ⟶ M) (c : K) :
    ζ.blockEquiv.functor.map f = c • 𝟙 _ ↔ f = c • 𝟙 M := by
  have := ζ.linear
  rw [← ζ.blockEquiv.functor.map_id, ← ζ.blockEquiv.functor.map_smul]
  exact ζ.blockEquiv.functor.map_injective.eq_iff

/-- The equivalence keeps the eigenvalues of `x_1`: on `f_• M` it is multiplication by `c` if and only
if it is so on `f_• ζ(M)`. -/
theorem enrightShelton_casimir_eq_smul_iff {N N' k n : ℕ} {π : List ℕ}
    (ζ : EnrightSheltonEquivalence K N N' π k n)
    (M : (glBlock K N π (glTruncationIdeal K N n)).FullSubcategory)
    (h : glBlock K N π (glTruncationIdeal K N n) ((fBullet K N n).obj M.obj)) (c : K) :
    fBulletCasimir K N n M.obj = c • 𝟙 _ ↔
      fBulletCasimir K N' n (ζ.blockEquiv.functor.obj M).obj = c • 𝟙 _ := by
  obtain ⟨e, -, he⟩ := ζ.translation
  have h1 := enrightShelton_map_eq_smul_iff ζ (M := ⟨_, h⟩) (.mk (fBulletCasimir K N n M.obj)) c
  have h2 : fBulletCasimir K N' n (ζ.blockEquiv.functor.obj M).obj = (e M h).inv ≫
      (ζ.blockEquiv.functor.map (X := ⟨_, h⟩) (Y := ⟨_, h⟩)
        (.mk (fBulletCasimir K N n M.obj))).hom ≫ (e M h).hom := by
    rw [he M h, Iso.inv_hom_id_assoc]
  refine ⟨fun hx => ?_, fun hx => congrArg (·.hom) (h1.1 (ObjectProperty.hom_ext _ ?_))⟩
  · rw [h2, h1.2 (ObjectProperty.hom_ext _ hx)]
    change _ ≫ (c • 𝟙 _) ≫ _ = _
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
  · change _ = c • 𝟙 _
    rw [h2, Iso.inv_comp_eq, Linear.comp_smul, Category.comp_id] at hx
    rw [← cancel_mono (e M h).hom, hx, Linear.smul_comp, Category.id_comp]

/-- There is an Enright–Shelton equivalence from the block of `gl_1` to that of `gl_0`. -/
theorem nonempty_enrightShelton_glOne :
    Nonempty (EnrightSheltonEquivalence.{0} ℚ 1 0 [1] 0 1) :=
  ⟨EnrightSheltonGlOne.enrightSheltonGlOne⟩

end Block

end ComplementaryLemmas

namespace UniversalEnvelopingAlgebra

open ModuleCat (BoundedDerived boundedComplexesIn derivedInclusion derivedZuckerman)

section Induction

variable {K : Type u} [Field K]

open scoped ModuleCat

/-- In `ind M = U(𝔤) ⊗_{U(q)} π*M`, `x ⊗ m = 1 ⊗ π(x) m` for `x ∈ q`.
Catalogue: qt-def-parabolic-induction-functor-category-o. -/
theorem parabolicInduction_tmul {L l : Type u} [LieRing L] [LieAlgebra K L] [LieRing l]
    [LieAlgebra K l] (q : LieSubalgebra K L) (π : q →ₗ⁅K⁆ l)
    (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K l)) (x : q) (m : M) :
    (Submodule.Quotient.mk (ι K (x : L) ⊗ₜ[K] (show (ModuleCat.restrictScalars
        (lift K ((ι K).comp π)).toRingHom).obj M from m)) : (parabolicInduction q π).obj M) =
      Submodule.Quotient.mk ((1 : UniversalEnvelopingAlgebra K L) ⊗ₜ[K]
        (show (ModuleCat.restrictScalars (lift K ((ι K).comp π)).toRingHom).obj M from
          ι K (π x) • m)) := by
  rw [show ι K (π x) = lift K ((ι K).comp π) (ι K x) by
      rw [lift_ι_apply, LieHom.coe_comp, Function.comp_apply],
    show ι K (x : L) = lift K ((ι K).comp q.incl) (ι K x) by
      rw [lift_ι_apply, LieHom.coe_comp, Function.comp_apply, LieSubalgebra.coe_incl]]
  exact (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨(ι K x, m), rfl⟩)

end Induction

variable (K : Type u) [Field K]

/-- For the pyramid `[1,1]` the parabolic is the Borel: `e_01 ∈ 𝔭`.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem single_zero_one_mem_glParabolic :
    Matrix.single (0 : Fin 2) 1 (1 : K) ∈ glParabolic K 2 [1, 1] := by
  change Matrix.BlockTriangular _ _
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Pyramid.columnOf, Pyramid.colStart]

/-- For the pyramid `[1,1]`, `e_10 ∉ 𝔭` (upper, not lower, triangular).
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem single_one_zero_not_mem_glParabolic :
    Matrix.single (1 : Fin 2) 0 (1 : K) ∉ glParabolic K 2 [1, 1] := by
  intro h
  have := (show Matrix.BlockTriangular _ _ from h) (i := 1) (j := 0)
    (by simp [Pyramid.columnOf, Pyramid.colStart]; exact ⟨0, zero_le_one, rfl⟩)
  simp at this

/-- The zero module, as an object of `O^𝔭`.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
def zeroParabolicO {l : Type u} [LieRing l] [LieAlgebra K l]
    (𝔥 𝔟 𝔭 : LieSubalgebra K l) : ParabolicCategoryO.{u, u, u} 𝔥 𝔟 𝔭 :=
  ⟨ModuleCat.of _ PUnit, ⟨inferInstance, Subsingleton.elim _ _,
    fun _ => ⟨⊤, trivial, inferInstance, fun _ _ _ _ => trivial⟩⟩,
    fun _ => ⟨⊤, trivial, inferInstance, fun _ _ _ _ => trivial⟩⟩

/-- Degenerate case: the zero module lies in `O^p_λ` (presented by empty sums, `k = m = 0`).
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem parabolicOLambda_zero (lams : List (List ℕ)) (n : ℕ) :
    parabolicOLambda K lams n (zeroParabolicO K _ _ _) :=
  ⟨0, 0, finZeroElim, finZeroElim, finZeroElim, finZeroElim, 0, 0,
    fun _ => ⟨0, rfl⟩, by
      ext x
      simp only [LinearMap.mem_range, LinearMap.zero_apply, LinearMap.mem_ker, iff_true]
      exact ⟨0, Subsingleton.elim _ _⟩⟩

/-- Exclusion: for `λ = (ω_1)` and `n = 0`, `O^p_λ` contains only zero modules (no tableau has
entries in `[1,0]`, so the presentation has no projectives).
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem subsingleton_of_parabolicOLambda_zero (M : ParabolicCategoryO.{u, u, u}
      (glCartan K [[1]].flatten.sum) (glParabolic K _ (List.replicate [[1]].flatten.sum 1))
      (glParabolic K _ [[1]].flatten)) (h : parabolicOLambda K [[1]] 0 M) :
    Subsingleton M.obj := by
  obtain ⟨k, m, P, Q, hP, -, f, g, hg, -⟩ := h
  have hk : IsEmpty (Fin k) := ⟨fun i => by
    obtain ⟨-, a, ha, -⟩ := hP i
    have := ha.2.1 0 (by decide)
    omega⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨x', rfl⟩ := hg x
  obtain ⟨y', rfl⟩ := hg y
  rw [Subsingleton.elim x' y']

/-- Structural lemma: `𝔟 ⊆ gl_N` (the pyramid `[1, …, 1]`) is the upper triangular matrices.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem mem_glParabolic_replicate_iff (N : ℕ) (x : Matrix (Fin N) (Fin N) K) :
    x ∈ glParabolic K N (List.replicate N 1) ↔ ∀ i j : Fin N, j < i → x i j = 0 := by
  change Matrix.BlockTriangular _ _ ↔ _
  simp only [Matrix.BlockTriangular, Pyramid.columnOf_replicate_one, Fin.val_fin_lt]

/-- Structural lemma: `𝔥 ⊆ gl_N` is the diagonal matrices.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem mem_glCartan_iff (N : ℕ) (x : Matrix (Fin N) (Fin N) K) :
    x ∈ glCartan K N ↔ ∀ i j : Fin N, i ≠ j → x i j = 0 := by
  rw [glCartan, LieSubalgebra.mem_inf, mem_glParabolic_replicate_iff]
  change _ ∧ Matrix.BlockTriangular _ _ ↔ _
  simp only [Matrix.BlockTriangular, OrderDual.toDual_lt_toDual]
  refine ⟨fun h i j hij => ?_, fun h => ⟨fun i j hij => h i j hij.ne', fun i j hij => h i j hij.ne⟩⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact h.2 hlt
  · exact h.1 i j hlt

/-- Structural lemma: `x ∈ 𝔟` acts on the generator of `M(a)` by its character,
`Σ_i (a_i + i) x_ii`.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem glVermaModule_smul_of_mem (N : ℕ) (a : ℕ → ℤ) (x : Matrix (Fin N) (Fin N) K)
    (hx : x ∈ glParabolic K N (List.replicate N 1)) :
    ι K x • (Submodule.Quotient.mk 1 : glVermaModule K N a) =
      (∑ i : Fin N, ((a i + i : ℤ) : K) * x i i) •
        (Submodule.Quotient.mk 1 : glVermaModule K N a) := by
  classical
  let 𝔟 := glParabolic K N (List.replicate N 1)
  let l := glWeight K N a
  have hb : ∀ x : 𝔟, ∀ j k : Fin N, k < j → (x : Matrix (Fin N) (Fin N) K) j k = 0 :=
    fun x => (mem_glParabolic_replicate_iff K N _).mp x.2
  have hdiag : ∀ x : 𝔟, Matrix.diagonal (Matrix.diag (x : Matrix (Fin N) (Fin N) K)) ∈
      glCartan K N :=
    fun x => (mem_glCartan_iff K N _).mpr fun j k hjk => Matrix.diagonal_apply_ne _ hjk
  let D : 𝔟 →ₗ[K] glCartan K N :=
    { toFun := fun x => ⟨_, hdiag x⟩
      map_add' := fun x y => Subtype.ext (by
        change Matrix.diagonal ((x : Matrix (Fin N) (Fin N) K) + y).diag =
          Matrix.diagonal (x : Matrix (Fin N) (Fin N) K).diag +
            Matrix.diagonal (y : Matrix (Fin N) (Fin N) K).diag
        rw [Matrix.diag_add]
        exact (Matrix.diagonal_add _ _).symm)
      map_smul' := fun c x => Subtype.ext (by
        change Matrix.diagonal (c • (x : Matrix (Fin N) (Fin N) K)).diag =
          c • Matrix.diagonal (x : Matrix (Fin N) (Fin N) K).diag
        rw [Matrix.diag_smul, Matrix.diagonal_smul]) }
  have hmul : ∀ x y : 𝔟, ∀ j, ((x : Matrix (Fin N) (Fin N) K) * y) j j =
      (x : Matrix (Fin N) (Fin N) K) j j * (y : Matrix (Fin N) (Fin N) K) j j := by
    intro x y j
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hb x j k h, zero_mul]
      · rw [hb y k j h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hDlie : ∀ x y : 𝔟, D ⁅x, y⁆ = 0 := by
    intro x y
    have h0 : Matrix.diag ((⁅x, y⁆ : 𝔟) : Matrix (Fin N) (Fin N) K) = 0 := by
      funext j
      rw [Matrix.diag_apply, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply, hmul,
        hmul, mul_comm, sub_self, Pi.zero_apply]
    exact Subtype.ext (by
      change Matrix.diagonal _ = (0 : Matrix (Fin N) (Fin N) K)
      rw [h0]
      exact Matrix.diagonal_zero)
  let χ₀ : LieAlgebra.LieCharacter K 𝔟 :=
    { l ∘ₗ D with
      map_lie' := fun {x y} => by
        change l (D ⁅x, y⁆) = ⁅l (D x), l (D y)⁆
        rw [hDlie, map_zero, Ring.lie_def, mul_comm, sub_self] }
  have hχ₀ : ∀ h : glCartan K N, χ₀ ⟨h, inf_le_left (a := glParabolic K N (List.replicate N 1))
      h.2⟩ = l h := by
    intro h
    change l (D _) = l h
    congr 1
    refine Subtype.ext (Matrix.ext fun j k => ?_)
    by_cases hjk : j = k
    · subst hjk
      change Matrix.diagonal _ j j = _
      rw [Matrix.diagonal_apply_eq]
      rfl
    · change Matrix.diagonal _ j k = _
      rw [Matrix.diagonal_apply_ne _ hjk, (mem_glCartan_iff K N _).mp h.2 j k hjk]
  have hE : ∀ j, Matrix.single j j (1 : K) ∈ 𝔟 := fun j =>
    (mem_glParabolic_replicate_iff K N _).mpr fun r c hrc => Matrix.single_apply_of_ne _ _ _ _ _
      (fun h => hrc.ne (h.2.symm.trans h.1))
  have hES : ∀ (j) (s : 𝔟), Matrix.single j j (1 : K) * (s : Matrix (Fin N) (Fin N) K) ∈ 𝔟 :=
    fun j s => Matrix.BlockTriangular.mul (hE j) s.2
  have hkill : ∀ (χ : LieAlgebra.LieCharacter K 𝔟) (s : 𝔟),
      Matrix.diag (s : Matrix (Fin N) (Fin N) K) = 0 → χ s = 0 := by
    intro χ s hs
    have hsum : s = ∑ j, (⟨_, hES j s⟩ : 𝔟) := Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum, ← Finset.sum_mul, Matrix.sum_single_one, one_mul])
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hsj : (s : Matrix (Fin N) (Fin N) K) j j = 0 := congrFun hs j
    have hbr : (⟨_, hES j s⟩ : 𝔟) = ⁅(⟨_, hE j⟩ : 𝔟), ⟨_, hES j s⟩⁆ := Subtype.ext (by
      rw [LieSubalgebra.coe_bracket, Ring.lie_def, ← mul_assoc, Matrix.single_mul_single_same,
        Matrix.single_mul_mul_single, hsj, mul_zero, zero_mul,
        Matrix.single_zero, sub_zero, mul_one])
    rw [hbr, LieHom.map_lie, Ring.lie_def, mul_comm, sub_self]
  have hu : ∃! χ : LieAlgebra.LieCharacter K 𝔟, ∀ h : glCartan K N,
      χ ⟨h, inf_le_left (a := glParabolic K N (List.replicate N 1)) h.2⟩ = l h := by
    refine ⟨χ₀, hχ₀, fun χ hχ => LieHom.ext fun x => ?_⟩
    have hx : x = ⟨_, inf_le_left (a := glParabolic K N (List.replicate N 1)) (D x).2⟩ +
        (x - ⟨_, inf_le_left (a := glParabolic K N (List.replicate N 1)) (D x).2⟩) := by abel
    have hs : Matrix.diag ((x - ⟨_, inf_le_left (a := glParabolic K N (List.replicate N 1))
        (D x).2⟩ : 𝔟) : Matrix (Fin N) (Fin N) K) = 0 := by
      funext j
      simp [D]
    rw [hx, map_add, map_add, hkill χ _ hs, hkill χ₀ _ hs, hχ, hχ₀]
  have hext : extendCharacter (glCartan K N) 𝔟 inf_le_left l = χ₀ := by
    unfold extendCharacter
    split_ifs with h'
    · exact h'.unique h'.exists.choose_spec hχ₀
    · exact absurd hu h'
  have hl : χ₀ ⟨x, hx⟩ = ∑ i : Fin N, ((a i + i : ℤ) : K) * x i i := by
    change l (D ⟨x, hx⟩) = _
    simp [l, D, glWeight, Matrix.diagonal_apply_eq]
  change ι K x • (Submodule.Quotient.mk 1 :
      vermaModuleOfWeight (glCartan K N) 𝔟 inf_le_left l) =
    _ • (Submodule.Quotient.mk 1 : vermaModuleOfWeight (glCartan K N) 𝔟 inf_le_left l)
  rw [← hl, ← hext, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul, mul_one, Algebra.smul_def,
    mul_one]
  exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩

/-- The `ρ`-shifted weight: `e_ii` acts on the generator of `M(a)` by `a_i + i` (0-indexed).
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem glVermaModule_weight (N : ℕ) (a : ℕ → ℤ) (i : Fin N) :
    ι K (Matrix.single i i (1 : K)) • (Submodule.Quotient.mk 1 : glVermaModule K N a) =
      ((a i + i : ℤ) : K) • (Submodule.Quotient.mk 1 : glVermaModule K N a) := by
  rw [glVermaModule_smul_of_mem K N a _ ((mem_glParabolic_replicate_iff K N _).mpr
    fun r c hrc => Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hrc.ne (h.2.symm.trans h.1)))]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- For `n = 0`, `N ≥ 1`, `f_•` is zero (no tableau has entries in `[1,0]`).
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
theorem fBullet_zero_subsingleton (N : ℕ)
    (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K (Matrix (Fin (N + 1)) (Fin (N + 1)) K))) :
    Subsingleton ((fBullet K (N + 1) 0).obj M) := by
  have hθ : glTruncationIdeal K (N + 1) 0 = ⊤ := iInf_of_empty _
  have key : ∀ x : (fBullet K (N + 1) 0).obj M, x = 0 := by
    intro x
    obtain ⟨k, hk⟩ := x.2
    have h1 := hk 1 (by rw [hθ, Ideal.top_pow]; exact Submodule.mem_top)
    have h2 : x.1 = 0 := by simpa using h1
    exact Subtype.ext h2
  exact ⟨fun x y => (key x).trans (key y).symm⟩

open scoped ModuleCat in
/-- Every `Ω`-eigenvector of eigenvalue `i` in `f_• M` lies in `f_i M`.
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
theorem mem_fSummand_of_eigen (N n : ℕ) (i : ℤ)
    (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)))
    (x : primaryComponent (glTruncationIdeal K N n)
      (Bialgebra.TensorObj K (glNaturalModule K N) M))
    (hx : tensorCasimir K N (glNaturalModule K N) M ((Bialgebra.TensorObj.equiv K _ M).symm x.1) =
      (i : K) • (Bialgebra.TensorObj.equiv K _ M).symm x.1) :
    x ∈ fSummand K N n i M := by
  rw [fSummand, Submodule.mem_comap]
  refine Submodule.subset_span ⟨(Bialgebra.TensorObj.equiv K _ M).symm x.1, ?_,
    (Bialgebra.TensorObj.equiv K _ M).apply_symm_apply _⟩
  exact (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, by simp [hx]⟩

open scoped ModuleCat in
/-- The normalisation of `Ω = Σ e_ij ⊗ e_ji`: on `V ⊗ M(a)`, `N + 1 ≥ 1`,
`Ω (e_0 ⊗ m_a) = a_0 (e_0 ⊗ m_a)` (only `e_00 ⊗ e_00` survives, `e_0j`, `j ≥ 1`, killing `m_a`).
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
theorem tensorCasimir_single_zero (N : ℕ) (a : ℕ → ℤ) :
    tensorCasimir K (N + 1) (glNaturalModule K (N + 1)) (glVermaModule K (N + 1) a)
      ((show glNaturalModule K (N + 1) from Pi.single 0 1) ⊗ₜ[K]
        (Submodule.Quotient.mk 1 : glVermaModule K (N + 1) a)) =
    ((a 0 : ℤ) : K) • ((show glNaturalModule K (N + 1) from Pi.single 0 1) ⊗ₜ[K]
        (Submodule.Quotient.mk 1 : glVermaModule K (N + 1) a)) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : glNaturalModule K (N + 1),
      v = show glNaturalModule K (N + 1) from Pi.single 0 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : glVermaModule K (N + 1) a,
      m = (Submodule.Quotient.mk 1 : glVermaModule K (N + 1) a) := ⟨_, rfl⟩
  rw [← hv, ← hm]
  obtain ⟨e, he⟩ : ∃ e : Fin (N + 1) → glNaturalModule K (N + 1),
      ∀ i, e i = show glNaturalModule K (N + 1) from Pi.single i 1 :=
    ⟨fun i => Pi.single i 1, fun _ => rfl⟩
  have hv' : v = e 0 := hv.trans (he 0).symm
  have hV : ∀ (i j : Fin (N + 1)), ι K (Matrix.single i j (1 : K)) • v =
      if j = 0 then e i else 0 := by
    intro i j
    rw [he]
    subst hv
    change (lift K (AlgHom.toLieHom (Matrix.toLinAlgEquiv' : Matrix (Fin (N + 1)) (Fin (N + 1)) K
      ≃ₐ[K] ((Fin (N + 1) → K) →ₗ[K] Fin (N + 1) → K)).toAlgHom) (ι K (Matrix.single i j (1 : K))))
        (Pi.single 0 1 : Fin (N + 1) → K) = _
    rw [lift_ι_apply]
    split_ifs with hj
    · subst hj
      ext k
      simp [Matrix.toLinAlgEquiv'_apply, Matrix.single_apply, Pi.single_apply, eq_comm]
    · ext k
      simp [Matrix.toLinAlgEquiv'_apply, hj]
      rfl
  have hM : ∀ x : Fin (N + 1), ι K (Matrix.single (0 : Fin (N + 1)) x (1 : K)) • m =
      (if x = 0 then ((a 0 : ℤ) : K) else 0) • m := by
    intro x
    have hmem : Matrix.single (0 : Fin (N + 1)) x (1 : K) ∈
        glParabolic K (N + 1) (List.replicate (N + 1) 1) :=
      (mem_glParabolic_replicate_iff K _ _).mpr fun r c hrc => by
        rw [Matrix.single_apply_of_ne]
        rintro ⟨rfl, -⟩
        exact Fin.not_lt_zero _ hrc
    have hsum : ∑ k : Fin (N + 1), ((a k + k : ℤ) : K) * Matrix.single 0 x (1 : K) k k =
        if x = 0 then ((a 0 : ℤ) : K) else 0 := by
      rw [Finset.sum_eq_single (0 : Fin (N + 1)) (fun k _ hk => by simp [Ne.symm hk])
        (fun h => absurd (Finset.mem_univ _) h)]
      split_ifs with hx
      · subst hx; simp
      · simp [hx]
    have h := glVermaModule_smul_of_mem K (N + 1) a _ hmem
    rw [← hm, hsum] at h
    exact h
  simp only [tensorCasimir, LinearMap.coe_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun c _ => TensorProduct.map_tmul _ _ _ _]
  simp only [Algebra.lsmul_coe, hV]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_eq_single (0 : Fin (N + 1))
    (fun c _ hc => by rw [if_neg hc, zero_tmul]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (0 : Fin (N + 1)) (fun x _ hx => by
      rw [if_pos rfl, hM, if_neg hx, zero_smul, tmul_zero]) (fun h => absurd (Finset.mem_univ _) h),
    if_pos rfl, hM, if_pos rfl, tmul_smul, hv']
  rfl

/-- Structural lemma: `gl_1` is abelian, so `ι(x)` is central in `U(gl_1)`.
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
theorem iota_mem_center_gl_one (x : Matrix (Fin 1) (Fin 1) K) :
    ι K x ∈ Subalgebra.center K (UniversalEnvelopingAlgebra K (Matrix (Fin 1) (Fin 1) K)) := by
  have key : ∀ t : TensorAlgebra K (Matrix (Fin 1) (Fin 1) K),
      mkAlgHom K _ t * ι K x = ι K x * mkAlgHom K _ t := by
    intro t
    induction t using TensorAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _
    | ι y =>
      change ι K y * ι K x = ι K x * ι K y
      have h := (ι K).map_lie y x
      have hyx : y * x = x * y := by
        ext i j
        fin_cases i; fin_cases j
        simp [Matrix.mul_apply, mul_comm]
      rw [LieRing.of_associative_ring_bracket, hyx, sub_self, map_zero,
        LieRing.of_associative_ring_bracket] at h
      exact sub_eq_zero.mp h.symm
    | mul a c ha hc => rw [map_mul, mul_assoc, hc, ← mul_assoc, ha, mul_assoc]
    | add a c ha hc => rw [map_add, add_mul, mul_add, ha, hc]
  rw [Subalgebra.mem_center_iff]
  intro u
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom K _ t = u := RingCon.mkₐ_surjective _ u
  exact key t

/-- For `N = 1` the central character of `M(a)` contains `e_00 - a_0` (`e_00` acts on `m_a` by
`a_0`).
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
theorem glCentralCharacter_one (a : ℕ → ℤ) :
    (⟨ι K (Matrix.single 0 0 (1 : K)) - algebraMap K _ ((a 0 : ℤ) : K),
      sub_mem (iota_mem_center_gl_one K _) (Subalgebra.algebraMap_mem _ _)⟩ :
        Subalgebra.center K (UniversalEnvelopingAlgebra K (Matrix (Fin 1) (Fin 1) K))) ∈
      glCentralCharacter K 1 a := by
  change (ι K (Matrix.single 0 0 (1 : K)) - algebraMap K _ ((a 0 : ℤ) : K)) •
    (Submodule.Quotient.mk 1 : glVermaModule K 1 a) = 0
  have h := glVermaModule_weight K 1 a 0
  rw [sub_smul, algebraMap_smul, h]
  simp

/-- Merge combinatorics: for `π = [1,1]`, `O^{π'}_n` with `π' = mergeColumns π 0 = [2]` lies in
`O^π_n` (the merged parabolic `gl_2` contains the Borel), as the ES-cup functor requires.
Catalogue: qt-def-the-es-cup-functor-k-and-the-es-cap-functor-t. -/
theorem glBlock_mergeColumns_le (θ : Ideal (Subalgebra.center K
    (UniversalEnvelopingAlgebra K (Matrix (Fin 2) (Fin 2) K)))) :
    glBlock K 2 (Pyramid.mergeColumns [1, 1] 0) θ ≤ glBlock K 2 [1, 1] θ := by
  have hle : glParabolic K 2 [1, 1] ≤ glParabolic K 2 (Pyramid.mergeColumns [1, 1] 0) := by
    intro x _
    change Matrix.BlockTriangular _ _
    intro i j h
    exfalso
    fin_cases i <;> fin_cases j <;> revert h <;> decide
  rintro M ⟨⟨hO, hp⟩, hθ⟩
  refine ⟨⟨hO, fun m => ?_⟩, hθ⟩
  obtain ⟨V, hm, hV, hst⟩ := hp m
  exact ⟨V, hm, hV, fun x hx => hst x (hle hx)⟩

/-- Exclusion: no Enright–Shelton equivalence removes a column of the wrong height.
Catalogue: qt-def-enright-shelton-equivalence. -/
theorem enrightShelton_wrong_height (N N' : ℕ) :
    IsEmpty (EnrightSheltonEquivalence K N N' [2] 0 1) :=
  ⟨fun ζ => by have := ζ.hcol; simp at this⟩

/-- Exclusion: no Enright–Shelton equivalence unless the rank drops by `n`.
Catalogue: qt-def-enright-shelton-equivalence. -/
theorem enrightShelton_wrong_rank : IsEmpty (EnrightSheltonEquivalence K 3 3 [3] 0 3) :=
  ⟨fun ζ => by have := ζ.hN; omega⟩

variable {K} {N N'' : ℕ} {π : List ℕ} {c n : ℕ}

/-- Structural lemma: `K ∘ ζ ≅ forget`.
Catalogue: qt-def-the-es-cup-functor-k-and-the-es-cap-functor-t. -/
theorem esCup_comp (ζ : EnrightSheltonEquivalence K N N'' (Pyramid.mergeColumns π c) c n)
    (h : glBlock K N (Pyramid.mergeColumns π c) (glTruncationIdeal K N n) ≤
      glBlock K N π (glTruncationIdeal K N n))
    [(derivedInclusion h).IsRightAdjoint] :
    Nonempty (ζ.equiv.functor ⋙ esCup ζ h ≅ derivedInclusion h) :=
  ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ζ.equiv.unitIso.symm _ ≪≫
    Functor.leftUnitor _⟩

/-- Structural lemma: the ES-cap functor is left adjoint to the ES-cup functor.
Catalogue: qt-def-the-es-cup-functor-k-and-the-es-cap-functor-t. -/
theorem esCap_adj (ζ : EnrightSheltonEquivalence K N N'' (Pyramid.mergeColumns π c) c n)
    (h : glBlock K N (Pyramid.mergeColumns π c) (glTruncationIdeal K N n) ≤
      glBlock K N π (glTruncationIdeal K N n))
    [(derivedInclusion h).IsRightAdjoint] : Nonempty (esCap ζ h ⊣ esCup ζ h) :=
  ⟨(Adjunction.ofIsRightAdjoint (derivedInclusion h)).comp ζ.equiv.toAdjunction⟩

/-- On a module in degree `0` the equivalence of derived categories is that of blocks. -/
theorem EnrightSheltonEquivalence.equiv_ofModule {N' k : ℕ}
    (ζ : EnrightSheltonEquivalence K N N' π k n)
    (M : (glBlock K N π (glTruncationIdeal K N n)).FullSubcategory) (hM) (hM') :
    Nonempty (ζ.equiv.functor.obj (BoundedDerived.ofModule M.obj hM) ≅
      BoundedDerived.ofModule (ζ.blockEquiv.functor.obj M).obj hM') :=
  ComplementaryLemmas.enrightShelton_single ζ M 0 hM hM'

/-- Degenerate Enright–Shelton equivalence: `N = n = 0`, `π = []`, removing the empty column,
`ζ` the identity on blocks and on `D^b`.
Catalogue: qt-def-enright-shelton-equivalence. -/
noncomputable def enrightShelton_empty : EnrightSheltonEquivalence.{0} ℚ 0 0 [] 0 0 where
  hcol := rfl
  hN := rfl
  blockEquiv := CategoryTheory.Equivalence.refl
  linear := ⟨fun _ _ => rfl⟩
  verma a _ h h' := by
    have e : Pyramid.removeColumn [] 0 a = a :=
      funext fun i => by simp [Pyramid.removeColumn, Pyramid.colStart]
    revert h'
    rw [e]
    exact fun _ => ⟨Iso.refl _⟩
  translation := ⟨fun _ _ => Iso.refl _, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  equiv := CategoryTheory.Equivalence.refl
  equiv_complex := ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight ComplementaryLemmas.mapBoundedComplexesId.symm _⟩

end UniversalEnvelopingAlgebra

namespace ArikiKoikeAlgebra

variable {R : Type*} [CommRing R]

/-- The trivial character: `T_0 ↦ Q_0`, `T_i ↦ q` (`i ≥ 1`) is an algebra map to `R`.
Catalogue: qt-def-ariki-koike-algebra. -/
theorem exists_trivialCharacter (q : R) {r : ℕ} (Q : Fin (r + 1) → R) (n : ℕ) :
    ∃ φ : ArikiKoikeAlgebra R q Q n →ₐ[R] R, ∀ i : Fin n,
      φ (RingQuot.mkAlgHom R _ (FreeAlgebra.ι R i)) = if i.val = 0 then Q 0 else q := by
  classical
  let χ : Fin n → R := fun i => if i.val = 0 then Q 0 else q
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R χ, ?_⟩, fun i => ?_⟩
  · intro x y h
    cases h with
    | cyclotomic i hi =>
      rw [map_list_prod, List.map_ofFn, List.prod_ofFn, map_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [χ, hi])
    | quadratic i hi => simp [χ, hi]
    | fourBraid i j hi hj => simp only [map_mul, FreeAlgebra.lift_ι_apply]; ring
    | braid i j hi hj =>
      have hj0 : (j : ℕ) ≠ 0 := by omega
      simp [χ, hi, hj0]
    | comm i j h => simp only [map_mul, FreeAlgebra.lift_ι_apply]; ring
  · simp [χ, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- Value of `youngSum` on the composition `(2)` over `ℚ`, `q = 1`: `x_{(2)} = 1 + T_1`, which is
neither `0` (the trivial character sends it to `2`) nor the empty-composition value `1` (the sign
character sends it to `0`).
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
theorem youngSum_two_test :
    youngSum (1 : ℚ) ![(0 : ℚ)] 2 0 [2] = 1 + gen (1 : ℚ) ![(0 : ℚ)] 2 1 ∧
      youngSum (1 : ℚ) ![(0 : ℚ)] 2 0 [2] ≠ 0 ∧ youngSum (1 : ℚ) ![(0 : ℚ)] 2 0 [2] ≠ 1 := by
  have h : youngSum (1 : ℚ) ![(0 : ℚ)] 2 0 [2] = 1 + gen (1 : ℚ) ![(0 : ℚ)] 2 1 := by
    simp [youngSum, blockSum, List.range_succ]
  have hg : gen (1 : ℚ) ![(0 : ℚ)] 2 1 =
      RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ (1 : Fin 2)) := by
    simp [gen]
  obtain ⟨φ, hφ⟩ := exists_signCharacter (1 : ℚ) ![(0 : ℚ)] 2
  obtain ⟨ψ, hψ⟩ := exists_trivialCharacter (1 : ℚ) ![(0 : ℚ)] 2
  refine ⟨h, fun h0 => ?_, fun h1 => ?_⟩
  · have := congrArg ψ (h.symm.trans h0)
    rw [map_add, map_one, hg, hψ, map_zero] at this
    norm_num at this
  · have := congrArg φ (h.symm.trans h1)
    rw [map_add, map_one, hg, hφ] at this
    norm_num at this

/-- Value of `jucysMurphy` at level one, rank one over `ℚ`: `L_1 = T_0 = Q_0 = 3`, not the
fallback `0`.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
theorem jucysMurphy_zero_test :
    jucysMurphy (1 : ℚˣ) ![(3 : ℚ)] 1 0 = algebraMap ℚ _ 3 ∧
      jucysMurphy (1 : ℚˣ) ![(3 : ℚ)] 1 0 ≠ 0 := by
  have h : jucysMurphy (1 : ℚˣ) ![(3 : ℚ)] 1 0 = algebraMap ℚ _ 3 :=
    gen_zero_eq_of_rank_one ((1 : ℚˣ) : ℚ) 3
  refine ⟨h, fun h0 => ?_⟩
  obtain ⟨φ, -⟩ := exists_signCharacter ((1 : ℚˣ) : ℚ) ![(3 : ℚ)] 1
  have := congrArg φ (h.symm.trans h0)
  simp at this

/-- The Ariki–Koike algebra over `ℚ`, `q = 1`, `Q = (0)`, `n = 0` is not the zero ring (the sign
character is onto `ℚ`).
Catalogue: qt-def-ariki-koike-algebra. -/
theorem nontrivial_rat_zero : Nontrivial (ArikiKoikeAlgebra ℚ ((1 : ℚˣ) : ℚ) ![(0 : ℚ)] 0) := by
  obtain ⟨φ, -⟩ := exists_signCharacter ((1 : ℚˣ) : ℚ) ![(0 : ℚ)] 0
  exact ⟨⟨1, 0, fun h => by simpa using congrArg φ h⟩⟩

/-- For the empty multicomposition of level one, `m_λ = 1`.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
theorem permutationElement_rat_empty :
    permutationElement (1 : ℚˣ) ![(0 : ℚ)] 0 ![[]] = 1 := by
  simp [permutationElement, youngSum, List.ofFn_succ, List.ofFn_zero]

/-- For `Λ = {(∅)}` over `ℚ`, `⊕_{λ∈Λ} m_λ H = H ≠ 0`: `QSchurModule` is neither empty nor the
one-point type (contrast `cyclotomicQSchurAlgebra_empty` for `Λ = ∅`).
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
theorem qSchurModule_nontrivial :
    Nontrivial (QSchurModule (1 : ℚˣ) ![(0 : ℚ)] 0 {![[]]}) := by
  have := nontrivial_rat_zero
  refine ⟨⟨fun lam => ⟨_, Submodule.subset_span (Set.mem_singleton _)⟩, 0, fun h => ?_⟩⟩
  have h1 := congrArg Subtype.val (congrFun h ⟨![[]], Finset.mem_singleton_self _⟩)
  change permutationElement (1 : ℚˣ) ![(0 : ℚ)] 0 ![[]] = 0 at h1
  rw [permutationElement_rat_empty] at h1
  exact one_ne_zero h1

/-- For `Λ = {(∅)}` over `ℚ`, `S(Λ) = End_H(H)` is not the zero ring.
Catalogue: qt-def-cyclotomic-q-schur-algebra. -/
theorem cyclotomicQSchurAlgebra_nontrivial :
    Nontrivial (CyclotomicQSchurAlgebra (1 : ℚˣ) ![(0 : ℚ)] 0 {![[]]}) := by
  have := qSchurModule_nontrivial
  infer_instance

end ArikiKoikeAlgebra

namespace Pyramid

/-- Value of `colStart`: in the pyramid `[2, 1, 3]` column `2` starts at box `3` (not `0`).
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem colStart_test : colStart [2, 1, 3] 2 = 3 := by
  decide

/-- Value of `columnOf`: in the pyramid `[2, 1, 3]` box `4` lies in column `2`, box `1` in
column `0`.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem columnOf_test : columnOf [2, 1, 3] 4 = 2 ∧ columnOf [2, 1, 3] 1 = 0 := by
  decide

/-- `IsColumnStrict` both ways on the one-column pyramid `[2]`: the reading `(2, 1)` is column
strict, the constant reading `(1, 1)` is not (neither always true nor always false).
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem isColumnStrict_test :
    IsColumnStrict [2] (fun i => if i = 0 then 2 else 1) ∧ ¬ IsColumnStrict [2] (fun _ => 1) := by
  refine ⟨fun c r hr => ?_, fun h => ?_⟩
  · rcases c with _ | c
    · have hr0 : r = 0 := by simp at hr; omega
      subst hr0
      decide
    · simp at hr
  · have := h 0 0 (by decide)
    simp at this

end Pyramid

namespace ModuleCat

/-- Along `id : ℚ → ℚ` the induction relations `a ⊗ m - 1 ⊗ a m` all vanish: the value here is the
fallback `⊥`.
Catalogue: qt-def-parabolic-induction-functor-category-o. -/
theorem inductionRelations_id_rat :
    inductionRelations (AlgHom.id ℚ ℚ) (ModuleCat.of ℚ ℚ) = ⊥ := by
  refine Submodule.span_eq_bot.mpr ?_
  rintro _ ⟨⟨a, m⟩, rfl⟩
  change a ⊗ₜ[ℚ] m - (1 : ℚ) ⊗ₜ[ℚ] (a • m) = 0
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, sub_self]

/-- Value of `inductionFunctor` on an explicit module: inducing `ℚ` along `id : ℚ → ℚ` gives a
nonzero module (`ℚ ⊗_ℚ ℚ ≅ ℚ`), so the functor is not the zero functor.
Catalogue: qt-def-parabolic-induction-functor-category-o. -/
theorem inductionFunctor_id_rat_nontrivial :
    Nontrivial ((inductionFunctor (AlgHom.id ℚ ℚ)).obj (ModuleCat.of ℚ ℚ)) := by
  refine ⟨⟨(Submodule.Quotient.mk ((1 : ℚ) ⊗ₜ[ℚ] (show ModuleCat.of ℚ ℚ from (1 : ℚ))) :
    ℚ ⊗[ℚ] (ModuleCat.of ℚ ℚ) ⧸ inductionRelations (AlgHom.id ℚ ℚ) (ModuleCat.of ℚ ℚ)), 0,
    fun h => ?_⟩⟩
  have h' := (Submodule.Quotient.mk_eq_zero _).mp h
  rw [inductionRelations_id_rat, Submodule.mem_bot] at h'
  have := congrArg (TensorProduct.lid ℚ (ModuleCat.of ℚ ℚ)) h'
  have h2 : (1 : ℚ) = 0 := by simpa using this
  exact one_ne_zero h2

end ModuleCat

namespace UniversalEnvelopingAlgebra

variable (K : Type u) [Field K]

/-- Value of `glCartan`: `e_00 ∈ 𝔥` and `e_01 ∉ 𝔥` in `gl_2` (neither `⊥` nor `⊤`).
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem glCartan_test :
    Matrix.single (0 : Fin 2) 0 (1 : K) ∈ glCartan K 2 ∧
      Matrix.single (0 : Fin 2) 1 (1 : K) ∉ glCartan K 2 := by
  refine ⟨(mem_glCartan_iff K 2 _).mpr fun i j hij => ?_, fun h => ?_⟩
  · exact Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hij (h.1.symm.trans h.2))
  · have := (mem_glCartan_iff K 2 _).mp h 0 1 (by decide)
    simp at this

/-- Value of `glTruncationIdeal` for `gl_1`, `n = 1`: it contains `e_00 - 1` (the central
character of `M(1)`), a nonzero central element, so it is not `⊥`.
Catalogue: qt-def-the-functor-f-bullet-and-its-decomposition-into-eigenspace-f. -/
theorem glTruncationIdeal_one_one_mem :
    (⟨ι K (Matrix.single 0 0 (1 : K)) - algebraMap K _ ((1 : ℤ) : K),
      sub_mem (iota_mem_center_gl_one K _) (Subalgebra.algebraMap_mem _ _)⟩ :
        Subalgebra.center K (UniversalEnvelopingAlgebra K (Matrix (Fin 1) (Fin 1) K))) ∈
      glTruncationIdeal K 1 1 := by
  rw [glTruncationIdeal, Submodule.mem_iInf]
  intro a
  have h := glCentralCharacter_one K (fun i => if h : i < 1 then ((a ⟨i, h⟩ : ℕ) : ℤ) + 1 else 0)
  convert h using 6
  simp

/-- `IsTableauProjective` is not always true: for `λ = (ω_1)` and `n = 0` no tableau has entries
in `[1,0]`, so the zero object of `O^p` is not a tableau projective.
Catalogue: qt-def-the-subcategory-op-of-parabolic-category-o-for-a-general-wei. -/
theorem not_isTableauProjective_zero :
    ¬ IsTableauProjective K [[1]] 0 (zeroParabolicO K _ _ _) := by
  rintro ⟨-, a, ha, -⟩
  have := ha.2.1 0 (by decide)
  omega

end UniversalEnvelopingAlgebra
