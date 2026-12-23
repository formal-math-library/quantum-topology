import Canon.Lemmas.Supplements.WebsterWilliamson.LimitCohomology.Hypercohomology
import Canon.Lemmas.WebsterWilliamson.GeometricCohomology.Sections
import Canon.StatementNotions.WebsterWilliamson.WeilHypercohomology.Sanity

/-!
# Tests of the hypercohomology of complexes of `ℓ`-adic systems

* The hypercohomology of a constructible `ℓ`-adic sheaf in degree zero consists of its global
  sections over the algebraic closure, with extended coefficients. It vanishes in negative degrees.
* The hypercohomology of a constructible complex is the limit of the cohomology groups of its
  members over the algebraic closure, with extended coefficients. The generator of the Weil group
  acts on these groups as the inverse image under the Frobenius automorphism, followed by the
  isomorphism of the member with its inverse image.
* Shifts shift the degrees, and distinguished triangles have exact sequences.
* The functor is that of the complexes of Weil systems.
* On the point, a sheaf of rank one has cohomology only in degree zero, with the same Frobenius
  automorphism.
* The multiplicative group, as a variety, has classes in the degrees zero and one. The class of
  degree one has the weight two.
* The classifying stack of the multiplicative group has a class in every even degree `2 n ≥ 0`, and
  the geometric Frobenius automorphism acts on it as `q ^ n`.
-/

namespace WebsterWilliamson.Adic.hypercohomology.Sanity

open CategoryTheory Limits Opposite FurtherNotions.WebsterWilliamson QuotientStack
  StatementNotions.WebsterWilliamson
open DerivedCategory.Plus (singleFunctor)

noncomputable section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

section Sheaf

variable (V : ModuleSystem S F E) (h : constructibleComplex S F E ((singleFunctor _ 0).obj V))

/-- In degree zero, the hypercohomology of a sheaf is the module of its global sections over the
algebraic closure, with extended coefficients. -/
theorem nonempty_iso_pushforward : Nonempty
    ((hypercohomology S F E 0).obj ((ofLattice S F E).obj ⟨_, h⟩) ≅
      (extendRep _ (AlgebraicClosure ℚ_[ℓ]) _).obj ((Weil.pushforward S F _).obj V.obj)) := by
  obtain ⟨i⟩ := FurtherNotions.WebsterWilliamson.nonempty_hypercohomology_iso S F E 0
  let e : (adicι S F E).mapDerivedPlus.obj ((singleFunctor _ 0).obj V) ≅
      (singleFunctor _ 0).obj V.obj := (singlePlusIso (adicι S F E)).app V
  have h' : Weil.latticeComplex S F E ((singleFunctor _ 0).obj V.obj) :=
    (Weil.latticeComplex S F E).prop_of_iso e
      (latticeComplex_mapDerivedPlus S F E ⟨_, h⟩)
  obtain ⟨i'⟩ := Weil.hypercohomology.Sanity.nonempty_iso_pushforward V.obj h'
  exact ⟨i.app _ ≪≫ (Weil.hypercohomology S F E 0).mapIso ((ofLatticeWeilIso S F).app _ ≪≫
    (Weil.ofLattice S F E).mapIso (ObjectProperty.isoMk (Y := ⟨_, h'⟩) _ e)) ≪≫ i'⟩

/-- The hypercohomology of a sheaf vanishes in negative degrees. -/
theorem isZero_of_neg {j : ℤ} (hj : j < 0) :
    IsZero ((hypercohomology S F E j).obj ((ofLattice S F E).obj ⟨_, h⟩)) := by
  let _ := HasDerivedCategory.standard (Rep.{1} (IntegerRing E) (Multiplicative ℤ))
  let G := adicι S F E ⋙ Weil.pushforward S F _
  have := G.isZero_homology_rightDerivedFunctorPlus_singleFunctor_obj V hj
  exact ((extendRep _ _ _).map_isZero this).of_iso
    ((FurtherNotions.WebsterWilliamson.hypercohomologyLatticeIso S F E j).app ⟨_, h⟩)

end Sheaf

/-- The hypercohomology of a constructible complex is the limit of the cohomology of its members,
which are complexes of sheaves of modules over the rings `O / ℓ ^ m`, with extended coefficients. -/
theorem nonempty_iso_lim (j : ℤ) :
    Nonempty (ofLattice S F E ⋙ hypercohomology S F E j ≅ (constructibleComplex S F E).ι ⋙
      memberCohomology S F E j ⋙ lim ⋙ extendRep _ (AlgebraicClosure ℚ_[ℓ]) _) :=
  nonempty_hypercohomology_iso_lim S F E j

omit [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E] in
/-- The cohomology of a member is that of a complex of sheaves over the algebraic closure. The
generator of the Weil group acts as the inverse image under the Frobenius automorphism, followed by
the isomorphism of the complex with its inverse image. -/
theorem exists_member_iso
    [HasDerivedCategory (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (IntegerRing E)))] (m : ℕ)
    (j : ℤ) :
    ∃ i : memberCohomology S F E j ⋙ (evaluation _ _).obj (op m) ⋙
          forget₂ (Rep.{1} (IntegerRing E) (Multiplicative ℤ)) (ModuleCat.{1} (IntegerRing E)) ≅
        ((adicι S F E).mapDerivedPlus ⋙ (WeilModule.member S F _ m).mapDerivedPlus) ⋙
          (WeilModule.forget S F _).mapDerivedPlus ⋙ geometricCohomology S F _ j,
      ∀ K x, i.hom.app K ((((memberCohomology S F E j).obj K).obj (op m)).ρ (.ofAdd 1) x) =
        (geometricCohomology S F _ j).map
          ((((WeilModule.forget S F _).mapDerivedPlusComp (frobeniusSheafPullback S F _)).inv ≫
            NatTrans.mapDerivedPlus (WeilModule.structureMap S F _)).app _)
          ((geometricPullback S F _ j).app _ (i.hom.app K x)) := by
  obtain ⟨i, hi⟩ := WeilModule.exists_derivedSections_iso (S := S) (F := F) (R := IntegerRing E)
    (j := j)
  let M := (adicι S F E).mapDerivedPlus ⋙ (WeilModule.member S F _ m).mapDerivedPlus
  exact ⟨Functor.isoWhiskerLeft M i, fun K ↦ hi (M.obj K)⟩

/-- A shift of the complex shifts the degrees. -/
theorem nonempty_shift_iso (d j : ℤ) :
    Nonempty (shiftFunctor _ d ⋙ hypercohomology S F E j ≅ hypercohomology S F E (d + j)) := by
  obtain ⟨i⟩ := FurtherNotions.WebsterWilliamson.nonempty_hypercohomology_iso S F E j
  obtain ⟨i'⟩ := FurtherNotions.WebsterWilliamson.nonempty_hypercohomology_iso S F E (d + j)
  obtain ⟨s⟩ : Nonempty (shiftFunctor _ d ⋙ Weil.hypercohomology S F E j ≅
      Weil.hypercohomology S F E (d + j)) := Weil.hypercohomology.Sanity.nonempty_shift_iso d j
  exact ⟨Functor.isoWhiskerLeft _ i ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((toWeilRational S F E).commShiftIso d) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ s ≪≫ i'.symm⟩

/-- The hypercohomology groups have the exact sequences of distinguished triangles. -/
theorem isHomological (j : ℤ) : (hypercohomology S F E j).IsHomological :=
  inferInstance

/-- The hypercohomology of a complex of `ℓ`-adic systems is that of the complex of Weil systems. -/
theorem nonempty_weil_iso (j : ℤ) : Nonempty (hypercohomology S F E j ≅
    toWeilRational S F E ⋙ Weil.hypercohomology S F E j) :=
  FurtherNotions.WebsterWilliamson.nonempty_hypercohomology_iso S F E j

/-- The hypercohomology of a constant sheaf of rank one is that of the Weil sheaf. -/
theorem exists_equiv_weil (u : (IntegerRing E)ˣ) (j : ℤ) :
    ∃ e : (hypercohomology S F E j).obj (rankOneSheaf S F u) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        (Weil.hypercohomology S F E j).obj (Weil.rankOneSheaf S F u),
      ∀ x, e (((hypercohomology S F E j).obj (rankOneSheaf S F u)).ρ (.ofAdd 1) x) =
        ((Weil.hypercohomology S F E j).obj (Weil.rankOneSheaf S F u)).ρ (.ofAdd 1) (e x) := by
  obtain ⟨i⟩ := FurtherNotions.WebsterWilliamson.nonempty_hypercohomology_iso S F E j
  let f := Representation.equivOfIso (i.app (rankOneSheaf S F u) ≪≫
    (Weil.hypercohomology S F E j).mapIso (toWeilRankOneIso S F u))
  exact ⟨f.toLinearEquiv, fun x ↦ congr($(f.isIntertwining' (.ofAdd 1)) x)⟩

variable (k F)

/-- On the point, a sheaf of rank one has cohomology in degree zero, with the same Frobenius
automorphism. -/
theorem exists_equiv_basePoint (u : (IntegerRing E)ˣ) :
    ∃ e : (hypercohomology (basePoint k) F E 0).obj (rankOneSheaf _ F u) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        AlgebraicClosure ℚ_[ℓ],
      ∀ x, e (((hypercohomology _ F E 0).obj (rankOneSheaf _ F u)).ρ (.ofAdd 1) x) =
        algebraMap (IntegerRing E) _ u * e x := by
  obtain ⟨e, he⟩ := exists_equiv_weil (S := basePoint k) (F := F) u 0
  obtain ⟨f, hf⟩ := Weil.hypercohomology.Sanity.exists_equiv_basePoint k F u
  exact ⟨e.trans f, fun x ↦ (congrArg f (he x)).trans (hf _)⟩

/-- On the point, a sheaf of rank one has no cohomology outside degree zero. -/
theorem isZero_basePoint (u : (IntegerRing E)ˣ) {j : ℤ} (hj : j ≠ 0) :
    IsZero ((hypercohomology (basePoint k) F E j).obj (rankOneSheaf _ F u)) := by
  obtain ⟨e, -⟩ := exists_equiv_weil (S := basePoint k) (F := F) u j
  have h := (Rep.isZero_iff _ _ _).1 (Weil.hypercohomology.Sanity.isZero_basePoint k F u hj)
  exact (Rep.isZero_iff _ _ _).2 e.toEquiv.subsingleton

/-- The multiplicative group, as a variety, has a class in the degrees zero and one. The geometric
Frobenius automorphism acts on the class of degree `n` as `q ^ n`, so the class of degree one has
the weight two. -/
theorem exists_equiv_multiplicativeVariety {n : ℕ} (hn : n < 2) :
    ∃ e : (hypercohomology (multiplicativeVariety k) F E n).obj (rankOneSheaf _ F 1)
        ≃ₗ[AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ],
      ∀ x, e (((hypercohomology _ F E n).obj (rankOneSheaf _ F 1)).ρ (.ofAdd 1) x) =
        (Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ n * e x := by
  obtain ⟨e, he⟩ := exists_equiv_weil (S := multiplicativeVariety k) (F := F) (E := E) 1 n
  obtain ⟨f, hf⟩ := Weil.hypercohomology.Sanity.exists_equiv_multiplicativeVariety k F (E := E) hn
  exact ⟨e.trans f, fun x ↦ (congrArg f (he x)).trans (hf _)⟩

/-- The multiplicative group, as a variety, has no cohomology in the other degrees. -/
theorem isZero_multiplicativeVariety {j : ℤ} (hj : j < 0 ∨ 1 < j) :
    IsZero ((hypercohomology (multiplicativeVariety k) F E j).obj (rankOneSheaf _ F 1)) := by
  obtain ⟨e, -⟩ := exists_equiv_weil (S := multiplicativeVariety k) (F := F) (E := E) 1 j
  have h := (Rep.isZero_iff _ _ _).1
    (Weil.hypercohomology.Sanity.isZero_multiplicativeVariety k F (E := E) hj)
  exact (Rep.isZero_iff _ _ _).2 e.toEquiv.subsingleton

/-- The classifying stack of the multiplicative group has a class in every even degree `2 n`, on
which the geometric Frobenius automorphism acts as `q ^ n`. -/
theorem exists_equiv_multiplicativeStack (n : ℕ) :
    ∃ e : (hypercohomology (multiplicativeStack k) F E (2 * n : ℕ)).obj (rankOneSheaf _ F 1)
        ≃ₗ[AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ],
      ∀ x, e (((hypercohomology _ F E (2 * n : ℕ)).obj (rankOneSheaf _ F 1)).ρ (.ofAdd 1) x) =
        (Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ n * e x := by
  obtain ⟨e, he⟩ := exists_equiv_weil (S := multiplicativeStack k) (F := F) (E := E) 1 (2 * n : ℕ)
  obtain ⟨f, hf⟩ := Weil.hypercohomology.Sanity.exists_equiv_multiplicativeStack k F (E := E) n
  exact ⟨e.trans f, fun x ↦ (congrArg f (he x)).trans (hf _)⟩

/-- The classifying stack of the multiplicative group has no cohomology in odd and in negative
degrees. -/
theorem isZero_multiplicativeStack {j : ℤ} (hj : j < 0 ∨ Odd j) :
    IsZero ((hypercohomology (multiplicativeStack k) F E j).obj (rankOneSheaf _ F 1)) := by
  obtain ⟨e, -⟩ := exists_equiv_weil (S := multiplicativeStack k) (F := F) (E := E) 1 j
  have h := (Rep.isZero_iff _ _ _).1
    (Weil.hypercohomology.Sanity.isZero_multiplicativeStack k F (E := E) hj)
  exact (Rep.isZero_iff _ _ _).2 e.toEquiv.subsingleton

end

end WebsterWilliamson.Adic.hypercohomology.Sanity

namespace Supplements.WebsterWilliamson.Adic.Hypercohomology

open CategoryTheory DerivedCategory Limits _root_.WebsterWilliamson QuotientStack
open _root_.WebsterWilliamson.Adic hypercohomology.Sanity

variable (k : Type) [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

theorem finrank_eq_one_and_eq_smul {K G V : Type*} [Field K] [Monoid G] [AddCommGroup V]
    [Module K V] {ρ : Representation K G V} {g : G} {c : K}
    (h : ∃ e : V ≃ₗ[K] K, ∀ x, e (ρ g x) = c * e x) : Module.finrank K V = 1 ∧ ρ g = c • 1 :=
  h.elim fun e he ↦ ⟨e.finrank_eq.trans (Module.finrank_self K), LinearMap.ext fun x ↦
    e.injective ((he x).trans (e.map_smul c x).symm)⟩

/-- The classifying stack of the multiplicative group has a class in every even degree `2 n ≥ 0`, on
which the geometric Frobenius automorphism acts as `q ^ n`, and no other cohomology. -/
theorem exists_classifyingStack (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
    [FiniteDimensional ℚ_[ℓ] E] : ∃ (S : QuotientStack k) (_ : S.IsAlgebraic)
      (O : ModuleSystem S F E) (h : constructibleComplex S F E ((Plus.singleFunctor _ 0).obj O))
      (K : RationalComplex S F E), (∀ (A : Type) [CommRing A] [Algebra k A],
        Subsingleton (S.Points A) ∧ Nonempty (S.Group A ≃* Aˣ)) ∧
      O.obj = Weil.constantSystem S F (1 : Aut (localCohomology.ringModIdeals
        (localCohomology.idealPowersDiagram (.span {(ℓ : IntegerRing E)})))) ∧
      K = (ofLattice S F E).obj ⟨_, h⟩ ∧
      (∀ j : ℤ, j < 0 ∨ Odd j → IsZero ((hypercohomology S F E j).obj K)) ∧ ∀ n : ℕ,
        Module.finrank (AlgebraicClosure ℚ_[ℓ]) ((hypercohomology S F E (2 * n : ℕ)).obj K) = 1 ∧
        ((hypercohomology S F E (2 * n : ℕ)).obj K).ρ (.ofAdd 1) =
          (Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ n • 1 :=
  ⟨multiplicativeStack k, inferInstance, _, constructibleComplex_rankOneSystem _ F 1, _,
    fun _ _ _ ↦ ⟨⟨fun _ _ ↦ Subtype.ext (funext fun i ↦ isEmptyElim i)⟩,
      ⟨MulEquiv.funUnique _ _⟩⟩, congrArg (Weil.constantSystem _ F) (map_one (scalarAut _)), rfl,
    fun _ ↦ isZero_multiplicativeStack k F, fun n ↦
      finrank_eq_one_and_eq_smul (exists_equiv_multiplicativeStack k F n)⟩

end Supplements.WebsterWilliamson.Adic.Hypercohomology
