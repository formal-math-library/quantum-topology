import Canon.Algebra.Homology.DerivedCategory.SheafCohomology.Sanity
import Canon.AlgebraicGeometry.EtaleCohomology.Cycle
import Canon.AlgebraicGeometry.EtaleCohomology.LAdic.Sanity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedTriangulated
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PartOfWeight
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AlgebraicPoint
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.MultiplicativeVariety
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneHypercohomology
import Canon.Lemmas.WebsterWilliamson.EtaleCohomology.Hypercohomology

/-!
# Tests of hypercohomology

* A constant Weil sheaf on the point is given by a projective system of modules with an
  automorphism. Its global sections are the limit, and the generator of the Weil group acts by the
  automorphism.
* The hypercohomology of a constructible sheaf in degree zero consists of its global sections over
  the algebraic closure, with extended coefficients. It vanishes in negative degrees.
* Shifts shift the degrees, and distinguished triangles have exact sequences.
* On a variety `X`, the vector space without the action of the Weil group is the `ℓ`-adic étale
  cohomology of the base change of `X` to the algebraic closure, with extended coefficients.
* On the point, a sheaf of rank one has cohomology only in degree zero, with the same Frobenius
  automorphism.
* The multiplicative group, as a variety, has a class in the degrees `0` and `1`. The geometric
  Frobenius automorphism acts on them as `1` and as `q`.
* The classifying stack of the multiplicative group has a class in every even degree `2 n ≥ 0`, and
  the geometric Frobenius automorphism acts on it as `q ^ n`.
-/

namespace WebsterWilliamson.Weil.hypercohomology.Sanity

open AlgebraicGeometry CategoryTheory Limits QuotientStack SmallSite
open scoped TensorProduct
open DerivedCategory.Plus (singleFunctor)

noncomputable section

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]

variable (k F) in
/-- The global sections of a constant Weil sheaf on the point are the limit of the projective system
of its values, and the geometric Frobenius automorphism acts as on the values. -/
theorem exists_equiv_constantSystem [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
    {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) :
    ∃ e : (pushforward (basePoint k) F R).obj (constantSystem (basePoint k) F θ) ≃ₗ[R]
        ModuleCat.sectionsSubmodule M,
      ∀ x m, (e (((pushforward (basePoint k) F R).obj (constantSystem _ F θ)).ρ (.ofAdd 1) x)).1 m =
        θ.hom.app m ((e x).1 m) :=
  Weil.exists_equiv_constantSystem k F θ

variable [IsAlgClosure k F] {S : QuotientStack k} [S.IsAlgebraic] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

section Sheaf

variable (M : WeilSystem S F (IntegerRing E))
  (h : latticeComplex S F E ((singleFunctor _ 0).obj M))

/-- In degree zero, the hypercohomology of a sheaf is the module of its global sections over the
algebraic closure, with extended coefficients. -/
theorem nonempty_iso_pushforward : Nonempty
    ((hypercohomology S F E 0).obj ((ofLattice S F E).obj ⟨_, h⟩) ≅
      (extendRep _ (AlgebraicClosure ℚ_[ℓ]) _).obj ((pushforward S F _).obj M)) := by
  have := preservesFiniteLimits_pushforward_systems S F (IntegerRing E)
  let _ := HasDerivedCategory.standard (Rep.{1} (IntegerRing E) (Multiplicative ℤ))
  obtain ⟨i⟩ :=
    (pushforward S F _).nonempty_homology_rightDerivedFunctorPlus_singleFunctor_obj_zero_iso M
  exact ⟨(hypercohomologyLatticeIso S F E 0).app ⟨_, h⟩ ≪≫ (extendRep _ _ _).mapIso i⟩

/-- The hypercohomology of a sheaf vanishes in negative degrees. -/
theorem isZero_of_neg {j : ℤ} (hj : j < 0) :
    IsZero ((hypercohomology S F E j).obj ((ofLattice S F E).obj ⟨_, h⟩)) := by
  let _ := HasDerivedCategory.standard (Rep.{1} (IntegerRing E) (Multiplicative ℤ))
  have := (pushforward S F _).isZero_homology_rightDerivedFunctorPlus_singleFunctor_obj M hj
  exact ((extendRep _ _ _).map_isZero this).of_iso ((hypercohomologyLatticeIso S F E j).app ⟨_, h⟩)

end Sheaf

open Charts in
attribute [local instance] Functor.rightDerivedPlusCommShift in
variable (S F) in
/-- A shift of a complex of Weil sheaves shifts the degrees of its derived global sections. -/
def derivedPushforwardShiftIso (d j : ℤ) (R : Type) [CommRing R] :
    shiftFunctor _ d ⋙ derivedPushforward S F R j ≅ derivedPushforward S F R (d + j) :=
  letI := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  (Functor.associator _ (pushforward S F R).rightDerivedFunctorPlus
      (DerivedCategory.Plus.homologyFunctor (Rep.{1} R (Multiplicative ℤ)) j)).symm ≪≫
    Functor.isoWhiskerRight ((pushforward S F R).rightDerivedFunctorPlus.commShiftIso d)
      (DerivedCategory.Plus.homologyFunctor (Rep.{1} R (Multiplicative ℤ)) j) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pushforward S F R).rightDerivedFunctorPlus
      ((DerivedCategory.Plus.homologyFunctor (Rep.{1} R (Multiplicative ℤ)) 0).shiftIso
        d j (d + j) rfl)

open Charts in
variable (S F) in
/-- A shift of a complex of `ℓ`-adic Weil sheaves shifts the degrees. -/
def adicPushforwardShiftIso (d j : ℤ) (R : Type) [CommRing R] :
    shiftFunctor _ d ⋙ adicPushforward S F R j ≅ adicPushforward S F R (d + j) :=
  letI : Localization.Lifting (AdicComplex.of S F R) (cohomologyProperty (nullSystem S F R)).trW
      (shiftFunctor _ d ⋙ derivedPushforward S F R j)
      (shiftFunctor _ d ⋙ adicPushforward S F R j) :=
    ⟨Functor.isoWhiskerRight ((AdicComplex.of S F R).commShiftIso d).symm
        (adicPushforward S F R j) ≪≫
      Functor.isoWhiskerLeft (shiftFunctor _ d) (adicPushforwardIso S F R j)⟩
  letI : Localization.Lifting (AdicComplex.of S F R) (cohomologyProperty (nullSystem S F R)).trW
      (derivedPushforward S F R (d + j)) (adicPushforward S F R (d + j)) :=
    ⟨adicPushforwardIso S F R (d + j)⟩
  Localization.liftNatIso (AdicComplex.of S F R) (cohomologyProperty (nullSystem S F R)).trW
    (shiftFunctor _ d ⋙ derivedPushforward S F R j) (derivedPushforward S F R (d + j)) _ _
    (derivedPushforwardShiftIso F S d j R)

open Charts in
/-- A shift of the complex shifts the degrees. -/
theorem nonempty_shift_iso (d j : ℤ) :
    Nonempty (shiftFunctor _ d ⋙ hypercohomology S F E j ≅ hypercohomology S F E (d + j)) :=
  ⟨ScalarExtension.karoubiShiftIso (ScalarExtension.extensionIso _ _)
    (ScalarExtension.extensionIso _ _) <| Functor.isoWhiskerRight
      (Functor.isoWhiskerRight ((constructibleComplex S F E).ι.commShiftIso d)
          (adicPushforward S F _ j) ≪≫
        Functor.isoWhiskerLeft (constructibleComplex S F E).ι (adicPushforwardShiftIso F S d j _))
      (extendRep _ _ _)⟩

/-- The hypercohomology groups have the exact sequences of distinguished triangles. -/
theorem isHomological (j : ℤ) : (hypercohomology S F E j).IsHomological :=
  inferInstance

section Variety

variable {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
  [QuasiCompact X.hom]

/-- Let `V` be a constructible `ℓ`-adic Weil sheaf on a variety, and `M` its restriction to the
étale site of the base change to the algebraic closure. The hypercohomology of `V` is the `ℓ`-adic
étale cohomology of `M`, with extended coefficients. -/
theorem nonempty_equiv_etaleCohomology {V : WeilSystem (schemeStack X) F
      (IntegerRing (⊥ : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])))}
    (hV : IsConstructible ℓ V.obj.a)
    (h : latticeComplex (schemeStack X) F ⊥ ((singleFunctor _ 0).obj V))
    {M : (baseChange X F).RatEllAdicSheaf ℓ} (e : Functor.ofOpSequence M.toEllAdicSheaf.transition ≅
      V.obj.a ⋙ etaleRestriction X F _) (j : ℕ) :
    Nonempty ((hypercohomology (schemeStack X) F ⊥ j).obj ((ofLattice _ F ⊥).obj ⟨_, h⟩)
      ≃ₗ[AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ] ⊗[ℚ_[ℓ]] M.cohomology j) :=
  nonempty_hypercohomology_equiv hV h (M := M.toEllAdicSheaf.toEllAdicSystem) e j

variable (X F E) in
/-- The hypercohomology of the constant sheaf on a variety is the `ℓ`-adic étale cohomology of the
base change to the algebraic closure, with extended coefficients. -/
theorem nonempty_constantSheaf_equiv_etaleCohomology (j : ℕ) :
    Nonempty ((hypercohomology (schemeStack X) F E j).obj (rankOneSheaf _ F 1)
      ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        AlgebraicClosure ℚ_[ℓ] ⊗[ℚ_[ℓ]] (baseChange X F).etaleCohomologyEllAdicRat ℓ j) := by
  obtain ⟨f⟩ := nonempty_hypercohomology_rankOneSheaf_equiv X F (1 : (IntegerRing E)ˣ) j
  obtain ⟨i⟩ := Scheme.constantEllAdicSystem_cohomology_iso (baseChange X F) ℓ j
  exact ⟨f ≪≫ₗ (i.toLinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _).baseChange ℚ_[ℓ] _ _ _⟩

end Variety

variable (k F)

/-- On the point, a sheaf of rank one has cohomology in degree zero, with the same Frobenius
automorphism. -/
theorem exists_equiv_basePoint (u : (IntegerRing E)ˣ) :
    ∃ e : (hypercohomology (basePoint k) F E 0).obj (rankOneSheaf _ F u) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        AlgebraicClosure ℚ_[ℓ],
      ∀ x, e (((hypercohomology _ F E 0).obj (rankOneSheaf _ F u)).ρ (.ofAdd 1) x) =
        algebraMap (IntegerRing E) _ u * e x := by
  obtain ⟨e, he⟩ := exists_hypercohomology_rankOneSheaf_equiv (S := basePoint k) (F := F) u 0
  obtain ⟨e'⟩ := (isPoint_basePoint k).nonempty_maps_equiv F ℓ 0 (AlgebraicClosure ℚ_[ℓ])
  have h (x) : cohomologyFrobenius _ _ 0 (e x) = e x := (frobenius_eq_map _ _ 0 _).trans
    (((isPoint_basePoint k).map_valueEnd _).trans (by rw [neg_zero, zpow_zero]; exact one_smul _ _))
  exact ⟨e.trans e', fun x ↦
    (congrArg e' ((he x).trans (congrArg _ (h x)))).trans (map_smul e' _ _)⟩

/-- On the point, a sheaf of rank one has no cohomology outside degree zero. -/
theorem isZero_basePoint (u : (IntegerRing E)ˣ) {j : ℤ} (hj : j ≠ 0) :
    IsZero ((hypercohomology (basePoint k) F E j).obj (rankOneSheaf _ F u)) := by
  obtain ⟨e, -⟩ := exists_hypercohomology_rankOneSheaf_equiv (S := basePoint k) (F := F) u j
  have := IsAlgClosure.isAlgClosed k (K := F)
  have h := (isPoint_basePoint k).subsingleton_maps F ℓ 0 (AlgebraicClosure ℚ_[ℓ]) hj
  exact (Rep.isZero_iff _ _ _).2 (@Equiv.subsingleton _ _ e.toEquiv h)

/-- The multiplicative group, as a variety, has a class in the degrees zero and one. The geometric
Frobenius automorphism acts on the class of degree `n` as `q ^ n`. -/
theorem exists_equiv_multiplicativeVariety {n : ℕ} (hn : n < 2) :
    ∃ e : (hypercohomology (multiplicativeVariety k) F E n).obj (rankOneSheaf _ F 1)
        ≃ₗ[AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ],
      ∀ x, e (((hypercohomology _ F E n).obj (rankOneSheaf _ F 1)).ρ (.ofAdd 1) x) =
        (Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ n * e x := by
  have := IsAlgClosure.isAlgClosed k (K := F)
  obtain ⟨e, he⟩ := exists_hypercohomology_rankOneSheaf_equiv (S := multiplicativeVariety k)
    (F := F) (E := E) 1 n
  obtain ⟨e', he'⟩ := (isPoint_basePoint k).exists_hypercohomology_puncture_equiv _ (F := F)
    (ℓ := ℓ) (AlgebraicClosure ℚ_[ℓ]) 0 hn
  let K := AlgebraicClosure ℚ_[ℓ]
  have h (a : K) : algebraMap (IntegerRing E) K (1 : (IntegerRing E)ˣ) •
      ((Nat.card k : K) ^ (n - 0 : ℤ) * a) = (Nat.card k : K) ^ n * a := by simp
  exact ⟨e.trans e', fun x ↦ (congrArg e' (he x)).trans ((map_smul e' _ _).trans
    ((congrArg _ (he' _)).trans (h _)))⟩

/-- The multiplicative group, as a variety, has no cohomology in the other degrees. -/
theorem isZero_multiplicativeVariety {j : ℤ} (hj : j < 0 ∨ 1 < j) :
    IsZero ((hypercohomology (multiplicativeVariety k) F E j).obj (rankOneSheaf _ F 1)) := by
  have := IsAlgClosure.isAlgClosed k (K := F)
  obtain ⟨e, -⟩ := exists_hypercohomology_rankOneSheaf_equiv (S := multiplicativeVariety k) (F := F)
    (E := E) 1 j
  exact (Rep.isZero_iff _ _ _).2 (@Equiv.subsingleton _ _ e.toEquiv
    ((isPoint_basePoint k).subsingleton_hypercohomology_puncture _ _ 0 hj))

/-- The classifying stack of the multiplicative group has a class in every even degree `2 n`, on
which the geometric Frobenius automorphism acts as `q ^ n`. -/
theorem exists_equiv_multiplicativeStack (n : ℕ) :
    ∃ e : (hypercohomology (multiplicativeStack k) F E (2 * n : ℕ)).obj (rankOneSheaf _ F 1)
        ≃ₗ[AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ],
      ∀ x, e (((hypercohomology _ F E (2 * n : ℕ)).obj (rankOneSheaf _ F 1)).ρ (.ofAdd 1) x) =
        (Nat.card k : AlgebraicClosure ℚ_[ℓ]) ^ n * e x := by
  have := IsAlgClosure.isAlgClosed k (K := F)
  obtain ⟨e, he⟩ := exists_hypercohomology_rankOneSheaf_equiv (S := multiplicativeStack k) (F := F)
    (E := E) 1 (2 * n : ℕ)
  obtain ⟨e', he'⟩ := multiplicativeStack.exists_hypercohomology_equiv k F (ℓ := ℓ)
    (AlgebraicClosure ℚ_[ℓ]) 0 n
  let K := AlgebraicClosure ℚ_[ℓ]
  have h (a : K) : algebraMap (IntegerRing E) K (1 : (IntegerRing E)ˣ) •
      ((Nat.card k : K) ^ (n - 0 : ℤ) * a) = (Nat.card k : K) ^ n * a := by simp
  exact ⟨e.trans e', fun x ↦ (congrArg e' (he x)).trans ((map_smul e' _ _).trans
    ((congrArg _ (he' _)).trans (h _)))⟩

/-- The classifying stack of the multiplicative group has no cohomology in odd and in negative
degrees. -/
theorem isZero_multiplicativeStack {j : ℤ} (hj : j < 0 ∨ Odd j) :
    IsZero ((hypercohomology (multiplicativeStack k) F E j).obj (rankOneSheaf _ F 1)) := by
  have := IsAlgClosure.isAlgClosed k (K := F)
  obtain ⟨e, -⟩ := exists_hypercohomology_rankOneSheaf_equiv (S := multiplicativeStack k) (F := F)
    (E := E) 1 j
  exact (Rep.isZero_iff _ _ _).2 (@Equiv.subsingleton _ _ e.toEquiv
    (multiplicativeStack.subsingleton_hypercohomology _ 0 hj))

end

end WebsterWilliamson.Weil.hypercohomology.Sanity
