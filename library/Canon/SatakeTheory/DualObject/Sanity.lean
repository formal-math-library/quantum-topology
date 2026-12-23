import Canon.InfinityCat.Dualisable.Sanity
import Canon.LanglandsStatement.RankOne.PoincareBundle
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeDualPair
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.Example
import Canon.Lemmas.SatakeTheory.DualObject
import Canon.SatakeTheory.DualObject

/-!
# Tests for duals

* A dual is one of an exact pairing in the symmetric monoidal homotopy category; so duality is
  symmetric, a dual is unique up to isomorphism, and an object is dualisable if it has one.
* In an abelian monoid, a symmetric monoidal category with only identities, the dual of an element
  is its inverse: `3` has the dual `-3` and no other among the integers, and none among the naturals.
* An evaluation and a coevaluation alone do not make a dual: they may both be zero.
* The dual of a semifree module with a finite basis is the module of its linear forms.
* The dual of a line bundle is its inverse for the tensor product, which need not be the bundle.
-/

namespace SatakeTheory.DualObjectTests

universe u

open CategoryTheory MonoidalCategory SSet Simplicial InfinityCat InfinityCat.Operators
  InfinityCat.DualisableTests DerivedGeometry DerivedGeometry.Prestack

section General

/-- An object is dualisable exactly if it has a dual. -/
theorem isDualisable_iff_exists {X : SSet.{u}} (p : X ⟶ NFin.{u})
    (x : (underlying p : SSet.{u}) _⦋0⦌) : IsDualisable p x ↔ ∃ y, IsDualObject p x y :=
  Iff.rfl

variable (C : SymmetricMonoidalInfinityCategory.{u})
  (x y y' : (underlying C.proj : SSet.{u}) _⦋0⦌)

/-- A dual is the second object of an exact pairing in the symmetric monoidal homotopy category. -/
theorem isDualObject_iff_nonempty_exactPairing : IsDualObject C.proj x y ↔
    Nonempty (ExactPairing ((underlyingToColours C).obj (hoObj x))
      ((underlyingToColours C).obj (hoObj y))) :=
  isDualObject_iff_exactPairing

/-- If `y` is a dual of `x`, then `x` is a dual of `y`. -/
theorem isDualObject_comm : IsDualObject C.proj x y ↔ IsDualObject C.proj y x :=
  ⟨fun h => h.symm, fun h => h.symm⟩

/-- Two duals of one object are isomorphic in the homotopy category. -/
theorem nonempty_iso_of_isDualObject (h : IsDualObject C.proj x y) (h' : IsDualObject C.proj x y') :
    Nonempty (hoObj y ≅ hoObj y') :=
  h.nonempty_iso h'

/-- If `y` is a dual of `x`, the functor `- ⊗ y` is right adjoint to `- ⊗ x` on the homotopy
category. -/
theorem nonempty_tensorRight_adjunction (h : IsDualObject C.proj x y) :
    Nonempty (tensorRight (underlyingColour x) ⊣ tensorRight (underlyingColour y)) :=
  let ⟨_⟩ := isDualObject_iff_exactPairing.1 h
  ⟨tensorRightAdjunction _ _⟩

/-- A symmetric monoidal functor sends duals to duals. -/
theorem isDualObject_map (D : SymmetricMonoidalInfinityCategory.{u}) {F : C.total ⟶ D.total}
    (hF : IsSymMonFunctor C.proj D.proj F) (h : IsDualObject C.proj x y) :
    IsDualObject D.proj ((underlyingMap F hF.1).app _ x) ((underlyingMap F hF.1).app _ y) :=
  h.map hF

end General

section Monoid

variable {A : Type u} [AddCommMonoid A]

/-- An element of an abelian monoid as an object of the symmetric monoidal category with only
identities. -/
abbrev element (a : A) : (underlying (nerveMap (weightsIndex (A := A))) : SSet.{u}) _⦋0⦌ :=
  ⟨nerveEquiv.symm (one a), one_mem a⟩

/-- Every dual of an element is an element that is inverse to it. -/
theorem exists_eq_element {a : A}
    {y : (underlying (nerveMap (weightsIndex (A := A))) : SSet.{u}) _⦋0⦌}
    (h : IsDualObject _ (element a) y) : ∃ b, y = element b ∧ a + b = 0 := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨⟨c, g⟩, rfl⟩ := nerveEquiv.symm.surjective (α := Weights A) y
  change IsDualPair (homotopyIndex _) _ _ at h
  rw [← toCategory_comp] at h
  have hP := isDualPair_map (P' := weightsIndex (A := A)) (toCategory (Weights A))
    (fun f a b φ hφ => by
      have h' := isHomLift_map_of_comp (toCategory (Weights A)) weightsIndex f φ
      subst_hom_lift (weightsIndex (A := A)) f ((toCategory (Weights A)).map φ)
      exact isCocart _) h
  obtain rfl : c = 1 := congrArg ULift.down hP.2.1
  have hg : (⟨1, g⟩ : Weights A) = one (g 0) :=
    congrArg (Weights.mk 1) (funext fun j : Fin 1 => by fin_cases j; rfl)
  exact ⟨g 0, Subtype.ext (congrArg nerveEquiv.symm hg), add_eq_zero_of_isDualPair (hg ▸ hP)⟩

/-- Value: in an abelian monoid the dual of an element is its inverse. -/
theorem isDualObject_element_iff (a b : A) :
    IsDualObject _ (element a) (element b) ↔ a + b = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, hc, h'⟩ := exists_eq_element h
    have e : one b = one c := nerveEquiv.symm.injective (congrArg Subtype.val hc)
    rwa [show b = c from congrFun (eq_of_heq (Weights.mk.inj e).2) 0]
  · obtain ⟨y, hy⟩ := (isDualisable_iff a).2 ⟨b, h⟩
    obtain ⟨c, rfl, h'⟩ := exists_eq_element hy
    rwa [left_neg_eq_right_neg ((add_comm b a).trans h) h']

/-- Value: among the integers `-3` is the only dual of `3`. -/
theorem isDualObject_three_iff (b : ℤ) :
    IsDualObject _ (element (3 : ℤ)) (element b) ↔ b = -3 :=
  (isDualObject_element_iff 3 b).trans (by omega)

/-- Non-example: among the natural numbers `3` has no dual. -/
theorem not_isDualObject_three (b : ℕ) : ¬ IsDualObject _ (element 3) (element b) := fun h => by
  have := (isDualObject_element_iff 3 b).1 h
  omega

end Monoid

/-- Non-example: let the natural numbers have zero morphisms between any two of them.  Then `1` has
an evaluation and a coevaluation with every object, namely zero, but no dual. -/
theorem not_isDualObject_zeroNat (y : (underlying (nerveMap ZeroNat.index) : SSet.{0}) _⦋0⦌) :
    ¬ IsDualObject _ ⟨nerveEquiv.symm (⟨1, fun _ => 1⟩ : ZeroNat), oneNat_mem⟩ y :=
  fun h => not_isDualisable_zeroNat ⟨y, h⟩

section Modules

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Example: over a differential graded algebra the dual of a semifree module with a finite basis is
the semifree module of its linear forms, on the dual basis. -/
theorem isDualObject_dual {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (M : SemifreeModule R.1.obj) [Fintype M.basis] :
    IsDualObject (modProj (algebraVertex R)) (moduleObject R M) (moduleObject R M.dual) := by
  change IsDualPair _ _ _
  rw [moduleObject_val, moduleObject_val]
  exact isDualPair_dual (isSymmetricMonoidal_modProj R) M

variable (k) in
/-- Example: a dual need not be an inverse, as the zero module shows. -/
theorem exists_isDualObject_not_isTensorOf [Nontrivial k] :
    ∃ M N : (underlying (modProj (algebraVertex (groundSemifree k))) : SSet.{u + 1}) _⦋0⦌,
      IsDualObject _ M N ∧ ¬ ∃ o, IsTensorOf (modProj (algebraVertex (groundSemifree k))) ![M.1, N.1] o ∧
        IsTensorOf (modProj (algebraVertex (groundSemifree k))) ![] o := by
  let : Fintype (zeroSemifree (groundSemifree k)).basis := inferInstanceAs (Fintype PEmpty.{u + 1})
  refine ⟨_, _, isDualObject_dual (zeroSemifree (groundSemifree k)), fun ⟨o, h, h₀⟩ => ?_⟩
  have := ZeroOnPoint.subsingleton_end_zero (k := k)
  exact ZeroOnPoint.not_subsingleton_end_ground (subsingleton_end_of_isTensorOf
    (C := ⟨_, _, isSymmetricMonoidal_modProj (groundSemifree k)⟩) h h₀
    (ZeroOnPoint.isTensorOf_empty_of_isUnitVertex (isUnitVertex_unitObject _)))

variable {Y : Prestack k} {M N : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- The dual of a line bundle is its inverse: the tensor product of the two is a unit. -/
theorem isDualObject_iff_exists_isTensorOf (hM : IsLineBundle Y M) :
    IsDualObject (qcohProj Y) M N ↔ ∃ o : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌,
      IsTensorOf (qcohProj Y) ![M.1, N.1] o ∧ IsTensorOf (qcohProj Y) ![] o :=
  have := quasicategory_dgAlgebra k
  have hY := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y
  isDualObject_iff_isTensorOf (C := ⟨_, qcohProj Y, hY⟩)
    (hM.2.imp fun _ ⟨_, o, h⟩ => ⟨o, h⟩)

/-- For line bundles the dual is that of the theory of the Poincaré bundle. -/
theorem isDualLineBundle_iff (hM : IsLineBundle Y M) (hN : IsLineBundle Y N) :
    FurtherTheory.IsDualLineBundle M N ↔ IsDualObject (qcohProj Y) M N :=
  ⟨fun h => (isDualObject_iff_exists_isTensorOf hM).2 h.2.2,
    fun h => ⟨hM, hN, (isDualObject_iff_exists_isTensorOf hM).1 h⟩⟩

/-- Example: a line bundle on a point whose dual is another line bundle. -/
theorem exists_isDualObject_not_iso :
    ∃ (k : Type) (_ : CommRing k) (_ : Algebra ℚ k) (L M : (QCoh (point k) : SSet.{1}) _⦋0⦌),
      IsLineBundle (point k) L ∧ IsDualObject (qcohProj (point k)) L M ∧
        IsEmpty (hoObj L ≅ hoObj M) := by
  obtain ⟨L, M, -, hM, h, hne⟩ := LanglandsTheory.RankOne.CyclicPicard.exists_generator_and_inverse
  exact ⟨_, inferInstance, inferInstance, M, L, hM, (isDualObject_iff_exists_isTensorOf hM).2 h, hne⟩

end Modules

end SatakeTheory.DualObjectTests
