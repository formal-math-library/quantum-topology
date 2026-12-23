import Canon.DerivedGeometry.ClassifyingStack
import Canon.DerivedGeometry.MappingStack
import Canon.DerivedGeometry.SupportedCoherent
import Canon.RepresentationTheory.GeometricLanglands.Betti.Verlinde
import Mathlib.Analysis.Complex.Basic

/-!
# The coherent Verlinde category

For an affine group scheme `Ǧ` over the complex numbers, the derived stack `Loc_Ǧ(T²)` of local
systems on the torus consists of the maps from the torus to the classifying stack `pt/Ǧ`.  The
coherent Verlinde category is formed by the coherent sheaves on it whose support is proper over
`Loc_Ǧ(S¹) = Ǧ/Ǧ` under restriction to the second loop.  The support is read on complex points,
which are given by the pairs of commuting monodromies.

## Main definitions

* `ComplementaryLemmas.TorusSheaves.torusLocalSystems Z`: the stack of local systems on the torus.
* `ComplementaryLemmas.TorusSheaves.support η F`: the support of a quasi-coherent sheaf on it.
* `AlgebraicGeometry.coherentVerlinde`: the coherent Verlinde category.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.TorusSheaves

/-- The torus, given as the classifying space of its fundamental group `ℤ²`. -/
abbrev torus : SSet.{1} :=
  nerve (ActionCategory (Multiplicative (ℤ × ℤ)) PUnit.{2})

/-- The stack `Loc_Ǧ(T²)` of local systems on the torus, for `Z = pt/Ǧ`: the derived stack of maps
from the torus to `Z`. -/
abbrev torusLocalSystems (Z : Prestack ℂ) : Prestack ℂ :=
  Prestack.mappingStack torus Z

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- The classical topology of the complex points of `Ǧ = Spec H`, the coarsest one in which all
regular functions are continuous. -/
@[instance_reducible]
def classicalTopology : TopologicalSpace (HopfAlgebra.Points ℂ H ℂ) :=
  .induced (fun g (f : H) => g.val.ofConv f) inferInstance

attribute [local instance] classicalTopology

/-- The trivial torsor with commuting automorphisms `a` and `b`, as a functor on `ℤ²`. -/
def monodromy (z : AlgebraicGeometry.commutingPairs (HopfAlgebra.Points ℂ H ℂ)) :
    ActionCategory (Multiplicative (ℤ × ℤ)) PUnit.{2} ⥤
      (ClassicalPrestack.classifying (affineGroupFunctor ℂ H)).obj where
  obj _ := (⟨.of ℂ ℂ, PUnit.unit⟩ :
    ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor ℂ H)))
  map {_ _} m := (⟨𝟙 _, (z.1.1 ^ m.val.toAdd.1 * z.1.2 ^ m.val.toAdd.2 :
    HopfAlgebra.Points ℂ H ℂ), rfl⟩ : ActedFunctor.QuotientPoint.Hom _ _)
  map_id _ := by
    refine ActedFunctor.QuotientPoint.Hom.ext rfl ?_
    change z.1.1 ^ (0 : ℤ) * z.1.2 ^ (0 : ℤ) = (1 : HopfAlgebra.Points ℂ H ℂ)
    rw [zpow_zero, zpow_zero, one_mul]
  map_comp m n := by
    refine ActedFunctor.QuotientPoint.Hom.ext rfl ?_
    change z.1.1 ^ (n.val.toAdd.1 + m.val.toAdd.1) * z.1.2 ^ (n.val.toAdd.2 + m.val.toAdd.2) =
      (z.1.1 ^ n.val.toAdd.1 * z.1.2 ^ n.val.toAdd.2 : HopfAlgebra.Points ℂ H ℂ) *
        (z.1.1 ^ m.val.toAdd.1 * z.1.2 ^ m.val.toAdd.2)
    have h : Commute z.1.1 z.1.2 := z.2
    rw [zpow_add, zpow_add]
    exact (h.zpow_zpow _ _).mul_mul_mul_comm _ _

/-- The map from the torus to the classifying prestack with monodromies `a` and `b` along the two
loops. -/
def localSystem (z : AlgebraicGeometry.commutingPairs (HopfAlgebra.Points ℂ H ℂ)) :
    torus ⟶ (classifyingPoints ℂ H).left :=
  nerveMap (monodromy z)

/-- It lies over the complex numbers. -/
theorem localSystem_hom (z : AlgebraicGeometry.commutingPairs (HopfAlgebra.Points ℂ H ℂ)) :
    localSystem z ≫ (classifyingPoints ℂ H).hom =
      SSet.const ((animatedAlgebras.ofAlgebraFunctor ℂ).app _
        (ComposableArrows.mk₀ (CommAlgCat.of ℂ ℂ))) := by
  let π : (classifyingPoints ℂ H).left ⟶ nerve (CommAlgCat.{0} ℂ) :=
    (ClassicalPrestack.classifying (affineGroupFunctor ℂ H)).pointsProjection
  have h : localSystem z ≫ π = SSet.const (ComposableArrows.mk₀ (CommAlgCat.of ℂ ℂ)) := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => rfl
  change localSystem z ≫ π ≫ animatedAlgebras.ofAlgebraFunctor ℂ = _
  rw [← Category.assoc, h]
  exact SSet.const_comp _ _

variable {Z : Prestack ℂ} (η : classifyingPoints ℂ H ⟶ Z.obj)

/-- The complex point of `Loc_Ǧ(T²)` given by commuting monodromies `a` and `b`. -/
def complexPoint (z : AlgebraicGeometry.commutingPairs (HopfAlgebra.Points ℂ H ℂ)) :
    (torusLocalSystems Z).points _⦋0⦌ :=
  SSet.yonedaEquiv (InfinityCat.fibrewisePower.lift (K := torus) (X := Z.obj)
    (T := Over.mk (SSet.const ((animatedAlgebras.ofAlgebraFunctor ℂ).app _
      (ComposableArrows.mk₀ (CommAlgCat.of ℂ ℂ))) : Δ[0] ⟶ animatedAlgebras ℂ))
    (fst _ _ ≫ localSystem z ≫ η.left)
    (congrArg (fst _ _ ≫ ·) (((Category.assoc _ _ _).trans
      (congrArg (localSystem z ≫ ·) (Over.w η))).trans (localSystem_hom z)))).left

/-- The *support* of a quasi-coherent sheaf `F` on `Loc_Ǧ(T²)`: the pairs of commuting monodromies
at which `F` is not zero.  That is, some base change of the fibre of `F` at this complex point has
homology. -/
def support (F : (Prestack.QCoh (torusLocalSystems Z) : SSet.{1}) _⦋0⦌) :
    Set (AlgebraicGeometry.commutingPairs (HopfAlgebra.Points ℂ H ℂ)) :=
  {z | ∃ y, Nonempty (SSet.Edge (complexPoint η z) y.1.1) ∧
    ∃ a n, ¬ ((tupleOf (Prestack.sectionValue _ F y)).obj a).toDGModule.HomologyVanishes n}

end ComplementaryLemmas.TorusSheaves

open ComplementaryLemmas.TorusSheaves

attribute [local instance] classicalTopology

/-- The coherent Verlinde category `Coh_{prop/2}(Loc_Ǧ(T²))`: the full subcategory of the coherent
sheaves on `Loc_Ǧ(T²)` whose support is proper over `Loc_Ǧ(S¹) = Ǧ/Ǧ` under restriction to the
second loop.  Here `η` exhibits `Z` as the classifying stack `pt/Ǧ`, and `Ǧ = Spec H` is an affine
group scheme over `ℂ`, in the source a reductive group.  For `Ǧ` of finite type it is enough to know
the support on complex points, and proper maps are those that are proper in the classical topology.
See more: Ben-Zvi–Nadler, Betti geometric Langlands, §3.8.2 (p. 16).
Catalogue: rt-def-coherent-verlinde-category. -/
def AlgebraicGeometry.coherentVerlinde {H : Type} [CommRing H] [HopfAlgebra ℂ H] {Z : Prestack ℂ}
    {η : classifyingPoints ℂ H ⟶ Z.obj} (_ : IsClassifyingStack ℂ H η) :
    (Prestack.QCoh (torusLocalSystems Z) : SSet.{1}).Subcomplex :=
  Prestack.supportedCoherent (torusLocalSystems Z) ⊤ ⊓
    InfinityCat.fullSubcomplex (Prestack.QCoh (torusLocalSystems Z) : SSet.{1})
      {F | IsProperOverSecondLoop _ (support η F)}
