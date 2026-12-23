import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Witnesses.SubsetFamily
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.EdgeSubcomplexEquivalence
import Canon.Lemmas.SSet.UliftEquivalence
import Canon.RepresentationTheory.GeometricLanglands.Factorization.UnitCategory

/-!
# Tests for factorization categories without units

* Functors of two variables over `V` factor through the product of a factorization category.
* The sets of functions on nonempty finite sets form a factorization category.
* The identity is the vacuum functor of the unit factorization category.
-/

namespace SSet.FactorizationCategory

universe w u

open CategoryTheory SSet Simplicial InfinityCat ComplementaryLemmas

variable {P : Type u} {V : PresentableBase.{w, u}}

theorem pt_mem_disjointUnions (A : PointFamily P) (hA : ∀ i, (A.set i).Nonempty) :
    A.pt ∈ (PointFamily.disjointUnions P).obj (Opposite.op ⦋0⦌) :=
  fun _ => ⟨fun j _ hp => ⟨j, rfl, hp⟩, hA⟩

variable [DecidableEq P] {S T : Finset P}

/-- The pair of two nonempty sets. -/
def pairPt (hS : S.Nonempty) (hT : T.Nonempty) : (PointFamily.disjointUnions P : SSet.{u}) _⦋0⦌ :=
  ⟨(PointFamily.pair S T).pt,
    pt_mem_disjointUnions _ (Fin.forall_fin_two.2 ⟨hS, hT⟩)⟩

/-- The union of two nonempty sets. -/
def unionPt (T : Finset P) (hS : S.Nonempty) : (PointFamily.disjointUnions P : SSet.{u}) _⦋0⦌ :=
  ⟨(PointFamily.single (S ∪ T)).pt, pt_mem_disjointUnions _ fun _ => hS.inl⟩

/-- The morphism that joins two disjoint nonempty sets. -/
def unionEdge (h : Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty) :
    Edge (pairPt hS hT) (unionPt T hS) :=
  Edge.mk ⟨(PointFamily.edge (PointFamily.union h)).edge, edge_mem_edgeSubcomplex
    (x := pairPt hS hT) (y := unionPt T hS) (PointFamily.edge (PointFamily.union h))
    ⟨PointFamily.isUnion_union h, Fin.forall_fin_two.2 ⟨hS, hT⟩⟩⟩
    (Subtype.ext (PointFamily.edge (PointFamily.union h)).src_eq)
    (Subtype.ext (PointFamily.edge (PointFamily.union h)).tgt_eq)

variable (C : FactorizationCategory P V)

/-- The product of `C_S` and `C_T` as a morphism over `V`. -/
noncomputable def productEdge (h : Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty) :=
  (Ulift.edgeUp.{u + 1} (unionEdge h hS hT)).map C.toMap

/-- **Functors of two variables over `V` factor through the product.** -/
theorem exists_factor (h : Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty)
    {D : (commutativeModulesOver PrLTensor.proj V : SSet.{u + 1}) _⦋0⦌}
    (K : Edge (C.toMap.app _ ⟨pairPt hS hT⟩) D)
    (φ : nerveEquiv ((commutativeModulesOver.proj PrLTensor.proj V).app _
        (C.toMap.app _ ⟨unionPt T hS⟩)) ⟶
      nerveEquiv ((commutativeModulesOver.proj PrLTensor.proj V).app _ D))
    (hφ : arrowBelow (commutativeModulesOver.proj PrLTensor.proj V) (C.productEdge h hS hT) ≫ φ =
      arrowBelow (commutativeModulesOver.proj PrLTensor.proj V) K) :
    ∃ G : Edge _ D, Nonempty (Edge.CompStruct (C.productEdge h hS hT) G K) :=
  let ⟨G, _, hG⟩ := (C.isCoCartesianEdge (unionEdge h hS hT).edge).exists_comp_eq K φ hφ
  ⟨G, hG⟩

/-- **The sets of functions on nonempty finite sets are a factorization category.** -/
theorem exists_subsetFamily (P : Type) {X : Type} (x₀ : X) :
    ∃ C : FactorizationCategory P (SubsetFamily.base P x₀),
      C.toMap ≫ (commutativeModulesOver PrLTensor.proj _).ι ≫
          commutativeModules.forget PrLTensor.proj =
        SSet.uliftFunctor.{1, 0}.map (PointFamily.disjointUnions P).ι ≫
          setsMap (SubsetFamily.functions P x₀) ≫ PowerSets.map :=
  ⟨(SubsetFamily.category P x₀).toFactorizationCategory, (Category.assoc _ _ _).trans
    (congrArg (SSet.uliftFunctor.{1, 0}.map (PointFamily.disjointUnions P).ι ≫ ·)
      (SubsetFamily.toPresentable_category x₀))⟩

end SSet.FactorizationCategory

namespace SSet.VacuumFunctor

universe w u

open ComplementaryLemmas

/-- The identity is the vacuum functor of the unit factorization category. -/
noncomputable def vect (P : Type u) (V : PresentableBase.{w, u}) :
    VacuumFunctor (LaxFactorizationCategory.vect P V) where
  toLaxUnitalFunctor := .id _
  isStrictlyUnital _ he := he

end SSet.VacuumFunctor
