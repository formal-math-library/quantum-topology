import Canon.CobordismProgram.CalabiYau.Sanity
import Canon.Lemmas.CobordismProgram.CalabiYau.ModelTarget
import Canon.Lemmas.CobordismProgram.CalabiYau.ZeroLift
import Canon.Lemmas.StandardForms.AnySize.FamilyFaces
import Canon.Lemmas.StandardForms.AnySize.SmallExamples
import Canon.Lemmas.StandardForms.AnySize.TraceCalabiYau
import Canon.StandardForms.AnySize.DiscPairs.Sanity
import Canon.StandardForms.AnySize.Noncompact
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Tests for Calabi–Yau objects in any universe

Counits, in every universe unless another is named:

* For small targets the counits are those of `CobordismProgram.IsCounitArrow`.
* A counit starts at the composite of the pair, and maps of targets take counits to counits.
* The counit of an adjunction on two objects is one for its own pair, in particular the identity of
  the identity of an object.
* Going upwards in the 2-category of the unit and `Z` the 2-morphism from `1 ⟶ Z ⟶ 1` to the
  identity of the unit is a counit; the identity of `1 ⟶ Z ⟶ 1` is none, the pair `Z ⟶ 1 ⟶ Z` has
  none, and going downwards neither has `1 ⟶ Z ⟶ 1`.
* The triangle identities are seen: of the parallel endomorphisms of an identity by elements of a
  commutative monoid whose only unit is `1`, exactly `1` is a counit.
* The pair of 1-morphisms is compared by isomorphisms: where there are zero 2-morphisms, a zero
  endomorphism of an identity is no counit.

The counit clause for a theory and a family of 2-morphisms over the round discs:

* In the lowest universe it is `CobordismProgram.IsCounitLift`.
* It holds only when the 2-morphism starts at the value of the theory on the boundary circle, and
  then this 2-morphism has exactly one reading out of the composite of the values on the halves.
* For a theory given by a natural transformation it is about the images of the discs and the halves.
* In the 2-category of the free module of rank one over a ring whose only unit is `1` the
  endomorphism `r` satisfies it exactly when `r = 1`.
* The value on the empty 1-manifold has to be isomorphic to the identity of the unit, not equal.

Calabi–Yau objects:

* The 2-morphism goes on each disc from the value on the boundary circle to the value on the empty
  1-manifold.  Equality of these ends is the right condition, as restriction of families to their
  ends is a fibration.
* In the lowest universe they are those of `CobordismProgram.calabiYauSpace` with dualizable values.
* The theory constant at a unit gives a Calabi–Yau object of every target.
* Example from algebra: in the 2-category of the free module of rank one over a ring whose only unit
  is `1`, the endomorphism `r` gives a Calabi–Yau object exactly when `r = 1`, and by equivariance
  there is no other; a linear form on a commutative algebra gives one exactly when its trace pairing
  is perfect.
* Example with another value than the unit: the object `Z`, whose `dim Z` is not the identity.
-/

namespace StandardForms.AnySize.NoncompactSanity

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle
open CobordismProgram hiding IsCounitArrow IsCutDiscValue calabiYauSpace pairLevels cellFamilies
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)
open HigherCat.monotoneSquareHo HigherCat.monotoneSquareNerve

/-! ### Counits -/

/-- For small targets the counits are the small ones. -/
theorem isCounitArrow_iff_small {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y)
    (t : ((pairLevels Y _⦋2⦌) _⦋0⦌) _⦋0⦌) (e : HoArrow (pairLevels Y _⦋1⦌)) :
    IsCounitArrow Y hY t e ↔ CobordismProgram.IsCounitArrow Y hY t e :=
  AnySize.isCounitArrow_iff_small hY t e

section Counits

variable {Y Y' : NUpleSimplicialSpace.{w} 2} (hY : IsCompleteNFoldSegal Y)

/-- A counit starts at the composite that the triangle gives for the pair. -/
theorem isCounitArrow_src {t : ((pairLevels Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {e : HoArrow (pairLevels Y _⦋1⦌)}
    (h : IsCounitArrow Y hY t e) :
    e.src = (((pairLevels Y).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t := by
  obtain ⟨-, a, ω, η, ε, W, v, -, -, -, rfl, hc, -⟩ := h
  exact hc.endpoints.1.symm.trans (HoArrow.tgt_map _ _)

/-- The counit of an adjunction on two objects is a counit for its own pair. -/
theorem isCounitArrow_counit {a : ULift.{w} (Fin 2) → Y.Obj}
    {ω : (((onObjects Y a) _⦋4⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow ((onObjects Y a) _⦋1⦌)}
    (h : IsTwoDualizableObject.IsAdjunctionCellOf (onObjects Y a) ω η ε) :
    IsCounitArrow Y hY ((((onObjects.forget Y a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (triangleOf (onObjects Y a) ω 0 1 2)) (ε.map ((onObjects.forget Y a).app (op ⦋1⦌))) :=
  AnySize.isCounitArrow_counit Y hY h

/-- The identity of the identity of an object is the counit of the adjunction of that identity with
itself. -/
theorem isCounitArrow_degenerate (o : Y.Obj) :
    IsCounitArrow Y hY (degenerateSimplex (pairLevels Y) 2 (degenerateLevelPoint Y o ⦋0⦌))
      (HoArrow.id (degenerateSimplex (pairLevels Y) 1 (degenerateLevelPoint Y o ⦋0⦌))) :=
  AnySize.isCounitArrow_degenerate Y hY o

/-- A map of targets takes counits to counits. -/
theorem isCounitArrow_map (hY' : IsCompleteNFoldSegal Y') (f : Y ⟶ Y')
    {t : ((pairLevels Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {e : HoArrow (pairLevels Y _⦋1⦌)}
    (h : IsCounitArrow Y hY t e) :
    IsCounitArrow Y' hY' ((((pairLevelsMap f).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t)
      (e.map ((pairLevelsMap f).app (op ⦋1⦌))) :=
  h.map f hY hY'

end Counits

/-- Going upwards there is a 2-morphism from the composite of `1 ⟶ Z` and `Z ⟶ 1` to the identity
of the unit, and it is the counit of an adjunction of the pair. -/
theorem exists_isCounitArrow :
    ∃ e : HoArrow (pairLevels (target true) _⦋1⦌),
      e.src = chainPoint true (ZeroLineChain.alternating 1 true true false) ∧
      e.tgt = chainPoint true (ZeroLineChain.alternating 1 true true true) ∧
      IsCounitArrow (target true)
        ((isSymmetricMonoidalComplete_monotoneSquareGamma true).2 (1 : ℕ))
        (chainPoint true (ZeroLineChain.alternating 2 true false false)) e := by
  obtain ⟨ω, η, ε, h, hω, hs, ht⟩ := counitModel.exists_adjunction
  refine ⟨_, hs, ht, (isCounitArrow_iff_small _ _ _).2
    (upTarget.isCounitArrow (fun a b => ?_) _ (hs.trans (ext_val (by decide)))
      fun a b => ?_)⟩
  · revert a b
    decide
  · rw [ht]
    exact upTarget.alternating_unit a b

/-- The identity of the composite is not a counit: its target is not an identity. -/
theorem not_isCounitArrow_id :
    ¬ IsCounitArrow (target true)
      ((isSymmetricMonoidalComplete_monotoneSquareGamma true).2 (1 : ℕ))
      (chainPoint true (ZeroLineChain.alternating 2 true false false))
      (HoArrow.id (X := monotoneSquareNerve true _⦋1⦌)
        (chainPoint true (ZeroLineChain.alternating 1 true true false))) := by
  rintro ⟨htgt, -⟩
  have h₂ : chainPoint true (ZeroLineChain.alternating 1 true true false) =
      edgeOf (pairLevels (target true))
        (chainPoint true (ZeroLineChain.alternating 2 true false false)) 2 2 := htgt
  exact absurd (congrArg (fun p => (upTarget.diagram p).val 0 1 0 0) h₂) (by decide)

/-- Going upwards nothing is a counit for the pair from `Z` through the unit to `Z`: the arrow
from the unit to `Z` has no right adjoint. -/
theorem not_isCounitArrow_reversed (e : HoArrow (pairLevels (target true) _⦋1⦌)) :
    ¬ IsCounitArrow (target true)
      ((isSymmetricMonoidalComplete_monotoneSquareGamma true).2 (1 : ℕ))
      (chainPoint true (ZeroLineChain.alternating 2 false true false)) e := by
  intro h₀
  obtain ⟨-, a, ω, η, ε, W, v, h, -, hs, ht, -⟩ := (isCounitArrow_iff_small _ _ _).1 h₀
  have hW := counitModel.vertex_eq W (by decide : (0 : Fin 5) ≤ 1) (by decide)
    (hs.trans (counitModel.triangleOf_image a ω 0 1 2))
  exact counitModel.not_adjunction_up h ((hW 1).trans (by erw [ht]; decide))
    ((hW 2).trans (by erw [ht]; decide))

/-- Going downwards nothing is a counit for the pair `1 ⟶ Z ⟶ 1`: the arrow from `Z` to the unit
is left adjoint to nothing. -/
theorem not_isCounitArrow_downward (e : HoArrow (pairLevels (target false) _⦋1⦌)) :
    ¬ IsCounitArrow (target false)
      ((isSymmetricMonoidalComplete_monotoneSquareGamma false).2 (1 : ℕ))
      (chainPoint false (ZeroLineChain.alternating 2 true false false)) e := by
  intro h₀
  obtain ⟨-, a, ω, η, ε, W, v, h, -, hs, ht, -⟩ := (isCounitArrow_iff_small _ _ _).1 h₀
  have hW := counitModel.vertex_eq W (by decide : (0 : Fin 5) ≤ 1) (by decide)
    (hs.trans (counitModel.triangleOf_image a ω 0 1 2))
  exact counitModel.not_adjunction_down h ((hW 1).trans (by erw [ht]; decide))
    ((hW 2).trans (by erw [ht]; decide))

/-- In the 2-category of the unit and `Z` with zero 2-morphisms, the zero endomorphism of the
identity of the unit is no counit for a pair of identities of the unit. -/
theorem not_isCounitArrow_zero (hY : IsCompleteNFoldSegal (zeroSquareGamma.obj (1 : ℕ)))
    (t : ((pairLevels (zeroSquareGamma.obj (1 : ℕ)) _⦋2⦌) _⦋0⦌) _⦋0⦌)
    (ht : ∀ a b, (zeroSquareNerve.square (i := 2) (j := 0) t).val a b 0 0 = true)
    (c : ((zeroSquareNerve _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hc : (zeroSquareNerve.square c).val 0 1 0 1 = false) :
    ¬ IsCounitArrow (zeroSquareGamma.obj (1 : ℕ)) hY t (HoArrow.ofEdge c) := fun h =>
  zeroTarget.not_isCounitArrow ht hY (fun h' =>
    Bool.false_ne_true (hc.symm.trans ((zeroTarget.nonzero_ofEdge_iff c 0 1).1 h')))
    ((isCounitArrow_iff_small _ _ _).1 h)

/-- Of the parallel endomorphisms of the identity of the unit, in the 2-category of the free module
of rank one over a commutative monoid whose only unit is `1`, exactly `1` is a counit: the others
fail a triangle identity. -/
theorem isCounitArrow_ringTarget_iff {M : Type w} [CommMonoid M] [Subsingleton Mˣ] (r : M)
    (t : ((pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋2⦌) _⦋0⦌) _⦋0⦌) :
    IsCounitArrow ((ringTarget M).obj (1 : ℕ))
        ((isSymmetricMonoidalComplete_ringTarget M).2 (1 : ℕ)) t
        (HoArrow.ofEdge ((((ringTarget M).obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
          (traceCell r))) ↔ r = 1 :=
  isCounitArrow_traceCell_iff r t

section Objects

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} {hC : IsSymmetricMonoidalComplete C}

/-! ### The counit clause -/

/-- In the lowest universe the clause is `CobordismProgram.IsCounitLift`. -/
theorem isCounitOnDiscs_iff_small {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
    {hC : IsSymmetricMonoidalComplete C} (x : (circleLifts E C hC) _⦋0⦌) :
    IsCounitOnDiscs hC ((theoriesSmall _ _).inv.app _ ((circleLifts.theory E C hC).app _ x))
        ((familiesSmall _ _).inv.app _ ((circleLifts.family E C hC).app _ x)) ↔
      IsCounitLift E C hC x := by
  obtain ⟨z, rfl⟩ : ∃ z, (pairsSmall E C hC).hom.app _ z = x :=
    ⟨(pairsSmall E C hC).inv.app _ x, ConcreteCategory.congr_hom
      (NatTrans.congr_app (pairsSmall E C hC).inv_hom_id _) x⟩
  rw [← theory_pairsSmall, ← family_pairsSmall]
  exact isCounitOnDiscs_pairsSmall_iff z

section Clause

variable {Z₀ : (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core _⦋0⦌}
  {η : (cellFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0}))) _⦋0⦌}
  {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
  {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌}

/-- The clause holds only when the 2-morphism starts at the value of the theory on the circle. -/
theorem familyAt_source_of_isCounitOnDiscs (h : IsCounitOnDiscs hC Z₀ η) (hT : IsCircleCut E k T) :
    (familyAt C (discEnd 0) (ULift.up k)).app _ η =
      (symmMonoidalFun.evalAt (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)
        (op fun _ => ⦋1⦌) (ULift.up (discArrow E 0 k))).app _ Z₀ := by
  obtain ⟨u, v, q, e, hu, -⟩ := h k T hT
  exact (tgt_sourceArrow_eq_iff hT.1).1 hu.endpoints.2.2.symm

/-- Then the 2-morphism on the disc has exactly one reading `v` as a 2-morphism from the composite
of the values on the two halves of the circle. -/
theorem existsUnique_of_isCounitOnDiscs (h : IsCounitOnDiscs hC Z₀ η) (hT : IsCircleCut E k T) :
    ∃! v, ∃ u : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌),
      HoArrow.IsComposite u (sourceArrow E C k η) (cutArrow E C T Z₀) ∧
        HoArrow.IsComposite u (discCell E C k η) v := by
  obtain ⟨u, v, q, e, hu, hv, -⟩ := h k T hT
  exact ⟨v, ⟨u, hu, hv⟩, fun v' ⟨u', hu', hv'⟩ => eq_of_isComposite_paths hC hu' hv' hu hv⟩

end Clause

/-- For a theory given by a natural transformation the clause says that the image of each disc with
a cut circle becomes, after an invertible 2-morphism at its target, the counit of an adjunction of
the images of the two halves. -/
theorem natTrans_isCounitOnDiscs_iff (α : liftGamma.{w} (ncPart E) ⟶ C) :
    IsCounitOnDiscs hC ((liftedEvalDiscs E C hC).app _ (symmMonoidalFun.ofNatTrans α)).1
        ((liftedEvalDiscs E C hC).app _ (symmMonoidalFun.ofNatTrans α)).2 ↔
      ∀ (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
        (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌), IsCircleCut E k T →
        ∃ q e : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌), q.IsIso ∧
          HoArrow.IsComposite (HoArrow.ofEdge (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
            (((α.app (1 : ℕ)).app cellTop.2).app _ (ULift.up k.1)))) q e ∧
          IsCounitArrow (C.obj (1 : ℕ)) (hC.2 (1 : ℕ))
            (((C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _
              (((α.app (1 : ℕ)).app (op ((appendZeroFunctor 1 1).obj fun _ => ⦋2⦌))).app _
                (ULift.up T))) e :=
  AnySize.natTrans_isCounitOnDiscs_iff α

/-- In the 2-category of the free module of rank one over a commutative monoid whose only unit is
`1`, the endomorphism `r` on every disc satisfies the clause exactly when `r = 1`. -/
theorem isCounitOnDiscs_tracePair_iff [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    (hE : IsOrientationBundle 2 E) {M : Type w} [CommMonoid M] [Subsingleton Mˣ] (r : M) :
    IsCounitOnDiscs (isSymmetricMonoidalComplete_ringTarget M) (tracePair E r).1.1
      (tracePair E r).1.2 ↔ r = 1 :=
  AnySize.isCounitOnDiscs_tracePair_iff E hE r

/-- The value on the empty 1-manifold need not be the identity of the unit, only isomorphic to it:
in the contractible 2-category with two objects a pair whose 2-morphisms end at another 1-morphism
than the identity that ends the two halves of a circle satisfies the clause. -/
theorem isCounitOnDiscs_twoPointPair (hC : IsSymmetricMonoidalComplete twoPointGamma) :
    IsCounitOnDiscs hC (twoPointPair E hC).1.1 (twoPointPair E hC).1.2 ∧
      ∀ k T, (discCell E twoPointGamma k (twoPointPair E hC).1.2).tgt ≠
        edgeOf (pairLevels (twoPointGamma.obj (1 : ℕ)))
          (cutTriangle E twoPointGamma T (twoPointPair E hC).1.1) 2 2 :=
  ⟨AnySize.isCounitOnDiscs_twoPoint E hC _, edgeTarget_twoPointPair_ne E hC⟩

/-! ### Calabi–Yau objects -/

section Families

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

/-- Into a symmetric monoidal complete target restriction of a family of 2-morphisms to its sources
and targets is a fibration.  So a family whose sources and targets are joined by a path to the
values of a theory can be moved to one where they agree: to ask for equality loses nothing. -/
theorem fibration_cellEnds (hC : IsSymmetricMonoidalComplete C) (K : SSet.{w}) :
    Fibration (lift (cellEnds C K 0) (cellEnds C K 1)) :=
  fibration_lift_shapeFace _ (Functor.uncurry.obj C) fun d => (hC.2 d.1).2.1 d.2.unop

end Families

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] (hE : IsOrientationBundle 2 E)

/-- The 2-morphism of a Calabi–Yau object goes, on each disc, from the value of its theory on the
boundary circle (`j = 0`) to its value on the empty 1-manifold (`j = 1`). -/
theorem familyAt_end_of_mem_calabiYauSpace {x : (calabiYauData E C) _⦋0⦌}
    (hx : x ∈ (calabiYauSpace hE hC).obj (op ⦋0⦌)) (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (j : Fin 2) :
    (familyAt C (discEnd j) (ULift.up k)).app _ x.2 =
      (symmMonoidalFun.evalAt (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)
        (op fun _ => ⦋1⦌) (ULift.up (discArrow E j k))).app _ x.1 :=
  discValue_end_of_eq k (hx.1 j)

/-- A simplex of pairs belongs to the space exactly when its family has the sources and targets that
its theory gives and its vertices belong to the space. -/
theorem mem_calabiYauSpace_iff_vertices {Δ : SimplexCategoryᵒᵖ}
    (s : (calabiYauData E C).obj Δ) :
    s ∈ (calabiYauSpace hE hC).obj Δ ↔
      (∀ j, (boundaryValues E C j).app Δ s.1 = (cellEnds C _ j).app Δ s.2) ∧
        ∀ i : ⦋0⦌ ⟶ Δ.unop,
          (calabiYauData E C).map i.op s ∈ (calabiYauSpace hE hC).obj (op ⦋0⦌) :=
  AnySize.mem_calabiYauSpace_iff_vertices hE s

/-- In the lowest universe the Calabi–Yau objects are the pairs of `CobordismProgram.calabiYauSpace`
with dualizable values at the oriented points. -/
theorem mem_calabiYauSpace_iff_small {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
    {hC : IsSymmetricMonoidalComplete C} (x : (calabiYauData E C) _⦋0⦌) :
    x ∈ (calabiYauSpace hE hC).obj (op ⦋0⦌) ↔
      (∀ (p : X) (b : OrthonormalBasis (Fin 2) ℝ (E p)),
        CobordismLow.IsDualizable (isSymmetricMonoidalComplete_truncationOne hC).1
          ((liftedEvalOrientedPoint E C p b).app _ x.1)) ∧
      ∃ y ∈ (CobordismProgram.calabiYauSpace E C hC).obj (op ⦋0⦌),
        (circleLifts.theory E C hC).app _ y = (theoriesSmall _ _).hom.app _ x.1 ∧
          (circleLifts.family E C hC).app _ y = (familiesSmall _ _).hom.app _ x.2 := by
  constructor
  · intro h
    have hz := (mem_calabiYauSpace_pairsSmall_iff hE ⟨x, h.1⟩).1 h
    exact ⟨hz.1, _, (CalabiYauSanity.mem_calabiYauSpace_vertex_iff _).2 hz.2,
      ConcreteCategory.congr_hom (NatTrans.congr_app (pairsSmall_theory E C hC) _) ⟨x, h.1⟩,
      ConcreteCategory.congr_hom (NatTrans.congr_app (pairsSmall_family E C hC) _) ⟨x, h.1⟩⟩
  · rintro ⟨hd, y, hy, h₁, h₂⟩
    obtain ⟨z, rfl⟩ : ∃ z, (pairsSmall E C hC).hom.app _ z = y :=
      ⟨(pairsSmall E C hC).inv.app _ y, ConcreteCategory.congr_hom
        (NatTrans.congr_app (pairsSmall E C hC).inv_hom_id _) y⟩
    have key {A B : SSet.{0}} (e : A ≅ B) (a : A _⦋0⦌) : e.inv.app _ (e.hom.app _ a) = a :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id _) a
    have e₁ : z.1.1 = x.1 := by rw [theory_pairsSmall (hC := hC) z, h₁, key]
    have e₂ : z.1.2 = x.2 := by rw [family_pairsSmall (hC := hC) z, h₂, key]
    obtain rfl : z.1 = x := Prod.ext e₁ e₂
    exact (mem_calabiYauSpace_pairsSmall_iff hE z).2
      ⟨hd, (CalabiYauSanity.mem_calabiYauSpace_vertex_iff _).1 hy⟩

/-- In every target the theory constant at a unit gives a Calabi–Yau object. -/
theorem unit_mem_calabiYauSpace (u : (C.obj (0 : ℕ)).Obj) :
    (liftedEvalDiscs E C hC).app _
        (symmMonoidalFun.ofNatTrans (unitTransFrom (liftGamma.{w} (ncPart E)) C u)) ∈
      (calabiYauSpace hE hC).obj (op ⦋0⦌) :=
  unitPair_mem_calabiYauSpace hC hE u

/-- In the 2-category of the free module of rank one over a commutative monoid whose only unit is
`1`, the unit object with the endomorphism `r` on every disc is a Calabi–Yau object exactly when
`r = 1`. -/
theorem tracePair_mem_calabiYauSpace_iff {M : Type w} [CommMonoid M] [Subsingleton Mˣ] (r : M) :
    (tracePair E r).1 ∈
        (calabiYauSpace hE (isSymmetricMonoidalComplete_ringTarget M)).obj (op ⦋0⦌) ↔ r = 1 :=
  AnySize.tracePair_mem_calabiYauSpace_iff E hE r

/-- This 2-category has no other Calabi–Yau object: its 2-morphism is equivariant for the rotations,
so the same on all discs. -/
theorem existsUnique_mem_calabiYauSpace_ringTarget {M : Type w} [CommMonoid M] [Subsingleton Mˣ] :
    ∃! x : (calabiYauData E (ringTarget M)) _⦋0⦌,
      x ∈ (calabiYauSpace hE (isSymmetricMonoidalComplete_ringTarget M)).obj (op ⦋0⦌) := by
  have := pathConnectedSpace_of_isOrientationBundle hE
  refine ⟨_, (tracePair_mem_calabiYauSpace_iff hE 1).2 rfl, fun x hx => ?_⟩
  obtain ⟨r, rfl⟩ := DiscPairsSanity.bijective_tracePair.2 x
  rw [(tracePair_mem_calabiYauSpace_iff hE r).1 hx]

/-- A linear form on an algebra `R` whose only unit is `1`, read as its value at `1`, is a
Calabi–Yau structure exactly when its trace pairing is perfect. -/
theorem tracePair_mem_calabiYauSpace_iff_perfect {R : Type w} [CommRing R] [Subsingleton Rˣ]
    (t : R →ₗ[R] R) :
    (tracePair E (t 1)).1 ∈
        (calabiYauSpace hE (isSymmetricMonoidalComplete_ringTarget R)).obj (op ⦋0⦌) ↔
      Function.Bijective ((LinearMap.mul R R).compr₂ t) := by
  rw [tracePair_mem_calabiYauSpace_iff hE, bijective_tracePairing_iff]
  exact isUnit_iff_eq_one.symm

/-- A linear form on any commutative algebra `R`, read up to units as its value at `1`, is a
Calabi–Yau structure exactly when its trace pairing is perfect. -/
theorem tracePair_mk_mem_calabiYauSpace_iff_perfect {R : Type w} [CommRing R] (t : R →ₗ[R] R) :
    (tracePair E (Associates.mk (t 1))).1 ∈ (calabiYauSpace hE
        (isSymmetricMonoidalComplete_ringTarget (Associates R))).obj (op ⦋0⦌) ↔
      Function.Bijective ((LinearMap.mul R R).compr₂ t) := by
  rw [tracePair_mem_calabiYauSpace_iff hE, bijective_tracePairing_iff]
  exact Associates.mk_eq_one

/-- Example with a value other than the unit: the theory that records where the bordisms are empty,
with values in the 2-category of the unit and `Z` with its 2-morphisms going upwards, gives a
Calabi–Yau object. -/
theorem emptinessPair_mem_calabiYauSpace :
    (emptinessPair E).1 ∈ (calabiYauSpace hE
      (isSymmetricMonoidalComplete_monotoneSquareGamma true)).obj (op ⦋0⦌) :=
  AnySize.emptinessPair_mem_calabiYauSpace E hE

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- Its value at the points is `Z`, and not the unit. -/
theorem liftedEvalOrientedPoint_emptinessPair (p : X) (b : OrthonormalBasis (Fin 2) ℝ (E p)) :
    (square (up := true) ((liftedEvalOrientedPoint E (monotoneSquareGamma true) p b).app _
      (emptinessPair E).1.1)).val 0 0 0 0 = false := by
  rw [← theoriesSmall_evalPoint]
  exact CalabiYauSanity.evalPoint_emptiness p b

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- Its 2-morphisms start at `dim Z`, which is not the identity of the unit, and end at the
identity. -/
theorem familyAt_end_emptinessPair (k : (roundDiscs E : SSet.{0}) _⦋0⦌) (j : Fin 2) :
    (HigherCat.monotoneSquareNerve.square (up := true) (i := 1) (j := 0)
      ((familyAt (monotoneSquareGamma true) (discEnd j) (ULift.up k)).app _
        (emptinessPair E).1.2)).val 0 1 0 0 = decide (j = 1) :=
  (congrArg (fun p => (HigherCat.monotoneSquareNerve.square (up := true) (i := 1) (j := 0)
    p).val 0 1 0 0) (discValue_end (k := k) j (emptinessPair E))).trans (evalAt_emptinessPair E k j)

end Objects

end StandardForms.AnySize.NoncompactSanity
