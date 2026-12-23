import Canon.Lemmas.HigherCat.PointedPair
import Canon.Lemmas.HigherCat.WalkingCells
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.FunctorsToGroupoid
import Canon.FurtherTheorems.TangleHypothesis.Pairs
import Canon.StandardForms.AnySize.TangleFunctors.Proofs.CoherentPieces
import Canon.StandardForms.AnySize.TangleFunctors.Proofs.MonoidalPieces

/-!
# Functors to an `∞`-groupoid of any size

The functors from a lifted diagram to an `∞`-groupoid of any universe form an `∞`-groupoid, because
they do so for small targets.  Conversely, if the functors from a diagram with an object to an
`(∞, n)`-category form an `∞`-groupoid, then so is the target: the constant functors make it a
retract.  Here the functors out of a walking cell are the cells of the target, by a coherent Yoneda
lemma that is decided on small targets again.

## Main results

* `StandardForms.AnySize.isEssentiallyConstant_coherentHom_uliftFunctor`: functors to an
  `∞`-groupoid.
* `StandardForms.AnySize.isWeakEquivalence_evalAt_walkingCell`: the coherent Yoneda lemma for the
  walking cells.
* `StandardForms.AnySize.isEssentiallyConstant_of_coherentHom`: the converse.
-/

universe u w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.Bridge (coherentNatFunctor)
open FurtherTheorems.TangleHypothesis (functorCategory functorCategory.toMap)
open TangleGeneral.Freeness (exists_small_subDiagram)

namespace StandardForms.AnySize

/-- Restriction along an isomorphism of sources is a weak equivalence. -/
theorem isWeakEquivalence_precomp_hom {D : Type} [SmallCategory D] {F F' : D ⥤ SSet.{u}}
    (e : F ≅ F') (X : D ⥤ SSet.{u}) : IsWeakEquivalence (coherentNat.precomp e.hom X) :=
  isWeakEquivalence_of_isIso ((coherentNatFunctor X).map e.hom.op)

variable {N : ℕ}

/-- The objects of the category of functors are the functors. -/
theorem isWeakEquivalence_functorCategory_toMap (A X : NUpleSimplicialSpace.{w} N) :
    IsWeakEquivalence (functorCategory.toMap A X) := by
  refine isWeakEquivalence_precomp_hom
    ⟨_, fst A ((NUpleSimplicialSpace.cell.{w} N).obj (zeroIndex N)), lift_fst _ _, ?_⟩ X
  ext l q ⟨x, ⟨⟨f⟩⟩⟩
  · rfl
  · exact congrArg (fun g => ULift.up (Quot.mk _ g)) (hom_zeroIndex_ext _ _)

variable {X : NUpleSimplicialSpace.{w} N}

/-- If restriction along a map of diagrams is a weak equivalence after the product with a diagram
that has an object, it was one before: the constant maps make it a retract. -/
theorem isWeakEquivalence_precomp_of_whiskerLeft {A E E' : NUpleSimplicialSpace.{w} N} (p : A.Obj)
    (t : E ⟶ E') (h : IsWeakEquivalence (coherentNat.precomp (A ◁ t) X)) :
    IsWeakEquivalence (coherentNat.precomp t X) := by
  let q : Retract (𝟙_ (NUpleSimplicialSpace.{w} N)) A :=
    { i := NUpleSimplicialSpace.constAt _ p
      r := toUnit A
      retract := toUnit_unique _ _ }
  let e : Arrow.mk t ≅ Arrow.mk (𝟙_ _ ◁ t) := Arrow.isoMk (λ_ E).symm (λ_ E').symm (by simp)
  let r : RetractArrow t (A ◁ t) :=
    e.retract.trans (NatTrans.retractArrowApp ((tensoringRight _).map t) q)
  exact .of_retractArrow (r.op.map (coherentNatFunctor X)) h

/-- The walking cell of a larger universe is the lift of the small one. -/
def walkingCellLift (K : Fin N → SimplexCategory) :
    (NUpleSimplicialSpace.cell.{w} N).obj K ≅
      (NUpleSimplicialSpace.cell.{0} N).obj K ⋙ SSet.uliftFunctor.{w, 0} :=
  NatIso.ofComponents
    (fun _ => NatIso.ofComponents
      (fun _ => Equiv.toIso
        { toFun := fun z => ULift.up.{w, 0} (ULift.up.{0, 0} z.down)
          invFun := fun z => ULift.up.{w, 0} z.down.down
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The walking object is represented by its only cell of multi-index zero. -/
def walkingObjectUniversal (N : ℕ) :
    UniversalElement ((NUpleSimplicialSpace.cellSet N).obj (zeroIndex N) ⋙ uliftFunctor.{w, 0})
      (op (zeroIndex N)) where
  elt := ULift.up (Quot.mk _ (𝟙 _))
  arrow _ := (toZero _).op
  map_arrow := by
    rintro d ⟨⟨f⟩⟩
    exact congrArg (fun f => ULift.up (Quot.mk _ f)) (hom_zeroIndex_ext _ _)
  arrow_map _ := Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)

variable (hX : IsCompleteNFoldSegal X)
include hX

/-- A small set of simplices of an `(∞, n)`-category of any size lies in a small `n`-fold Segal
space with Kan complexes as levels, an `∞`-groupoid if the large one is. -/
theorem exists_liftedPiece (T : Set (DiagramSimplex X)) (hT : Small.{0} T) :
    ∃ Z : NUpleSimplicialSpace.{0} N, Nonempty (LiftedPiece T Z) ∧ IsNFoldSegal Z ∧
      (∀ K, SSet.KanComplex (Z.obj K)) ∧ (IsEssentiallyConstant X → IsEssentiallyConstant Z) := by
  obtain ⟨S, hS, hm⟩ := exists_small_subDiagram (fun s : T => (s.1.1, s.1.2.1)) fun s => s.1.2.2
  obtain ⟨Z, i, hi, hSi, hZ, -, hc⟩ := exists_isKMonoidal_le (m := 0) (Nat.zero_le N)
    ⟨⟨hX.1, hX.2.1, fun i _ => hX.2.2 i, fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
      fun j hj => absurd hj (Nat.succ_ne_zero j)⟩ hS
  exact ⟨Z, ⟨⟨i, hi, fun s hs => hSi _ _ (hm ⟨s, hs⟩)⟩⟩, hZ.1.1, fun K => hZ.1.2.1 K.unop, hc⟩

/-- **The functors from a lifted diagram to an `∞`-groupoid** of any size form an `∞`-groupoid. -/
theorem isEssentiallyConstant_coherentHom_uliftFunctor (A : NUpleSimplicialSpace.{0} N)
    (hc : IsEssentiallyConstant X) :
    IsEssentiallyConstant (coherentHom (𝟭 _) (A ⋙ SSet.uliftFunctor.{w, 0}) X) :=
  isEssentiallyConstant_coherentHom_of_liftedPieces _ (fun K => hX.2.1 K.unop) fun T hT => by
    obtain ⟨Z, hS, -, hZ, hcZ⟩ := exists_liftedPiece hX T hT
    exact ⟨Z, hS, hZ,
      FurtherTheorems.TangleHypothesis.isEssentiallyConstant_coherentHom A (hcZ hc) hZ⟩

/-- **The coherent Yoneda lemma for the walking cells**, for targets of any size: evaluation at the
generic cell is a weak equivalence from the functors out of the walking cell to the cells of the
target. -/
theorem isWeakEquivalence_evalAt_walkingCell (K : Fin N → SimplexCategory) :
    IsWeakEquivalence (coherentNat.evalAt (F := (NUpleSimplicialSpace.cell.{w} N).obj K) (G := X)
      (op K) (ULift.up (Quot.mk _ (𝟙 K)))) := by
  have h := isWeakEquivalence_evalAt_of_liftedPieces (𝟭 _) (fun K => hX.2.1 K.unop) (op K)
    (NUpleSimplicialSpace.genericCell K) fun T hT => by
      obtain ⟨Z, hS, hN, hZ, -⟩ := exists_liftedPiece hX T hT
      exact ⟨Z, hS, hZ, (isWeakEquivalence_functorCategory_toMap _ Z).comp
        (isWeakEquivalence_evalAt_genericCell K hZ hN)⟩
  exact (isWeakEquivalence_precomp_hom (walkingCellLift.{w} K) X).of_comp_left
    ((isWeakEquivalence_functorCategory_toMap _ X).of_comp_left h)

/-- **An `(∞, n)`-category of any size is an `∞`-groupoid** if the functors to it from some diagram
with an object form one. -/
theorem isEssentiallyConstant_of_coherentHom {A : NUpleSimplicialSpace.{w} N} (p : A.Obj)
    (h : IsEssentiallyConstant (coherentHom (𝟭 _) A X)) : IsEssentiallyConstant X := fun K => by
  let y := walkingObjectUniversal.{w} N
  have h' := (y.isWeakEquivalence_section X).comp ((isWeakEquivalence_precomp_of_whiskerLeft p
    ((NUpleSimplicialSpace.cell.{w} N).map (toZero K)) (h K)).comp
      (isWeakEquivalence_evalAt_walkingCell hX K))
  exact (congrArg IsWeakEquivalence (y.coherentNatSection_evalAt_elem X
    (ULift.up (Quot.mk _ (toZero K))))).mp h'

end StandardForms.AnySize
