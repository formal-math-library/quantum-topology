import Canon.Bordism.Higher.BoundaryTheory
import Canon.Lemmas.StandardForms.AnySize.EmptinessValues
import Canon.Lemmas.StandardForms.AnySize.OrientedPoint
import Canon.Lemmas.StandardForms.AnySize.SmallDiscPairs
import Canon.Lemmas.StandardForms.AnySize.TraceFamilies
import Canon.Lemmas.StandardForms.AnySize.TracePair
import Canon.StandardForms.AnySize.GammaMap

/-!
# Tests for the values of theories on discs and points, in any universe

The values on the discs:

* The pair of a theory on surfaces has the values of this theory on 0- and 1-manifolds and on the
  round discs, also if the theory is the restriction of one on all surfaces.  Its 2-morphisms go from
  the values on the boundary circles to those on the empty 1-manifold, also along moving discs.
* The 2-morphisms move with the disc: there is one map from the space of round discs.  So over a
  path connected base a family with values in the free module of rank one over a ring is one element
  of the ring, not one for each disc.
* Example: the theory that records where the bordisms are empty.

The value at an oriented point:

* For a strict theory it is the value on this point, for a restricted theory that of the theory on
  surfaces.
* The identity has at the point of a frame the point whose coordinate directions go to this frame,
  so other points at other frames; at the opposite frame it has the dual, the other end of a half
  circle.

In the lowest universe these are the notions `evalDiscs` and `oneDimensional.evalPoint` of
`CobordismProgram`.
-/

namespace StandardForms.AnySize.DiscPairsSanity

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} {hC : IsSymmetricMonoidalComplete C}

/-! ### The values of a theory on the discs
-/

/-- The restriction of a theory has its values on 0- and 1-manifolds. -/
theorem theoryRestrict_evalAt (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj k) _⦋0⦌) :
    theoryRestrict E C ≫ symmMonoidalFun.evalAt (A := liftGamma.{w} (oneDimensional E))
        (C ⋙ truncation 1 1) k (ULift.up T) =
      symmMonoidalFun.evalAt (A := liftGamma.{w} (ncPart E)) C ((appendZeroFunctor 1 1).op.obj k)
        (ULift.up T) :=
  restriction_evalAt C E k T

/-- The theory of the pair of `Z` has the values of `Z` on 0- and 1-manifolds. -/
theorem liftedEvalDiscs_theory (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj k) _⦋0⦌) :
    liftedEvalDiscs E C hC ≫ fst _ _ ≫ symmMonoidalFun.evalAt
        (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1) k (ULift.up T) =
      symmMonoidalFun.evalAt (A := liftGamma.{w} (ncPart E)) C ((appendZeroFunctor 1 1).op.obj k)
        (ULift.up T) :=
  theoryRestrict_evalAt k T

/-- The family of the pair of `Z` has on each disc the value of `Z` on this disc. -/
theorem liftedEvalDiscs_family (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    liftedEvalDiscs E C hC ≫ snd _ _ ≫ familyAt C discTop (ULift.up k) =
      symmMonoidalFun.evalAt (A := liftGamma.{w} (ncPart E)) C cellTop.2 (ULift.up k.1) :=
  discFamily_top C E k

/-- A theory on all surfaces restricts to the noncompact part, and the pair of the restriction has
on each disc the value of the theory on this disc. -/
theorem precomp_liftedEvalDiscs_family (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    (symmMonoidalFun.precomp (liftGammaMap.{w} (PBordStrNcGamma.inclusion _ E)) C).app
        (op (zeroIndex 2)) ≫ liftedEvalDiscs E C hC ≫ snd _ _ ≫ familyAt C discTop (ULift.up k) =
      symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2)) C
        cellTop.2 (ULift.up k.1.1) :=
  (congrArg ((symmMonoidalFun.precomp _ C).app (op (zeroIndex 2)) ≫ ·)
    (liftedEvalDiscs_family k)).trans (coherentNat.precomp_evalAt _ _ _)

/-- The 2-morphisms of the pair of `Z` go from the values of its theory on the boundary circles
(`j = 0`) to those on the empty 1-manifold (`j = 1`), over the space of all round discs. -/
theorem liftedEvalDiscs_ends (j : Fin 2) :
    liftedEvalDiscs E C hC ≫ fst _ _ ≫ boundaryValues E C j =
      liftedEvalDiscs E C hC ≫ snd _ _ ≫ cellEnds C _ j :=
  theoryRestrict_boundaryValues E C j

/-- The value of a theory moves with the disc: the values on the discs are those of a map from the
space of round discs. -/
theorem exists_map_of_moving_disc (Z : (symmMonoidalFun (liftGamma.{w} (ncPart E)) C).core _⦋0⦌) :
    ∃ h : liftSSet.{w} (roundDiscs E : SSet.{0}) ⟶ (Functor.uncurry.obj C).obj cellTop,
      ∀ k : (roundDiscs E : SSet.{0}) _⦋0⦌, h.app _ (ULift.up k) =
        (symmMonoidalFun.evalAt (A := liftGamma.{w} (ncPart E)) C cellTop.2 (ULift.up k.1)).app _
          Z := by
  obtain ⟨h, hh⟩ := exists_map_familyAt C discTop ((discValues E C).app _ Z)
  exact ⟨h, fun k => (hh (ULift.up k)).trans (congrArg (fun t =>
    (ConcreteCategory.hom (t.app (op ⦋0⦌))) Z) (discFamily_top C E k))⟩

/-- Over a path connected base the pairs with values in the free module of rank one are the traces
`x ↦ r * x`: there is one theory, and one endomorphism of the unit for all discs, as the family is
equivariant for the rotations. -/
theorem bijective_tracePair [PathConnectedSpace X]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] {M : Type w} [CommMonoid M]
    [Subsingleton Mˣ] : Function.Bijective fun r : M =>
      ((tracePair E r).1 : (calabiYauData E (ringTarget M)) _⦋0⦌) := by
  let top (k : (roundDiscs E : SSet.{0}) _⦋0⦌) (x : (calabiYauData E (ringTarget M)) _⦋0⦌) :=
    (familyAt (ringTarget M) discTop (ULift.up k)).app _ x.2
  have htop : ∀ r k, top k (tracePair E r).1 = traceCell r := fun r k =>
    familyAt_traceCellFaces (K := liftSSet.{w} (roundDiscs E : SSet.{0})) r (ULift.up k)
  obtain ⟨k₀⟩ := exists_roundDisc E
  refine ⟨fun r r' h => bijective_traceCell.1 ((htop r k₀).symm.trans
    ((congrArg (top k₀) h).trans (htop r' k₀))), fun x => ?_⟩
  obtain ⟨r, hr⟩ := bijective_traceCell.2 (top k₀ x)
  obtain ⟨h, hh⟩ := exists_map_familyAt (ringTarget M) discTop x.2
  have := subsingleton_π₀_roundDiscs E
  refine ⟨r, Prod.ext ?_ ?_⟩
  · exact (subsingleton_coherentNat_ringTarget _ (𝟭 _) _).elim _ _
  · refine traceFamily_ext fun k => ?_
    have h₁ : h.app (op ⦋0⦌) (ULift.up k₀) = h.app (op ⦋0⦌) (ULift.up k.down) :=
      app_eq_of_subsingleton_π₀ h k₀ k.down
    exact (htop r k.down).trans (hr.trans ((hh (ULift.up k₀)).symm.trans
      (h₁.trans (hh (ULift.up k.down)))))

/-- Over a point with the trivial plane bundle there are two pairs with values in the free module of
rank one over the field with two elements. -/
theorem card_pairs_trivialBundle :
    Nat.card ((calabiYauData (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
      (ringTarget (ZMod 2))) _⦋0⦌) = 2 :=
  (Nat.card_congr (Equiv.ofBijective _ bijective_tracePair)).symm.trans (Nat.card_zmod 2)

/-- Over a point with the trivial plane bundle the pair of the theory that records where the
bordisms are empty has on every disc a 2-morphism from an endomorphism of the unit other than the
identity, the value on the circle, to the identity, the value on the empty 1-manifold. -/
theorem liftedEvalDiscs_emptiness_trivialBundle :
    ∀ (k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌)
      (u : Fin 2), (monotoneSquareNerve.square (up := true) (i := 1) (j := 1)
        ((familyAt (monotoneSquareGamma true) discTop (ULift.up k)).app _
          ((liftedEvalDiscs _ (monotoneSquareGamma true)
            (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _
              (symmMonoidalFun.ofNatTrans (emptinessLifted _))).2)).val 0 1 u u =
                decide (u = 1) := fun k u =>
  (congrArg (fun p => (monotoneSquareNerve.square (up := true) (i := 1) (j := 1) p).val 0 1 u u)
    ((congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
      (symmMonoidalFun.ofNatTrans (emptinessLifted _))) (liftedEvalDiscs_family
        (hC := isSymmetricMonoidalComplete_monotoneSquareGamma true) k)).trans
          (symmMonoidalFun.evalAt_ofNatTrans (emptinessLifted _) _ _))).trans
            (emptinessLifted_disc k u)

/-! ### The value at an oriented point
-/

/-- A strict theory has at the point of a frame its value on the lifted point. -/
theorem liftedEvalOrientedPoint_ofNatTrans
    (G : liftGamma.{w} (oneDimensional E) ⟶ C ⋙ truncation 1 1) (p : X)
    (b : OrthonormalBasis (Fin 2) ℝ (E p)) :
    (liftedEvalOrientedPoint E C p b).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans G) =
      ((G.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        (ULift.up (oneDimensional.point E p b)) :=
  evalObj_lift_ofNatTrans G _

/-- The restriction of a theory on surfaces has at an oriented point the value of the theory there.
-/
theorem theoryRestrict_liftedEvalOrientedPoint (p : X) (b : OrthonormalBasis (Fin 2) ℝ (E p)) :
    theoryRestrict E C ≫ liftedEvalOrientedPoint E C p b =
      symmMonoidalFun.evalAt (A := liftGamma.{w} (ncPart E)) C
        ((appendZeroFunctor 1 1).op.obj (op (zeroIndex 1)))
          (ULift.up (oneDimensional.point E p b)) :=
  (congrArg (theoryRestrict E C ≫ ·) (symmMonoidalFun.evalObj_eq _ _)).trans
    (theoryRestrict_evalAt _ _)

/-- The identity of the 0- and 1-manifolds has at the point of `b` the point whose structure sends
the `i`th coordinate direction to `b i`. -/
theorem liftedEvalOrientedPoint_identity (p : X) (b : OrthonormalBasis (Fin 2) ℝ (E p))
    (i : Fin 2) : ∃ z ∈ ((liftedEvalOrientedPoint E (liftGamma.{w} (ncPart E)) p b).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (identityLow E))).down.1.1.2 (0 : Fin 1),
      z.1.2.2 = Pi.single i 1 ∧ z.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p (b i) := by
  rw [liftedEvalOrientedPoint_ofNatTrans]
  exact exists_mem_orientedPoint p b i

/-- The identity has different values at different frames. -/
theorem injective_liftedEvalOrientedPoint_identity (p : X) :
    Function.Injective fun b : OrthonormalBasis (Fin 2) ℝ (E p) =>
      (liftedEvalOrientedPoint E (liftGamma.{w} (ncPart E)) p b).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (identityLow E)) := fun b b' h =>
  orientedPoint_injective p (ULift.up_injective
    (((liftedEvalOrientedPoint_ofNatTrans _ p b).symm.trans h).trans
      (liftedEvalOrientedPoint_ofNatTrans _ p b')))

/-- Over a point with the trivial plane bundle the identity has at the standard frame the positive
point: each coordinate direction goes to that coordinate vector. -/
theorem liftedEvalOrientedPoint_identity_trivialBundle :
    ∀ i : Fin 2, ∃ z ∈ ((liftedEvalOrientedPoint (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
        (liftGamma.{0} (ncPart _)) PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ)).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (identityLow _))).down.1.1.2 (0 : Fin 1),
      z.1.2.2 = Pi.single i 1 ∧ z.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) PUnit.unit
        (EuclideanSpace.basisFun (Fin 2) ℝ i) :=
  liftedEvalOrientedPoint_identity PUnit.unit _

/-- Reversing the orientation of the frame gives the dual.  The boundary circle of a disc goes from
the empty manifold to the middle of its cut and back, the coevaluation and the evaluation, and the
middle is two points: up to a positive scaling of the coordinate directions one has the structure of
the value of the identity at `e`, the other that of its value at `e` with the second vector
reversed. -/
theorem liftedEvalOrientedPoint_identity_dual (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    (∀ i, oppositeFrame e i = ![e 0, -e 1] i) ∧
    ∃ y : Bool → ℕ → ℝ, y true ≠ y false ∧ ∀ (σ : Bool) (i : Fin 2), ∃ r : ℝ, 0 < r ∧
      ∃ z ∈ (((((oneDimensional E).obj (1 : ℕ)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
            zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ (modelCut p e)).1.1.2 (0 : Fin 1)),
      ∃ z' ∈ ((liftedEvalOrientedPoint E (liftGamma.{w} (ncPart E)) p
          (if σ then e else oppositeFrame e)).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans (identityLow E))).down.1.1.2 (0 : Fin 1),
        z.1.1.1 = y σ ∧ z.1.2.2 = Pi.single i 1 ∧ z'.1.2.2 = Pi.single i 1 ∧
          z.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p
            (r • (if σ then e else oppositeFrame e) i) ∧
          z'.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p
            ((if σ then e else oppositeFrame e) i) := by
  obtain ⟨y, hy, h⟩ := exists_mem_cutMiddle p e
  refine ⟨oppositeFrame_apply e, y, hy, fun σ i => ?_⟩
  obtain ⟨r, hr, z, hz, h₁, h₂, h₃⟩ := h σ i
  obtain ⟨z', hz', h₂', h₃'⟩ := liftedEvalOrientedPoint_identity.{w} p
    (if σ then e else oppositeFrame e) i
  exact ⟨r, hr, z, hz, z', hz', h₁, h₂, h₂', h₃, h₃'⟩

/-! ### The lowest universe
-/

/-- In the lowest universe the pair of a theory on surfaces is the one of
`CobordismProgram.evalDiscs`. -/
theorem liftedEvalDiscs_small (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))
    (hC : IsSymmetricMonoidalComplete C) :
    liftedEvalDiscs E C hC ≫ ((theoriesSmall _ _).hom ⊗ₘ (familiesSmall _ _).hom) =
      (theoriesSmall (ncPart E) C).hom ≫ evalDiscs E C hC ≫
        lift (circleLifts.theory E C hC) (circleLifts.family E C hC) := by
  rw [← reassoc_of% evalFillings_pairsSmall E C hC, comp_lift, pairsSmall_theory,
    pairsSmall_family]
  rfl

/-- In the lowest universe the value of a theory at an oriented point is the small one. -/
theorem theoriesSmall_hom_evalPoint (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)) (p : X)
    (b : OrthonormalBasis (Fin 2) ℝ (E p)) :
    (theoriesSmall (oneDimensional E) _).hom ≫ oneDimensional.evalPoint E C p b =
      liftedEvalOrientedPoint E C p b :=
  theoriesSmall_evalPoint E C p b

end StandardForms.AnySize.DiscPairsSanity
