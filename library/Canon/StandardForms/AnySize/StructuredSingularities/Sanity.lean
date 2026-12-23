import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.CobordismSingularities.Structured.Evaluation.Sanity
import Canon.HigherCat.HomotopyFiberProduct.Sanity
import Canon.Lemmas.Bordism.Higher.TrivialFixedPoint
import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.Lemmas.CobordismSingularities.Structured.ConeVertex
import Canon.Lemmas.HigherCat.CurriedValue
import Canon.Lemmas.HigherCat.HoPullbackGraph
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration
import Canon.Lemmas.StandardForms.AnySize.TheoryArrows
import Canon.StandardForms.AnySize.LoopTheories.Sanity
import Canon.StandardForms.AnySize.StructuredSingularities

/-!
# Tests for the lifted pairs of structured singularities

* Forgetting the arrows of pairs is a weak equivalence onto the homotopy fibre product of functors
  and equivariant maps into the theories with free boundary over those into the framed theories.
* In the lowest universe isomorphisms carry the lifted values at links and cones, the pairs without
  arrows, the maps that forget the smoothings and the lifted evaluation to the small ones, so each
  lifted map is a weak equivalence exactly when the small one is.
* In every universe a functor given by a natural transformation `F` has at a smoothed frame the
  images under `F` of the products with the link; its arrow is the image of the cone, and the target
  of the arrow the image of the link.  The arrows of the identity tell the frames apart, and at a
  wall in a surface the arrow has a singular point.
* A functor, a family of arrows and one of theories over the frames and two paths are the parts of
  exactly one pair, and not every functor goes with every family: in the target with two points the
  constant ones make a pair exactly when their values are equal.
* In every pair an edge leads from the arrow `η_x` at a frame `x` to the value of the theory at the
  half-interval, and for a complete target a path from the value of the functor at the link to the
  target of `η_x`.
* The choice of smoothings is harmless: if forgetting the smoothings is a weak equivalence of frames
  it is one of families and, for a complete target, of pairs; so it is for every datum of length
  one.
* For a complete target evaluation is a weak equivalence exactly when restriction and the values at
  the cones make a homotopy pullback square.
* Over empty links every functor gives one pair over the frames, and without labels of the greatest
  codimension a pair is its functor.
-/

namespace StandardForms.AnySize.StructuredSingularitiesSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
  HigherCat CobordismLurie CobordismSingularities
open CobordismLow (equivariantPostcomp equivariantVertex)
open CobordismLurie.AnyUniverseSanity (compare isIso_compare)
open LoopTheoriesSanity (lowerFramed lowerBoundary isIso_lower objectCell)

universe w

variable {n k : ℕ}

/-! ### The pairs without their arrows -/

/-- A map is a weak equivalence exactly when one joined to it by weak equivalences is. -/
theorem isWeakEquivalence_iff_of_comp_eq {A B A' B' : SSet.{w}} {u : A ⟶ B} {v : A' ⟶ B'}
    {a : A ⟶ A'} {b : B ⟶ B'} (ha : IsWeakEquivalence a) (hb : IsWeakEquivalence b)
    (h : u ≫ b = a ≫ v) : IsWeakEquivalence u ↔ IsWeakEquivalence v :=
  ⟨fun hu => ha.of_comp_left (h ▸ hu.comp hb), fun hv => hb.of_comp_right (h ▸ ha.comp hv)⟩

section Theories

variable (X : StructuredSingularityDatum n (k + 1)) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- The homotopy fibre product of the functors on the shorter datum and the equivariant maps from
the frames to the theories with free boundary over those from the smoothed frames to the framed
theories. -/
noncomputable abbrev theoryPairs : SSet.{w} :=
  hoPullback (liftedLinkValues X C)
    (equivariantPostcomp (liftSSet.{w} X.singularFrames)
      (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C) ≫ liftedForgetFramed X C)

/-- The same with the equivariant maps from the smoothed frames to the theories with free boundary.
-/
noncomputable abbrev smoothTheoryPairs : SSet.{w} :=
  hoPullback (liftedLinkValues X C)
    (equivariantPostcomp (liftSSet.{w} X.smoothFrames)
      (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C))

/-- Forgetting the arrows of a pair over the frames and keeping the theories. -/
noncomputable abbrev toTheoryPairs : liftedStructuredPairs X C ⟶ theoryPairs X C :=
  forgetGraph _ _ _

/-- Forgetting the arrows of a pair over the smoothed frames and keeping the theories. -/
noncomputable abbrev toSmoothTheoryPairs : liftedSmoothPairs X C ⟶ smoothTheoryPairs X C :=
  forgetGraph _ _ _

/-- **The arrows are those of the theories.**  Forgetting them is a weak equivalence onto the
homotopy fibre product of functors and equivariant maps into the theories with free boundary over
those into the framed theories, for every target. -/
theorem isWeakEquivalence_toTheoryPairs :
    IsWeakEquivalence (toTheoryPairs X C) ∧ IsWeakEquivalence (toSmoothTheoryPairs X C) :=
  ⟨isWeakEquivalence_forgetGraph _ _ _, isWeakEquivalence_forgetGraph _ _ _⟩

/-- Forgetting the smoothings, on pairs without arrows. -/
noncomputable def theoryForgetPairs : theoryPairs X C ⟶ smoothTheoryPairs X C :=
  hoPullback.map (𝟙 _) (liftedForgetBoundary X C) (𝟙 _) rfl (liftedForgetPairs_condition X C)

/-- The pair without arrows of a field theory. -/
noncomputable def theoryEvalPairs :
    (symmMonoidalFun (liftGamma.{w} X.bord) C).core ⟶ smoothTheoryPairs X C :=
  hoPullback.lift (liftedEvalStructuredPairs_condition X C)

/-- Forgetting smoothings and forgetting arrows commute. -/
theorem liftedForgetPairs_toSmoothTheoryPairs :
    liftedForgetPairs X C ≫ toSmoothTheoryPairs X C = toTheoryPairs X C ≫ theoryForgetPairs X C :=
  map_forgetGraph _ _ _ _

/-- The theories of the pair of a field theory. -/
theorem liftedEvalStructuredPairs_toSmoothTheoryPairs :
    liftedEvalStructuredPairs X C ≫ toSmoothTheoryPairs X C = theoryEvalPairs X C :=
  lift_forgetGraph _ _

/-- So the arrows do not matter for forgetting the smoothings of pairs ... -/
theorem isWeakEquivalence_forgetPairs_iff :
    IsWeakEquivalence (liftedForgetPairs X C) ↔ IsWeakEquivalence (theoryForgetPairs X C) :=
  isWeakEquivalence_iff_of_comp_eq (isWeakEquivalence_toTheoryPairs X C).1
    (isWeakEquivalence_toTheoryPairs X C).2 (liftedForgetPairs_toSmoothTheoryPairs X C)

/-- ... nor for evaluation. -/
theorem isWeakEquivalence_evalPairs_iff :
    IsWeakEquivalence (liftedEvalStructuredPairs X C) ↔ IsWeakEquivalence (theoryEvalPairs X C) :=
  isWeakEquivalence_iff_of_comp_eq (isWeakEquivalence_id _) (isWeakEquivalence_toTheoryPairs X C).2
    ((liftedEvalStructuredPairs_toSmoothTheoryPairs X C).trans (Category.id_comp _).symm)

end Theories

/-! ### The lowest universe -/

section Lowest

section Families

variable {G S Y' Y : SSet.{0}} [GrpObj G] [ModObj G S] [ModObj (liftSSet.{0} G) Y'] [ModObj G Y]

/-- Equivariant maps out of a lifted space, in the lowest universe, as equivariant maps out of the
small one, along a map `q` of targets that carries the action of the lifted group to that of the
small one. -/
def lowerFamilies (S : SSet.{0}) [ModObj G S] (q : Y' ⟶ Y)
    (hq : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (y : Y'.obj c),
      q.app c (smulApp (liftSSet.{0} G) Y' (ULift.up g) y) = smulApp G Y g (q.app c y)) :
    (equivariantHom (liftSSet.{0} G) (liftSSet.{0} S) Y').toSSet ⟶
      (equivariantHom G S Y).toSSet where
  app m := ↾fun a =>
    ⟨{ app := fun c b => ↾fun s => q.app c (a.1.app c b (ULift.up s))
       naturality := fun {c d} θ b => by
        ext s
        exact (congrArg (q.app d)
          (congrArg (fun f => f (ULift.up s)) (a.1.naturality θ b))).trans
            (NatTrans.naturality_apply q θ _) },
      fun c b g s => (congrArg (q.app c) (a.2 c b (ULift.up g) (ULift.up s))).trans (hq c g _)⟩
  naturality m m' θ := by
    ext a
    rfl

/-- That map is an isomorphism when the map of targets is one. -/
theorem isIso_lowerFamilies (q : Y' ⟶ Y) [IsIso q]
    (hq : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (y : Y'.obj c),
      q.app c (smulApp (liftSSet.{0} G) Y' (ULift.up g) y) = smulApp G Y g (q.app c y)) :
    IsIso (lowerFamilies S q hq) := by
  have hb : ∀ c, Function.Bijective (q.app c) := fun c =>
    (isIso_iff_bijective (q.app c)).1 inferInstance
  have hi : ∀ (c : SimplexCategoryᵒᵖ) (y : Y.obj c), q.app c ((inv q).app c y) = y := fun c y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id q) c) y
  have : ∀ m, IsIso ((lowerFamilies S q hq).app m) := fun m => by
    refine (isIso_iff_bijective _).2 ⟨fun a a' h => ?_, fun a => ?_⟩
    · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext s
      exact (hb c).1 (congrArg (fun t => t.1.app c b (ULift.down s)) h)
    · refine ⟨⟨{ app := fun c b => ↾fun s => (inv q).app c (a.1.app c b (ULift.down s))
                 naturality := fun {c d} θ b => ?_ }, fun c b g s => ?_⟩, ?_⟩
      · ext s
        exact (congrArg ((inv q).app d)
          (congrArg (fun f => f (ULift.down s)) (a.1.naturality θ b))).trans
            (NatTrans.naturality_apply (inv q) θ _)
      · exact (hb c).1 ((hi c _).trans ((a.2 c b (ULift.down g) (ULift.down s)).trans
          ((congrArg (smulApp G Y _) (hi c _).symm).trans (hq c (ULift.down g) _).symm)))
      · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
        ext s
        exact hi c _
  exact NatIso.isIso_of_isIso_app _

end Families

variable (X : StructuredSingularityDatum n (k + 1)) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

section Frames

variable (P : SSet.{0}) [ModObj (orthogonalSing (n - (k + 1))) P]

/-- Families of lifted framed theories, in the lowest universe, as families of small ones. -/
noncomputable def framedFamilies :
    (equivariantHom (liftSSet.{0} (orthogonalSing (n - (k + 1)))) (liftSSet.{0} P)
      (liftedFramedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet ⟶
    (equivariantHom (orthogonalSing (n - (k + 1))) P
      (framedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet :=
  lowerFamilies P (lowerFramed k (n - (k + 1)) X.length_eq C) fun _ _ _ => rfl

/-- Families of lifted theories with free boundary, in the lowest universe, as families of small
ones. -/
noncomputable def boundaryFamilies :
    (equivariantHom (liftSSet.{0} (orthogonalSing (n - (k + 1)))) (liftSSet.{0} P)
      (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet ⟶
    (equivariantHom (orthogonalSing (n - (k + 1))) P
      (boundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet :=
  lowerFamilies P (lowerBoundary k (n - (k + 1)) X.length_eq C) fun _ _ _ => rfl

instance : IsIso (framedFamilies X C P) :=
  have := (isIso_lower k (n - (k + 1)) X.length_eq C).1
  isIso_lowerFamilies _ _

instance : IsIso (boundaryFamilies X C P) :=
  have := (isIso_lower k (n - (k + 1)) X.length_eq C).2
  isIso_lowerFamilies _ _

/-- Restriction to empty free boundary is the small map on families. -/
theorem postcomp_families :
    equivariantPostcomp (liftSSet.{0} P)
        (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C) ≫ framedFamilies X C P =
      boundaryFamilies X C P ≫
        equivariantPostcomp P (loopTheoriesRestriction k (n - (k + 1)) X.length_eq C) :=
  rfl

end Frames

/-- The lifted values at the links are the small ones. -/
theorem liftedLinkValues_lower :
    liftedLinkValues.{0} X C ≫ framedFamilies X C X.smoothFrames =
      compare X.below.bord C ≫ X.linkValues C := by
  ext m Z
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext s
  rfl

/-- The lifted values at the cones are the small ones. -/
theorem liftedConeValues_lower :
    liftedConeValues.{0} X C ≫ boundaryFamilies X C X.smoothFrames =
      compare X.bord C ≫ X.coneValues C := by
  ext m Z
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext s
  rfl

/-- Forgetting the smoothings is the small map on families of framed theories. -/
theorem liftedForgetFramed_lower :
    liftedForgetFramed.{0} X C ≫ framedFamilies X C X.smoothFrames =
      framedFamilies X C X.singularFrames ≫ X.forgetFramed C :=
  rfl

/-- Forgetting the smoothings is the small map on families of theories with free boundary. -/
theorem liftedForgetBoundary_lower :
    liftedForgetBoundary.{0} X C ≫ boundaryFamilies X C X.smoothFrames =
      boundaryFamilies X C X.singularFrames ≫ X.forgetBoundary C :=
  rfl

/-- The lifted pairs over the frames, without their arrows, as small ones. -/
noncomputable def lowerPairs : theoryPairs.{0} X C ⟶ X.pairs C :=
  hoPullback.map (compare X.below.bord C) (boundaryFamilies X C X.singularFrames)
    (framedFamilies X C X.smoothFrames) (liftedLinkValues_lower X C) rfl

/-- The lifted pairs over the smoothed frames, without their arrows, as small ones. -/
noncomputable def lowerSmoothPairs : smoothTheoryPairs.{0} X C ⟶ X.pairsSmooth C :=
  hoPullback.map (compare X.below.bord C) (boundaryFamilies X C X.smoothFrames)
    (framedFamilies X C X.smoothFrames) (liftedLinkValues_lower X C) (postcomp_families X C _)

/-- **The small pairs back.** -/
instance : IsIso (lowerPairs X C) :=
  have := isIso_compare X.below.bord C
  hoPullback.isIso_map _ _ _ _ _

instance : IsIso (lowerSmoothPairs X C) :=
  have := isIso_compare X.below.bord C
  hoPullback.isIso_map _ _ _ _ _

/-- Forgetting the smoothings is the small map on pairs. -/
theorem liftedForgetPairs_lower :
    theoryForgetPairs.{0} X C ≫ lowerSmoothPairs X C = lowerPairs X C ≫ X.forgetPairs C := by
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  congr 1

/-- **The small evaluation back.** -/
theorem liftedEvalStructuredPairs_lower :
    theoryEvalPairs.{0} X C ≫ lowerSmoothPairs X C = compare X.bord C ≫ X.evalPairs C := by
  refine (hoPullback.lift_map _ _ _ _ _ _).trans (Eq.trans ?_ (hoPullback.comp_lift _ _).symm)
  congr 1

/-- **The small theorem back.**  In the lowest universe the four lifted maps of the theorem are weak
equivalences exactly when the small ones are. -/
theorem isWeakEquivalence_lowest_iff :
    (IsWeakEquivalence (liftedForgetFramed.{0} X C) ↔ IsWeakEquivalence (X.forgetFramed C)) ∧
    (IsWeakEquivalence (liftedForgetBoundary.{0} X C) ↔ IsWeakEquivalence (X.forgetBoundary C)) ∧
    (IsWeakEquivalence (liftedForgetPairs.{0} X C) ↔ IsWeakEquivalence (X.forgetPairs C)) ∧
    (IsWeakEquivalence (liftedEvalStructuredPairs.{0} X C) ↔ IsWeakEquivalence (X.evalPairs C)) :=
  have := isIso_compare X.bord C
  ⟨isWeakEquivalence_iff_of_comp_eq (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _)
      (liftedForgetFramed_lower X C),
    isWeakEquivalence_iff_of_comp_eq (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _)
      (liftedForgetBoundary_lower X C),
    (isWeakEquivalence_forgetPairs_iff X C).trans (isWeakEquivalence_iff_of_comp_eq
      (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _) (liftedForgetPairs_lower X C)),
    (isWeakEquivalence_evalPairs_iff X C).trans (isWeakEquivalence_iff_of_comp_eq
      (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _)
      (liftedEvalStructuredPairs_lower X C))⟩

end Lowest

/-! ### Values, in every universe -/

section Values

variable {G S : SSet.{0}} [GrpObj G] [ModObj G S]
  {F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The equivariant map of a functor `Z` at the lift of a vertex `s`, evaluated at the lift of `p`,
is the value of `Z` at the lift of the product of `p` and `s`. -/
theorem evalAt_liftedValues (ι : ∀ x, (F.obj x).X ⊗ S ⟶ (A.obj x.1).obj x.2)
    (hι : ∀ (x y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : x ⟶ y),
      (F.map f).hom ▷ S ≫ ι y = ι x ≫ (Functor.uncurry.obj A).map f)
    (hinv : ∀ (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (g : G.obj c) (m : (F.obj x).X.obj c) (s : S.obj c),
      (ι x).app c (smulApp G (F.obj x).X g m, smulApp G S g s) = (ι x).app c (m, s))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (Z : (symmMonoidalFun (liftGamma.{w} A) C).core _⦋0⦌) (s : S _⦋0⦌)
    (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (p : (F.obj x).X _⦋0⦌) :
    (coherentNat.evalAt (F := liftDiagram.{w} F) x (ULift.up p)).app (op ⦋0⦌)
        (((liftedValues ι hι hinv C).app (op ⦋0⦌) Z).1.app (op ⦋0⦌) (𝟙 _) (ULift.up s)) =
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj (liftGamma.{w} A)) x
        (ULift.up ((ι x).app (op ⦋0⦌) (p, s)))).app (op ⦋0⦌) Z := by
  let _ := coherentNat.modObj (liftSSet.{w} G) (liftDiagram.{w} F) (Functor.uncurry.obj C)
  exact coherentNat.evalAt_curry_pair (F := liftDiagram.{w} F) (S := liftSSet.{w} S)
    (liftedPairing.{w} ι) (liftedPairing_natural hι) _ Z (ULift.up s) x (ULift.up p)

end Values

section Arrows

variable (X : StructuredSingularityDatum n (k + 1)) {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- **Values at the links.**  The theory of a natural transformation `F` at a smoothed frame takes a
framed bordism to the image of its product with the link. -/
theorem evalAt_liftedLinkValues (F : liftGamma.{w} X.below.bord ⟶ C) (s : X.smoothFrames _⦋0⦌)
    (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((framedSuspension k (n - (k + 1)) X.length_eq).obj x).X _⦋0⦌) :
    (coherentNat.evalAt (F := liftDiagram.{w} (framedSuspension k (n - (k + 1)) X.length_eq)) x
        (ULift.up p)).app (op ⦋0⦌)
      (((liftedLinkValues X C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F)).1.app (op ⦋0⦌) (𝟙 _)
        (ULift.up s)) =
      ((F.app x.1).app x.2).app (op ⦋0⦌) (ULift.up ((X.product.1.app x).app (op ⦋0⦌) (p, s))) :=
  (evalAt_liftedValues (F := framedSuspension k (n - (k + 1)) X.length_eq) (A := X.below.bord)
    X.product.1.app X.product_natural X.product_invariant C _ s x p).trans
      (coherentNat.evalAt_ofNatTrans _ _ _)

/-- **Values at the cones.**  The theory with free boundary of a natural transformation `F` at a
smoothed frame takes a bordism with free boundary to the image of its product with the link, the
cones filled in along the free boundary. -/
theorem evalAt_liftedConeValues (F : liftGamma.{w} X.bord ⟶ C) (s : X.smoothFrames _⦋0⦌)
    (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((boundarySuspension k (n - (k + 1)) X.length_eq).obj x).X _⦋0⦌) :
    (coherentNat.evalAt (F := liftDiagram.{w} (boundarySuspension k (n - (k + 1)) X.length_eq)) x
        (ULift.up p)).app (op ⦋0⦌)
      (((liftedConeValues X C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F)).1.app (op ⦋0⦌) (𝟙 _)
        (ULift.up s)) =
      ((F.app x.1).app x.2).app (op ⦋0⦌) (ULift.up ((X.productBdry x).app (op ⦋0⦌) (p, s))) :=
  (evalAt_liftedValues (F := boundarySuspension k (n - (k + 1)) X.length_eq) (A := X.bord)
    X.productBdry X.productBdry_natural X.productBdry_invariant C _ s x p).trans
      (coherentNat.evalAt_ofNatTrans _ _ _)

/-- **The arrow `η_x`.**  At a smoothed frame the arrow of a natural transformation `F` is the image
of the cone on the link. -/
theorem arrowOf_liftedConeValues (F : liftGamma.{w} X.bord ⟶ C) (s : X.smoothFrames _⦋0⦌) :
    (arrowOf X C).app (op ⦋0⦌) (((liftedConeValues X C).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans F)).1.app (op ⦋0⦌) (𝟙 _) (ULift.up s)) =
      ((F.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app (op ⦋0⦌) (ULift.up (X.cone s)) := by
  rw [arrowOf_eq]
  exact evalAt_liftedConeValues X F s ((1 : ℕ), op (morphismIndex n (k + 1))) (halfInterval X)

/-- **`η_x : 1 → Z₀(E_x)`.**  The target of that arrow is the image of the link. -/
theorem target_arrowOf_liftedConeValues (F : liftGamma.{w} X.bord ⟶ C) (s : X.smoothFrames _⦋0⦌) :
    ((C.obj (1 : ℕ)).map (targetHom (arrowDirection X)).op).app (op ⦋0⦌)
        ((arrowOf X C).app (op ⦋0⦌) (((liftedConeValues X C).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans F)).1.app (op ⦋0⦌) (𝟙 _) (ULift.up s))) =
      (((liftGammaMap.{w} X.inclusion ≫ F).app (1 : ℕ)).app (op (morphismIndex n k))).app (op ⦋0⦌)
        (ULift.up (X.linkObject.app (op ⦋0⦌) s)) := by
  refine (congrArg _ (arrowOf_liftedConeValues X F s)).trans ?_
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (ULift.up (X.cone s) : ULift.{w} _))
    ((F.app (1 : ℕ)).naturality (targetHom (arrowDirection X)).op)).symm.trans ?_
  exact congrArg (fun t => ((F.app (1 : ℕ)).app (op (morphismIndex n k))).app (op ⦋0⦌)
    (ULift.up t)) (X.target_cone_linkObject s)

variable (C) in
/-- The target of the arrow of a theory with free boundary. -/
noncomputable abbrev arrowTarget : (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X ⟶
    (C.obj (1 : ℕ)).obj (op (morphismIndex n k)) :=
  liftedEvalLoopHalfInterval k (n - (k + 1)) X.length_eq C ≫ loopTarget (arrowDirection X) C ≫
    objectCell k (n - (k + 1)) X.length_eq C

variable (C) in
/-- It is the value of the restricted theory at the end of the half-interval. -/
theorem arrowTarget_eq : arrowTarget X C =
    liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C ≫ coherentNat.evalAt
      (F := liftDiagram.{w} (framedSuspension k (n - (k + 1)) X.length_eq))
        ((1 : ℕ), op (morphismIndex n k)) (ULift.up X.suspendedEnd) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (LoopTheoriesSanity.liftedEvalLoopHalfInterval_comp_loopTarget k (n - (k + 1)) X.length_eq
      C)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((coherentNat.precomp_evalAt (liftCell.{w} _) _ _).trans ?_))))
  exact congrArg (fun x => coherentNat.evalAt
    (F := liftDiagram.{w} (framedSuspension k (n - (k + 1)) X.length_eq))
      ((1 : ℕ), op (morphismIndex n k)) (ULift.up x)) X.cubeProductCell_top

/-- The value of functors on the shorter datum at the link at a smoothed frame. -/
noncomputable abbrev linkValue (s : X.smoothFrames _⦋0⦌) :
    (symmMonoidalFun (liftGamma.{w} X.below.bord) C).core ⟶
      (C.obj (1 : ℕ)).obj (op (morphismIndex n k)) :=
  coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
    (F := Functor.uncurry.obj (liftGamma.{w} X.below.bord)) ((1 : ℕ), op (morphismIndex n k))
      (ULift.up (X.linkObject.app (op ⦋0⦌) s))

/-- The arrow at a smoothed frame of the identity of the lifted bordisms. -/
noncomputable abbrev identityArrow (s : X.smoothFrames _⦋0⦌) :
    ((liftGamma.{w} X.bord).obj (1 : ℕ)).obj (op (morphismIndex n (k + 1))) _⦋0⦌ :=
  (arrowOf X _).app (op ⦋0⦌) (((liftedConeValues X _).app (op ⦋0⦌)
    (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} X.bord)))).1.app (op ⦋0⦌) (𝟙 _) (ULift.up s))

/-- The arrows of the identity tell the frames apart. -/
theorem forgetSmoothing_eq_of_identityArrow_eq {s s' : X.smoothFrames _⦋0⦌}
    (h : identityArrow.{w} X s = identityArrow.{w} X s') :
    X.forgetSmoothing.app (op ⦋0⦌) s = X.forgetSmoothing.app (op ⦋0⦌) s' :=
  X.forgetSmoothing_eq_of_cone_eq (congrArg ULift.down
    ((arrowOf_liftedConeValues X (𝟙 _) s).symm.trans
      (h.trans (arrowOf_liftedConeValues X (𝟙 _) s'))))

/-- **Domain walls.**  On a surface the arrow of the identity at the standard frame of a wall has a
singular point, at which the upward vector has as value the vector of the frame. -/
theorem exists_mem_identityArrow_wallDatum :
    ∃ z ∈ (ULift.down (identityArrow.{w} (wallDatum 1).toStructured
      ((wallDatum 1).linkFrame PUnit.unit))).1.2.1 (Fin.last 1) (0 : Fin 1),
      z.1.2.2 1 = 1 ∧ (show EuclideanSpace ℝ (Fin 1) from z.2.snd) 0 = 1 := by
  let X := (wallDatum 1).toStructured
  let s := (wallDatum 1).linkFrame PUnit.unit
  obtain ⟨z, hz, h1⟩ := X.exists_mem_cone_last s fun _ => 1
  refine ⟨z, congrArg ULift.down (arrowOf_liftedConeValues X (𝟙 (liftGamma.{w} X.bord)) s) ▸ hz,
    h1 (0 : Fin 1), ?_⟩
  rw [X.snd_eq_of_mem_cone_last s hz, funext h1]
  simp [s, SingularityDatum.linkFrame, SingularityDatum.labelFrame]
  rfl

end Arrows

/-! ### Pairs, in every universe -/

section Pairs

variable (X : StructuredSingularityDatum n (k + 1))

section Parts

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- **The pairs are those of the source.**  A functor on the lifted bordisms of the shorter datum, a
family of arrows over the frames, an equivariant family of theories with free boundary over them and
two paths, from the values of the functor at the links to the framed theories of the family, over
the smoothed frames, and from the arrows to the values of the theories at the half-interval, are the
parts of exactly one pair. -/
theorem existsUnique_pair {K : SSet.{w}}
    (a : K ⟶ (symmMonoidalFun (liftGamma.{w} X.below.bord) C).core)
    (η : K ⟶ liftedArrowFamilies X C X.singularFrames)
    (T : K ⟶ (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1))))
      (liftSSet.{w} X.singularFrames)
      (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet)
    (p : K ⟶ pathSpace (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1))))
      (liftSSet.{w} X.smoothFrames)
      (liftedFramedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet)
    (q : K ⟶ pathSpace (liftedArrowFamilies X C X.singularFrames))
    (hp₀ : a ≫ liftedLinkValues X C = p ≫ pathSpace.ev _ 0)
    (hp₁ : T ≫ equivariantPostcomp (liftSSet.{w} X.singularFrames)
      (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C) ≫ liftedForgetFramed X C =
        p ≫ pathSpace.ev _ 1)
    (hq₀ : η = q ≫ pathSpace.ev _ 0)
    (hq₁ : T ≫ liftedFamilyArrows X C X.singularFrames = q ≫ pathSpace.ev _ 1) :
    ∃! φ : K ⟶ liftedStructuredPairs X C, φ ≫ hoPullback.fst _ _ = lift a η ∧
      φ ≫ hoPullback.snd _ _ = T ∧ φ ≫ hoPullback.path _ _ = pathSpace.pair p q :=
  ⟨hoPullback.mk (lift a η) T (pathSpace.pair p q)
    (by rw [pathSpace.pair_ev, lift_map, Category.comp_id, hp₀, hq₀])
    (by rw [pathSpace.pair_ev, comp_lift, hp₁, hq₁]),
    ⟨hoPullback.mk_fst _ _ _ _ _, hoPullback.mk_snd _ _ _ _ _, hoPullback.mk_path _ _ _ _ _⟩,
    fun _ ⟨h1, h2, h3⟩ => hoPullback.hom_ext (h1.trans (hoPullback.mk_fst _ _ _ _ _).symm)
      (h2.trans (hoPullback.mk_snd _ _ _ _ _).symm) (h3.trans (hoPullback.mk_path _ _ _ _ _).symm)⟩

/-- Forgetting reads a family of framed theories at the frame under a smoothed one, in every
dimension. -/
theorem liftedForgetFramed_apply {m c : SimplexCategoryᵒᵖ}
    (a : (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1))))
      (liftSSet.{w} X.singularFrames)
      (liftedFramedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet.obj m)
    (b : m ⟶ c) (s : X.smoothFrames.obj c) :
    ((liftedForgetFramed X C).app m a).1.app c b (ULift.up s) =
      a.1.app c b (ULift.up (X.forgetSmoothing.app c s)) :=
  rfl

/-- Forgetting reads a family of theories with free boundary at the frame under a smoothed one, in
every dimension. -/
theorem liftedForgetBoundary_apply {m c : SimplexCategoryᵒᵖ}
    (a : (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1))))
      (liftSSet.{w} X.singularFrames)
      (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet.obj m)
    (b : m ⟶ c) (s : X.smoothFrames.obj c) :
    ((liftedForgetBoundary X C).app m a).1.app c b (ULift.up s) =
      a.1.app c b (ULift.up (X.forgetSmoothing.app c s)) :=
  rfl

/-- Forgetting reads a family of arrows at the frame under a smoothed one, in every dimension. -/
theorem liftedForgetArrows_apply {m c : SimplexCategoryᵒᵖ}
    (a : (liftedArrowFamilies X C X.singularFrames).obj m) (b : m ⟶ c) (s : X.smoothFrames.obj c) :
    Functor.HomObj.app ((liftedForgetArrows X C).app m a) c b (ULift.up s) =
      Functor.HomObj.app a c b (ULift.up (X.forgetSmoothing.app c s)) :=
  congrArg (fun b' => Functor.HomObj.app a c b' (ULift.up (X.forgetSmoothing.app c s)))
    (Category.comp_id b)

/-- The arrows of a family of theories are its values at the half-interval. -/
theorem liftedFamilyArrows_apply (S : SSet.{0}) [ModObj (orthogonalSing (n - (k + 1))) S]
    {m c : SimplexCategoryᵒᵖ}
    (a : (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1)))) (liftSSet.{w} S)
      (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet.obj m)
    (b : m ⟶ c) (s : S.obj c) :
    Functor.HomObj.app ((liftedFamilyArrows X C S).app m a) c b (ULift.up s) =
      (liftedEvalLoopHalfInterval k (n - (k + 1)) X.length_eq C).app c (a.1.app c b (ULift.up s)) :=
  rfl

variable (C) in
/-- Forgetting the smoothings keeps the functor and the first path of a pair and restricts its
arrows and its theories. -/
theorem liftedForgetPairs_parts :
    liftedForgetPairs X C ≫ hoPullback.fst _ _ ≫ fst _ _ = hoPullback.fst _ _ ≫ fst _ _ ∧
      liftedForgetPairs X C ≫ hoPullback.fst _ _ ≫ snd _ _ =
        hoPullback.fst _ _ ≫ snd _ _ ≫ liftedForgetArrows X C ∧
      liftedForgetPairs X C ≫ hoPullback.snd _ _ =
        hoPullback.snd _ _ ≫ liftedForgetBoundary X C ∧
      liftedForgetPairs X C ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map (fst _ _) =
        hoPullback.path _ _ ≫ (ihom Δ[1]).map (fst _ _) := by
  have h1 : liftedForgetPairs X C ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ (𝟙 _ ⊗ₘ liftedForgetArrows X C) := hoPullback.map_fst _ _ _ _ _
  have h3 : liftedForgetPairs X C ≫ hoPullback.path _ _ =
      hoPullback.path _ _ ≫ (ihom Δ[1]).map (𝟙 _ ⊗ₘ liftedForgetArrows X C) :=
    hoPullback.map_path _ _ _ _ _
  refine ⟨?_, ?_, hoPullback.map_snd _ _ _ _ _, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) h1).trans
      ((Category.assoc _ _ _).trans (congrArg (hoPullback.fst _ _ ≫ ·)
        ((tensorHom_fst _ _).trans (Category.comp_id _)))))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) h1).trans
      ((Category.assoc _ _ _).trans (congrArg (hoPullback.fst _ _ ≫ ·) (tensorHom_snd _ _))))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ihom Δ[1]).map (fst _ _)) h3).trans
      ((Category.assoc _ _ _).trans (congrArg (hoPullback.path _ _ ≫ ·)
        (((ihom Δ[1]).map_comp _ _).symm.trans (congrArg (ihom Δ[1]).map
          ((tensorHom_fst _ _).trans (Category.comp_id _)))))))

/-- **The arrows of a pair are those of its theories.**  An edge leads from the arrow at a smoothed
frame to the value of the theory at the half-interval. -/
theorem nonempty_edge_arrowAt (P : (liftedSmoothPairs X C) _⦋0⦌) (s : X.smoothFrames _⦋0⦌) :
    Nonempty (SSet.Edge (arrowAt X s ((hoPullback.fst _ _).app (op ⦋0⦌) P).2)
      ((liftedEvalLoopHalfInterval k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌)
        (((hoPullback.snd _ _).app (op ⦋0⦌) P).1.app (op ⦋0⦌) (𝟙 _) (ULift.up s)))) := by
  have hs : X.smoothFrames.map ((⦋0⦌).const ⦋0⦌ 0).op s = s := by
    rw [show ((⦋0⦌).const ⦋0⦌ 0) = 𝟙 _ from Subsingleton.elim _ _, op_id, Functor.map_id_apply]
  obtain ⟨e⟩ := (exists_vertex_hoPullback_iff
    (liftedLinkValues X C ⊗ₘ 𝟙 (liftedArrowFamilies X C X.smoothFrames))
    (lift (equivariantPostcomp (liftSSet.{w} X.smoothFrames)
      (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C))
        (liftedFamilyArrows X C X.smoothFrames)) _ _).1 ⟨P, rfl, rfl⟩
  let ev := ihomEvalAt (liftSSet.{w} X.smoothFrames) (loopUnitArrows (arrowDirection X) C)
    (ULift.up s : ULift.{w} (X.smoothFrames _⦋0⦌))
  let e' := (e.map (snd _ _)).map ev
  have h (a) : ev.app (op ⦋0⦌) a = arrowAt X s a := congrArg (fun t => arrowAt X t a) hs
  exact ⟨SSet.Edge.mk e'.edge (e'.src_eq.trans (h _)) (e'.tgt_eq.trans (h _))⟩

/-- The target of that value is joined to the value of the functor at the link. -/
theorem nonempty_edge_arrowTarget (P : (liftedSmoothPairs X C) _⦋0⦌) (s : X.smoothFrames _⦋0⦌) :
    Nonempty (SSet.Edge ((linkValue X s).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) P).1)
      ((arrowTarget X C).app (op ⦋0⦌) (((hoPullback.snd _ _).app (op ⦋0⦌) P).1.app (op ⦋0⦌) (𝟙 _)
        (ULift.up s)))) := by
  have hs : X.smoothFrames.map ((⦋0⦌).const ⦋0⦌ 0).op s = s := by
    rw [show ((⦋0⦌).const ⦋0⦌ 0) = 𝟙 _ from Subsingleton.elim _ _, op_id, Functor.map_id_apply]
  obtain ⟨e⟩ := (exists_vertex_hoPullback_iff
    (liftedLinkValues X C ⊗ₘ 𝟙 (liftedArrowFamilies X C X.smoothFrames))
    (lift (equivariantPostcomp (liftSSet.{w} X.smoothFrames)
      (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C))
        (liftedFamilyArrows X C X.smoothFrames)) _ _).1 ⟨P, rfl, rfl⟩
  let x := (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
  let v := coherentNat.evalAt (F := liftDiagram.{w} (framedSuspension k (n - (k + 1)) X.length_eq))
    (G := Functor.uncurry.obj C) x (ULift.up X.suspendedEnd)
  let ev := (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1))))
      (liftSSet.{w} X.smoothFrames)
      (liftedFramedLoopTheories k (n - (k + 1)) X.length_eq C).X).ι ≫
    ihomEvalAt _ _ (ULift.up s : ULift.{w} (X.smoothFrames _⦋0⦌)) ≫ v
  let e' := (e.map (fst _ _)).map ev
  have h (a) : ev.app (op ⦋0⦌) a = v.app (op ⦋0⦌) (a.1.app (op ⦋0⦌) (𝟙 _) (ULift.up s)) :=
    congrArg (fun t => v.app (op ⦋0⦌) (a.1.app (op ⦋0⦌) (𝟙 _) (ULift.up t))) hs
  have h1 := (evalAt_liftedValues (F := framedSuspension k (n - (k + 1)) X.length_eq)
    (A := X.below.bord) X.product.1.app X.product_natural X.product_invariant C
      ((hoPullback.fst _ _).app (op ⦋0⦌) P).1 s x X.suspendedEnd).trans
    (congrArg (fun y => (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma
          (Fin n → SimplexCategory)ᵒᵖ) (F := Functor.uncurry.obj (liftGamma.{w} X.below.bord))
        x (ULift.up y)).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) P).1)
      ((congrArg (fun y => (X.product.1.app x).app (op ⦋0⦌) (y, s)) X.suspendedEnd_eq).trans
        (ProductSanity.product_endElement_eq_linkObject X s)))
  have h2 := congrArg (fun f => f.app (op ⦋0⦌) (((hoPullback.snd _ _).app (op ⦋0⦌) P).1.app
    (op ⦋0⦌) (𝟙 _) (ULift.up s))) (arrowTarget_eq X C)
  exact ⟨SSet.Edge.mk e'.edge (e'.src_eq.trans ((h _).trans h1))
    (e'.tgt_eq.trans ((h _).trans h2.symm))⟩

variable (C) in
/-- The target of an arrow out of the unit. -/
noncomputable abbrev targetCell : loopUnitArrows (arrowDirection X) C ⟶
    (C.obj (1 : ℕ)).obj (op (morphismIndex n k)) :=
  loopTarget (arrowDirection X) C ≫ objectCell k (n - (k + 1)) X.length_eq C

/-- The same for a pair over the frames, at the frame under a smoothed one. -/
theorem nonempty_edge_forgetSmoothing (P : (liftedStructuredPairs X C) _⦋0⦌)
    (s : X.smoothFrames _⦋0⦌) :
    Nonempty (SSet.Edge (arrowAt X (X.forgetSmoothing.app (op ⦋0⦌) s)
        ((hoPullback.fst _ _).app (op ⦋0⦌) P).2)
      ((liftedEvalLoopHalfInterval k (n - (k + 1)) X.length_eq C).app (op ⦋0⦌)
        (((hoPullback.snd _ _).app (op ⦋0⦌) P).1.app (op ⦋0⦌) (𝟙 _)
          (ULift.up (X.forgetSmoothing.app (op ⦋0⦌) s))))) ∧
    Nonempty (SSet.Edge ((linkValue X s).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) P).1)
      ((arrowTarget X C).app (op ⦋0⦌) (((hoPullback.snd _ _).app (op ⦋0⦌) P).1.app (op ⦋0⦌) (𝟙 _)
        (ULift.up (X.forgetSmoothing.app (op ⦋0⦌) s))))) := by
  obtain ⟨h1, h2, h3, -⟩ := liftedForgetPairs_parts X C
  have h1' : ((hoPullback.fst _ _).app (op ⦋0⦌) ((liftedForgetPairs X C).app (op ⦋0⦌) P)).1 =
      ((hoPullback.fst _ _).app (op ⦋0⦌) P).1 :=
    congrArg (fun f => f.app (op ⦋0⦌) P) h1
  have h2' : ((hoPullback.fst _ _).app (op ⦋0⦌) ((liftedForgetPairs X C).app (op ⦋0⦌) P)).2 =
      (liftedForgetArrows X C).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) P).2 :=
    congrArg (fun f => f.app (op ⦋0⦌) P) h2
  have h3' : (hoPullback.snd _ _).app (op ⦋0⦌) ((liftedForgetPairs X C).app (op ⦋0⦌) P) =
      (liftedForgetBoundary X C).app (op ⦋0⦌) ((hoPullback.snd _ _).app (op ⦋0⦌) P) :=
    congrArg (fun f => f.app (op ⦋0⦌) P) h3
  have e := nonempty_edge_arrowAt X ((liftedForgetPairs X C).app (op ⦋0⦌) P) s
  have e' := nonempty_edge_arrowTarget X ((liftedForgetPairs X C).app (op ⦋0⦌) P) s
  rw [h2', h3', arrowAt, liftedForgetArrows_apply] at e
  rw [h1', h3'] at e'
  exact ⟨e, e'⟩

/-- **`η_x : 1 → Z₀(E_x)` in every pair.**  For a complete target a path leads from the value of the
functor of a pair at the link at a frame to the target of the arrow of the pair at this frame. -/
theorem nonempty_edge_targetCell (hC : IsSymmetricMonoidalComplete C)
    (P : (liftedStructuredPairs X C) _⦋0⦌) (s : X.smoothFrames _⦋0⦌) :
    Nonempty (SSet.Edge ((linkValue X s).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) P).1)
      ((targetCell X C).app (op ⦋0⦌) (arrowAt X (X.forgetSmoothing.app (op ⦋0⦌) s)
        ((hoPullback.fst _ _).app (op ⦋0⦌) P).2))) := by
  have : SSet.KanComplex ((C.obj (1 : ℕ)).obj (op (morphismIndex n k))) := (hC.2 (1 : ℕ)).2.1 _
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := nonempty_edge_forgetSmoothing X P s
  exact nonempty_edge_of_π₀_mk_eq _ ((SSet.π₀.sound e').trans
    (SSet.π₀.sound (e.map (targetCell X C))).symm)

variable (C) in
/-- The pair of a functor over the smoothed frames consists of its restriction to the shorter datum,
the arrows of its values at the cones, these values and a constant path. -/
theorem liftedEvalStructuredPairs_parts :
    liftedEvalStructuredPairs X C ≫ hoPullback.fst _ _ ≫ fst _ _ =
        (symmMonoidalFun.precomp (liftGammaMap.{w} X.inclusion) C).app (op (zeroIndex n)) ∧
      liftedEvalStructuredPairs X C ≫ hoPullback.fst _ _ ≫ snd _ _ =
        liftedConeValues X C ≫ liftedFamilyArrows X C X.smoothFrames ∧
      liftedEvalStructuredPairs X C ≫ hoPullback.snd _ _ = liftedConeValues X C ∧
      liftedEvalStructuredPairs X C ≫ hoPullback.path _ _ =
        lift ((symmMonoidalFun.precomp (liftGammaMap.{w} X.inclusion) C).app (op (zeroIndex n)))
          (liftedConeValues X C ≫ liftedFamilyArrows X C X.smoothFrames) ≫
            (liftedLinkValues X C ⊗ₘ 𝟙 _) ≫ pathSpace.const _ := by
  have h : liftedEvalStructuredPairs X C ≫ hoPullback.fst _ _ =
      lift ((symmMonoidalFun.precomp (liftGammaMap.{w} X.inclusion) C).app (op (zeroIndex n)))
        (liftedConeValues X C ≫ liftedFamilyArrows X C X.smoothFrames) := hoPullback.lift_fst _
  refine ⟨?_, ?_, hoPullback.lift_snd _, hoPullback.lift_path _⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) h).trans (lift_fst _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) h).trans (lift_snd _ _))

/-- **The pair of a functor.**  That of a natural transformation `F` consists of its restriction to
the shorter datum and of arrows, at a smoothed frame the image of the cone on the link. -/
theorem liftedEvalStructuredPairs_ofNatTrans (F : liftGamma.{w} X.bord ⟶ C) :
    ((hoPullback.fst _ _).app (op ⦋0⦌) ((liftedEvalStructuredPairs X C).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans F))).1 =
      symmMonoidalFun.ofNatTrans (liftGammaMap.{w} X.inclusion ≫ F) ∧
    ∀ s : X.smoothFrames _⦋0⦌, (arrowCell X C).app (op ⦋0⦌) (arrowAt X s
        ((hoPullback.fst _ _).app (op ⦋0⦌) ((liftedEvalStructuredPairs X C).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans F))).2) =
      ((F.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app (op ⦋0⦌) (ULift.up (X.cone s)) := by
  obtain ⟨h1, h2, -, -⟩ := liftedEvalStructuredPairs_parts X C
  refine ⟨?_, fun s => ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) _).trans ?_
    refine (coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
    refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun Δ => ?_))
    exact ConcreteCategory.hom_ext _ _ fun s => rfl
  · have h3 : ((hoPullback.fst _ _).app (op ⦋0⦌) ((liftedEvalStructuredPairs X C).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans F))).2 = (liftedFamilyArrows X C X.smoothFrames).app (op ⦋0⦌)
          ((liftedConeValues X C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F)) :=
      congrArg (fun φ => φ.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F)) h2
    rw [h3]
    exact arrowOf_liftedConeValues X F s

/-- If a pair over the frames restricts to the pair of a natural transformation `F`, its arrow at a
frame with a smoothing is the image of the cone on the smoothed link. -/
theorem arrowAt_of_liftedForgetPairs_eq {F : liftGamma.{w} X.bord ⟶ C}
    {P : (liftedStructuredPairs X C) _⦋0⦌} (hP : (liftedForgetPairs X C).app (op ⦋0⦌) P =
      (liftedEvalStructuredPairs X C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F))
    (s : X.smoothFrames _⦋0⦌) :
    (arrowCell X C).app (op ⦋0⦌) (arrowAt X (X.forgetSmoothing.app (op ⦋0⦌) s)
        ((hoPullback.fst _ _).app (op ⦋0⦌) P).2) =
      ((F.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app (op ⦋0⦌) (ULift.up (X.cone s)) := by
  have h : ((hoPullback.fst _ _).app (op ⦋0⦌) ((liftedForgetPairs X C).app (op ⦋0⦌) P)).2 =
      (liftedForgetArrows X C).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) P).2 :=
    congrArg (fun f => f.app (op ⦋0⦌) P) (liftedForgetPairs_parts X C).2.1
  rw [← (liftedEvalStructuredPairs_ofNatTrans X F).2 s, ← hP, h]
  exact congrArg _ (liftedForgetArrows_apply X _ _ s).symm

end Parts

section TwoPoints

/-- The target with two points, in any universe. -/
abbrev twoPoints (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{w} n :=
  liftGamma.{w} (boolTarget n)

/-- The functor on lifted bordisms that sends everything to one of the two points. -/
noncomputable def constFunctor (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (b : Bool) :
    (symmMonoidalFun (liftGamma.{w} A) (twoPoints n)).core _⦋0⦌ :=
  symmMonoidalFun.ofNatTrans (liftGammaMap.{w}
    { app := fun _ => { app := fun _ => SSet.const (Y := discrete.obj Bool) b } })

/-- The family of theories over `P` that sends everything to one of the two points. -/
noncomputable def constFamily {G : SSet.{0}} [GrpObj G] (P : SSet.{0}) [ModObj G P]
    (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G) (b : Bool) :
    (equivariantHom (liftSSet.{w} G) (liftSSet.{w} P)
      (liftedTheories.{w} F (twoPoints n)).X).toSSet _⦋0⦌ :=
  ⟨Functor.HomObj.ofNatTrans (SSet.const (coherentNat.ofNatTrans
      (F := liftDiagram.{w} F) (G := Functor.uncurry.obj (twoPoints.{w} n))
      { app := fun _ => SSet.const (Y := liftSSet.{w} (discrete.obj Bool)) (ULift.up b) })),
    fun c β g p => by
      refine Subtype.ext (funext fun m => funext fun σ => ?_)
      ext x
      rfl⟩

/-- The family of arrows over the frames that sends everything to one of the two points. -/
noncomputable def constArrows (b : Bool) :
    (liftedArrowFamilies X (twoPoints.{w} n) X.singularFrames) _⦋0⦌ :=
  (liftedFamilyArrows X _ X.singularFrames).app (op ⦋0⦌) (constFamily X.singularFrames
    (boundarySuspension k (n - (k + 1)) X.length_eq) b)

/-- **Not every functor goes with every family.**  If some frame has a smoothing then, in the target
with two points, the functor constant at `b`, the arrows constant at `b'` and the theories constant
at `b''` make a pair exactly when all three are equal. -/
theorem exists_pair_twoPoints_iff (s : X.smoothFrames _⦋0⦌) (b b' b'' : Bool) :
    (∃ P : (liftedStructuredPairs X (twoPoints.{w} n)) _⦋0⦌,
      (hoPullback.fst _ _).app _ P = (constFunctor X.below.bord b, constArrows X b') ∧
        (hoPullback.snd _ _).app _ P = constFamily X.singularFrames
          (boundarySuspension k (n - (k + 1)) X.length_eq) b'') ↔ b = b'' ∧ b' = b'' := by
  refine (exists_vertex_hoPullback_iff _ _ _ _).trans ⟨fun ⟨e⟩ => ⟨?_, ?_⟩, fun h => ?_⟩
  · let e' := (e.map (fst _ _)).map ((equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1))))
        (liftSSet.{w} X.smoothFrames)
        (liftedFramedLoopTheories k (n - (k + 1)) X.length_eq (twoPoints.{w} n)).X).ι ≫
      ihomEvalAt _ _ (ULift.up s) ≫ coherentNat.evalAt
        (F := liftDiagram.{w} (framedSuspension k (n - (k + 1)) X.length_eq))
        (G := Functor.uncurry.obj (twoPoints.{w} n)) ((1 : ℕ), op (morphismIndex n k))
        (ULift.up (ProductSanity.endElement X)))
    exact congrArg ULift.down (e'.src_eq.symm.trans e'.tgt_eq)
  · let e' := (e.map (snd _ _)).map (ihomEvalAt (liftSSet.{w} X.singularFrames)
      (loopUnitArrows (arrowDirection X) (twoPoints.{w} n))
        (ULift.up (X.forgetSmoothing.app (op ⦋0⦌) s)) ≫ arrowCell X (twoPoints.{w} n))
    exact congrArg ULift.down (e'.src_eq.symm.trans e'.tgt_eq)
  · obtain ⟨rfl, rfl⟩ := h
    have h' : (liftedLinkValues X (twoPoints.{w} n)).app _ (constFunctor X.below.bord b') =
        (equivariantPostcomp (liftSSet.{w} X.singularFrames)
          (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq (twoPoints.{w} n)) ≫
            liftedForgetFramed X (twoPoints.{w} n)).app _ (constFamily X.singularFrames
              (boundarySuspension k (n - (k + 1)) X.length_eq) b') := by
      refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun β => ?_))
      ext p
      refine Subtype.ext (funext fun m => funext fun σ => ?_)
      ext x
      rfl
    have h'' : (liftedLinkValues X (twoPoints.{w} n) ⊗ₘ 𝟙 (liftedArrowFamilies X _ _)).app _
        (constFunctor X.below.bord b', constArrows X b') = (lift (equivariantPostcomp
          (liftSSet.{w} X.singularFrames) (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq
            (twoPoints.{w} n)) ≫ liftedForgetFramed X (twoPoints.{w} n))
          (liftedFamilyArrows X _ _)).app _ (constFamily X.singularFrames
              (boundarySuspension k (n - (k + 1)) X.length_eq) b') := Prod.ext h' rfl
    exact ⟨h'' ▸ SSet.Edge.id _⟩

end TwoPoints

section Complete

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- A free action stays free in a larger universe. -/
theorem smulApp_lift_injective {G P : SSet.{0}} [GrpObj G] [ModObj G P]
    (h : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c), Function.Injective fun g => smulApp G P g p)
    (c : SimplexCategoryᵒᵖ) (p : (liftSSet.{w} P).obj c) :
    Function.Injective fun g => smulApp (liftSSet.{w} G) (liftSSet.{w} P) g p :=
  fun _ _ e => congrArg ULift.up (h c (ULift.down p) (congrArg ULift.down e))

/-- The orthogonal group acts freely on the frames. -/
theorem smulApp_singularFrames_injective (c : SimplexCategoryᵒᵖ) (p : X.singularFrames.obj c) :
    Function.Injective fun g => smulApp (orthogonalSing (n - (k + 1))) X.singularFrames g p :=
  CobordismLow.smulApp_frames_injective (E := (X.bundle (Fin.last (k + 1))).Fiber) c p

/-- Over a free action, equivariant families of theories with values in a complete target form a Kan
complex. -/
theorem kanComplex_families {C} (hC : IsSymmetricMonoidalComplete C) {G P : SSet.{0}} [GrpObj G]
    [ModObj G P]
    (h : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c), Function.Injective fun g => smulApp G P g p)
    (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G) :
    SSet.KanComplex
      (equivariantHom (liftSSet.{w} G) (liftSSet.{w} P) (liftedTheories.{w} F C).X).toSSet :=
  have : SSet.KanComplex (liftedTheories.{w} F C).X :=
    coherentNat.kanComplex_of_kanComplex fun d => (hC.2 d.1).2.1 d.2.unop
  Equivariant.kanComplex_equivariantHom (smulApp_lift_injective h)

/-- For a symmetric monoidal complete target the spaces that meet in the pairs are Kan complexes:
the functors, the families over the frames and both kinds of families over the smoothed frames. -/
theorem kanComplex_parts {C} (hC : IsSymmetricMonoidalComplete C) :
    SSet.KanComplex (symmMonoidalFun (liftGamma.{w} X.below.bord) C).core ∧
    SSet.KanComplex (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1))))
      (liftSSet.{w} X.singularFrames)
      (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet ∧
    SSet.KanComplex (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1))))
      (liftSSet.{w} X.smoothFrames)
      (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet ∧
    SSet.KanComplex (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1))))
      (liftSSet.{w} X.smoothFrames)
      (liftedFramedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet :=
  ⟨coherentNat.kanComplex_of_kanComplex fun d => (hC.2 d.1).2.1 d.2.unop,
    kanComplex_families hC (smulApp_singularFrames_injective X)
      (boundarySuspension k (n - (k + 1)) X.length_eq),
    kanComplex_families hC X.smulApp_smoothFrames_injective
      (boundarySuspension k (n - (k + 1)) X.length_eq),
    kanComplex_families hC X.smulApp_smoothFrames_injective
      (framedSuspension k (n - (k + 1)) X.length_eq)⟩

/-- **Evaluation for a complete target.**  It is a weak equivalence exactly when restriction and the
values at the cones make a homotopy pullback square over the values at the links. -/
theorem isWeakEquivalence_liftedEvalStructuredPairs_iff {C} (hC : IsSymmetricMonoidalComplete C) :
    IsWeakEquivalence (liftedEvalStructuredPairs X C) ↔ IsHomotopyPullback
      ((symmMonoidalFun.precomp (liftGammaMap.{w} X.inclusion) C).app (op (zeroIndex n)))
      (liftedConeValues X C) (liftedLinkValues X C)
      (equivariantPostcomp (liftSSet.{w} X.smoothFrames)
        (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C)) := by
  obtain ⟨h, _, _, _⟩ := kanComplex_parts X hC
  have : SSet.KanComplex ((symmMonoidalFun (liftGamma.{w} X.below.bord) C).obj
    (op (zeroIndex n))) := h
  exact (isWeakEquivalence_evalPairs_iff X C).trans
    (isHomotopyPullback_iff (liftedEvalStructuredPairs_condition X C)).symm

/-- **The choice of smoothings is harmless.**  If forgetting the smoothings is a weak equivalence of
the smoothed frames, a Kan complex, onto the frames, it is one of families into every target and,
for a complete one, of pairs. -/
theorem isWeakEquivalence_liftedForget [SSet.KanComplex X.smoothFrames]
    (hX : IsWeakEquivalence X.forgetSmoothing) :
    IsWeakEquivalence (liftedForgetFramed X C) ∧ IsWeakEquivalence (liftedForgetBoundary X C) ∧
      (IsSymmetricMonoidalComplete C → IsWeakEquivalence (liftedForgetPairs X C)) := by
  have := X.isModHom_forgetSmoothing
  have := liftSSet.isModHom_map.{w} (G := orthogonalSing (n - (k + 1))) X.forgetSmoothing
  have : SSet.KanComplex X.singularFrames := extSing.kanComplex _
  have : SSet.KanComplex (liftSSet.{w} X.singularFrames) :=
    CobordismGeneral.Localisation.kanComplex_ulift _
  have : SSet.KanComplex (liftSSet.{w} X.smoothFrames) :=
    CobordismGeneral.Localisation.kanComplex_ulift _
  have hf := Structured.isWeakEquivalence_precomp_of_free
    (G := liftSSet.{w} (orthogonalSing (n - (k + 1)))) (liftSSet.map.{w} X.forgetSmoothing)
    (smulApp_lift_injective (smulApp_singularFrames_injective X))
    (SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map hX)
  refine ⟨hf _, hf _, fun hC => (isWeakEquivalence_forgetPairs_iff X C).2 ?_⟩
  obtain ⟨_, _, _, _⟩ := kanComplex_parts X hC
  exact isWeakEquivalence_hoPullback_map (isWeakEquivalence_id _) (hf _) _ _

/-- **The choice of smoothings is harmless in length one**, where the links are finite coverings of
the labels: isolated singular points, boundaries and walls. -/
theorem isWeakEquivalence_liftedForget_lengthOne (X : StructuredSingularityDatum n 1) :
    IsWeakEquivalence (liftedForgetFramed X C) ∧ IsWeakEquivalence (liftedForgetBoundary X C) ∧
      (IsSymmetricMonoidalComplete C → IsWeakEquivalence (liftedForgetPairs X C)) :=
  have := X.kanComplex_smoothFrames_lengthOne
  isWeakEquivalence_liftedForget X C X.isWeakEquivalence_forgetSmoothing_lengthOne

end Complete

section Degenerate

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

open SimpleData in
/-- **Over empty links** forgetting is an isomorphism of pairs, so every functor gives exactly one
pair over the frames. -/
theorem existsUnique_pair_emptyDatum (d : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (d + 1))
    (Z : (symmMonoidalFun (liftGamma.{w} (emptyDatum d).bord) C).core _⦋0⦌) :
    ∃! P : (liftedStructuredPairs (emptyDatum d) C) _⦋0⦌,
      (liftedForgetPairs (emptyDatum d) C).app (op ⦋0⦌) P =
        (liftedEvalStructuredPairs (emptyDatum d) C).app (op ⦋0⦌) Z := by
  have := (emptyDatum d).isModHom_forgetSmoothing
  have := liftSSet.isModHom_map.{w} (G := orthogonalSing (d + 1 - (0 + 1)))
    (emptyDatum d).forgetSmoothing
  have := isIso_forgetSmoothing_emptyDatum d
  have : IsIso (liftSSet.map.{w} (emptyDatum d).forgetSmoothing) :=
    inferInstanceAs (IsIso (SSet.uliftFunctor.{w, 0}.map _))
  have : IsIso (liftedForgetBoundary (emptyDatum d) C) :=
    equivariantHom.isIso_precomp_equivariantVertex _
  have : IsIso (liftedForgetArrows (emptyDatum d) C) := inferInstanceAs (IsIso
    ((MonoidalClosed.internalHom.map (liftSSet.map.{w} (emptyDatum d).forgetSmoothing).op).app _))
  have h : IsIso (liftedForgetPairs (emptyDatum d) C) := hoPullback.isIso_map _ _ _ _ _
  exact ((isIso_iff_bijective _).1 inferInstance).existsUnique _

open SimpleData in
/-- Over empty links the pair over the frames of a natural transformation `F` has as arrow at a
frame the image of the cone along this frame. -/
theorem exists_pair_emptyDatum (d : ℕ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (d + 1)}
    (F : liftGamma.{w} (emptyDatum d).bord ⟶ C) :
    ∃ P : (liftedStructuredPairs (emptyDatum d) C) _⦋0⦌,
      (liftedForgetPairs (emptyDatum d) C).app (op ⦋0⦌) P =
          (liftedEvalStructuredPairs (emptyDatum d) C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) ∧
        ∀ s : (emptyDatum d).smoothFrames _⦋0⦌, (arrowCell (emptyDatum d) C).app (op ⦋0⦌)
            (arrowAt (emptyDatum d) ((emptyDatum d).forgetSmoothing.app (op ⦋0⦌) s)
              ((hoPullback.fst _ _).app (op ⦋0⦌) P).2) =
          ((F.app (1 : ℕ)).app (op (morphismIndex (d + 1) 1))).app (op ⦋0⦌)
            (ULift.up ((emptyDatum d).cone s)) := by
  obtain ⟨P, hP, -⟩ := existsUnique_pair_emptyDatum d C (symmMonoidalFun.ofNatTrans F)
  exact ⟨P, hP, arrowAt_of_liftedForgetPairs_eq (emptyDatum d) hP⟩

/-- Over an empty space there is exactly one equivariant family in every degree. -/
theorem nonempty_unique_families {G P Y : SSet.{w}} [GrpObj G] [ModObj G P] [ModObj G Y]
    (hP : ∀ c, IsEmpty (P.obj c)) (c : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((equivariantHom G P Y).toSSet.obj c)) :=
  ⟨⟨⟨{ app := fun e _ => ↾fun p => (hP e).elim p
       naturality := fun {e d} θ b => by ext p; exact (hP e).elim p },
      fun e _ _ p => (hP e).elim p⟩⟩,
    fun a => Subtype.ext (Functor.HomObj.ext (funext fun e => funext fun _ => by
      ext p; exact (hP e).elim p))⟩

/-- Over an empty space there is exactly one family of arrows in every degree. -/
theorem nonempty_unique_ihom {P Y : SSet.{w}} (hP : ∀ c, IsEmpty (P.obj c))
    (c : SimplexCategoryᵒᵖ) : Nonempty (Unique (((ihom P).obj Y).obj c)) :=
  ⟨⟨⟨{ app := fun e _ => ↾fun p => (hP e).elim p
       naturality := fun {e d} θ b => by ext p; exact (hP e).elim p }⟩,
    fun a => Functor.HomObj.ext (funext fun e => funext fun _ => by
      ext p; exact (hP e).elim p)⟩⟩

/-- A product with a point is its first factor. -/
theorem isIso_fst_prod {A B : SSet.{w}} (hB : ∀ c, Nonempty (Unique (B.obj c))) :
    IsIso (fst A B) :=
  ⟨lift (𝟙 A) (SSet.const (hB (op ⦋0⦌)).some.default), CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
    (NatTrans.ext (funext fun c => by
      ext p; exact (hB c).elim fun u => u.instSubsingleton.elim _ _)),
    lift_fst _ _⟩

/-- With a point as second factor and a point as base, a homotopy fibre product is its first
factor. -/
theorem isIso_fst_hoPullback {A B Z : SSet.{w}} (f : A ⟶ Z) (g : B ⟶ Z)
    (hB : ∀ c, Nonempty (Unique (B.obj c))) (hZ : ∀ c, Nonempty (Unique (Z.obj c))) :
    IsIso (hoPullback.fst f g) := by
  have hs : ∀ {Y : SSet.{w}}, (∀ c, Nonempty (Unique (Y.obj c))) → ∀ c, Subsingleton (Y.obj c) :=
    fun h c => (h c).elim fun u => u.instSubsingleton
  have hpath : ∀ c, Subsingleton ((pathSpace Z).obj c) :=
    fun c => ⟨fun a b => Functor.HomObj.ext (funext fun e => funext fun _ => by
      ext p; exact (hs hZ e).elim _ _)⟩
  let inv : A ⟶ hoPullback f g := hoPullback.lift (a := 𝟙 A)
    (b := SSet.const (hB (op ⦋0⦌)).some.default)
    (NatTrans.ext (funext fun c => by ext p; exact (hs hZ c).elim _ _))
  refine ⟨inv, ?_, hoPullback.lift_fst _⟩
  refine hoPullback.hom_ext ?_ (NatTrans.ext (funext fun c => by ext p; exact (hs hB c).elim _ _))
    (NatTrans.ext (funext fun c => by ext p; exact (hpath c).elim _ _))
  rw [Category.assoc, hoPullback.lift_fst]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **Without labels of the greatest codimension** a pair, over the frames as over the smoothed
ones, is its functor. -/
theorem isIso_fst_of_isEmpty [IsEmpty X.topBundle.Base] :
    IsIso (hoPullback.fst _ _ ≫ fst _ _ : liftedStructuredPairs X C ⟶
        (symmMonoidalFun (liftGamma.{w} X.below.bord) C).core) ∧
      IsIso (hoPullback.fst _ _ ≫ fst _ _ : liftedSmoothPairs X C ⟶
        (symmMonoidalFun (liftGamma.{w} X.below.bord) C).core) := by
  have hs : ∀ c, IsEmpty ((liftSSet.{w} X.smoothFrames).obj c) := fun c => ⟨fun p =>
    IsEmpty.false (α := X.topBundle.Base) ((ULift.down p).1.1 ⟨Pi.single 0 1, by simp⟩).proj⟩
  have hf : ∀ c, IsEmpty ((liftSSet.{w} X.singularFrames).obj c) := fun c => ⟨fun p =>
    IsEmpty.false (α := X.topBundle.Base)
      ((show C(ExtSimplex c.unop.len, X.TopFrame) from ULift.down p)
        ⟨Pi.single 0 1, by simp⟩).proj⟩
  have hp : ∀ {A B : SSet.{w}}, (∀ c, Nonempty (Unique (A.obj c))) →
      (∀ c, Nonempty (Unique (B.obj c))) → ∀ c, Nonempty (Unique ((A ⊗ B).obj c)) :=
    fun hA hB c => (hA c).elim fun _ => (hB c).elim fun _ =>
      ⟨⟨⟨(default, default)⟩, fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩⟩
  have h1 : IsIso (hoPullback.fst _ _ : liftedStructuredPairs X C ⟶ _) :=
    isIso_fst_hoPullback _ _ (nonempty_unique_families hf)
      (hp (nonempty_unique_families hs) (nonempty_unique_ihom hf))
  have h2 : IsIso (hoPullback.fst _ _ : liftedSmoothPairs X C ⟶ _) :=
    isIso_fst_hoPullback _ _ (nonempty_unique_families hs)
      (hp (nonempty_unique_families hs) (nonempty_unique_ihom hs))
  have := isIso_fst_prod (A := (symmMonoidalFun (liftGamma.{w} X.below.bord) C).core)
    (nonempty_unique_ihom (Y := loopUnitArrows (arrowDirection X) C) hf)
  have := isIso_fst_prod (A := (symmMonoidalFun (liftGamma.{w} X.below.bord) C).core)
    (nonempty_unique_ihom (Y := loopUnitArrows (arrowDirection X) C) hs)
  exact ⟨IsIso.comp_isIso' h1 inferInstance, IsIso.comp_isIso' h2 inferInstance⟩

end Degenerate

end Pairs

end StandardForms.AnySize.StructuredSingularitiesSanity
