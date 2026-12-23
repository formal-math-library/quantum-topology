import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.CobordismSingularities.Structured.LoopTheories.Sanity
import Canon.StandardForms.AnySize.LoopTheories

/-!
# Tests for framed theories with values in a looping, for targets of any size

* In the lowest universe the lifted theories are the small ones, with their actions, restriction and
  the values at the point and at the half-interval.
* In every universe a theory given by a strict map takes the point and the half-interval to the
  images of the lifts of the suspended ones, and its translate by `g` takes a cell to the image of
  its translate by `g⁻¹`; `O(d)` acts on the framed theories as the matrices `diag(g, 1)`.
* The target of the value at the half-interval is the value of the restriction at the framed end.
* In every universe the universal theories are moved by every matrix other than the unit one, and
  take the point and the half-interval off the unit.
* In every universe the integers are a symmetric monoidal complete target with duals, and counting
  with signs is a framed theory with value `1` at the point and `-1` at the negative point.
-/

namespace StandardForms.AnySize.LoopTheoriesSanity

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherBord CobordismLurie CobordismSingularities
open CobordismSingularities.LoopTheorySpacesSanity CobordismSingularities.LoopTheoriesSanity
open LoopMorphismsSanity (generator not_looped_id not_outOfUnit_id)

universe w

variable {n : ℕ}

section Lowest

/-- The map from the values of a small diagram to their lifts in the lowest universe. -/
def up {G : SSet.{0}} [GrpObj G]
    (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G) :
    F ⋙ Mod.forget _ ⟶ liftDiagram.{0} F where
  app x := (AnyUniverseSanity.liftSSetIso (F.obj x).X).inv
  naturality x y f := by
    ext c p
    rfl

variable (k d : ℕ) (e : k + (d + 1) = n) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- In the lowest universe, lifted framed theories as small ones. -/
noncomputable def lowerFramed :
    (liftedFramedLoopTheories k d e C).X ⟶ (framedLoopTheories k d e C).X :=
  coherentNat.precomp (up (framedFull k d e)) _

/-- In the lowest universe, lifted theories with free boundary as small ones. -/
noncomputable def lowerBoundary :
    (liftedBoundaryLoopTheories k d e C).X ⟶ (boundaryLoopTheories k d e C).X :=
  coherentNat.precomp (up (boundarySuspension k d e)) _

/-- **The small theories.**  In the lowest universe the lifted theories are the small ones: both
comparisons are isomorphisms. -/
theorem isIso_lower : IsIso (lowerFramed k d e C) ∧ IsIso (lowerBoundary k d e C) := by
  have hup : ∀ {G : SSet.{0}} [GrpObj G]
      (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G), IsIso (up F) := fun F => by
    have : ∀ x, IsIso ((up F).app x) := fun x =>
      inferInstanceAs (IsIso (AnyUniverseSanity.liftSSetIso (F.obj x).X).inv)
    exact NatIso.isIso_of_isIso_app _
  have h : ∀ {F F' G : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (f : F' ⟶ F),
      IsIso f → IsIso (coherentNat.precomp f G) := fun f _ =>
    ⟨⟨coherentNat.precomp (inv f) _,
      (coherentNat.precomp_comp _ _ _).symm.trans
        ((congrArg (fun t => coherentNat.precomp t _) (IsIso.inv_hom_id f)).trans
          (coherentNat.precomp_id _ _)),
      (coherentNat.precomp_comp _ _ _).symm.trans
        ((congrArg (fun t => coherentNat.precomp t _) (IsIso.hom_inv_id f)).trans
          (coherentNat.precomp_id _ _))⟩⟩
  exact ⟨h _ (hup _), h _ (hup _)⟩

/-- In the lowest universe `O(d + 1)` acts on lifted framed theories as on small ones. -/
theorem lowerFramed_smul {c : SimplexCategoryᵒᵖ} (g : (orthogonalSing (d + 1)).obj c)
    (Z : (liftedFramedLoopTheories k d e C).X.obj c) :
    (lowerFramed k d e C).app c
        (smulApp (liftSSet.{0} (orthogonalSing (d + 1))) _ (ULift.up g) Z) =
      smulApp (orthogonalSing (d + 1)) (framedLoopTheories k d e C).X g
        ((lowerFramed k d e C).app c Z) :=
  rfl

/-- In the lowest universe `O(d)` acts on lifted theories with free boundary as on small ones. -/
theorem lowerBoundary_smul {c : SimplexCategoryᵒᵖ} (g : (orthogonalSing d).obj c)
    (Z : (liftedBoundaryLoopTheories k d e C).X.obj c) :
    (lowerBoundary k d e C).app c (smulApp (liftSSet.{0} (orthogonalSing d)) _ (ULift.up g) Z) =
      smulApp (orthogonalSing d) (boundaryLoopTheories k d e C).X g
        ((lowerBoundary k d e C).app c Z) :=
  rfl

/-- In the lowest universe restriction is that of small theories. -/
theorem lower_restriction :
    lowerBoundary k d e C ≫ loopTheoriesRestriction k d e C =
      liftedLoopTheoriesRestriction k d e C ≫ lowerFramed k d e C :=
  rfl

/-- In the lowest universe the value at the point is that of small theories. -/
theorem lowerFramed_evalLoopPoint :
    lowerFramed k d e C ≫ evalLoopPoint k d e C = liftedEvalLoopPoint k d e C :=
  rfl

/-- In the lowest universe the value at the half-interval is that of small theories. -/
theorem lowerBoundary_evalLoopHalfInterval :
    lowerBoundary k d e C ≫ evalLoopHalfInterval k d e C = liftedEvalLoopHalfInterval k d e C :=
  rfl

end Lowest

section Strict

/-- A homomorphism of groups acting compatibly on a diagram restricts the translates of families of
maps. -/
theorem translate_restrict {D : Type} [SmallCategory D] {G H : SSet.{w}} [GrpObj G] [GrpObj H]
    (χ : G ⟶ H) (hχ : ∀ c (g : G.obj c), χ.app c (invApp G g) = invApp H (χ.app c g))
    {F C : D ⥤ SSet.{w}} [∀ X, ModObj G (F.obj X)] [∀ X, ModObj H (F.obj X)]
    (hF : ∀ (X : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj X).obj c),
      smulApp G (F.obj X) g x = smulApp H (F.obj X) (χ.app c g) x)
    {K : SSet.{w}} (γ : K ⟶ G) (φ : CoherentFamily F C K) :
    φ.translate H (γ ≫ χ) = φ.translate G γ := by
  funext m σ
  refine congrArg (· ≫ φ m σ) (NatTrans.ext (funext fun c => ?_))
  ext x
  refine Prod.ext ?_ rfl
  show smulApp H (F.obj σ.left) (invApp H (χ.app c (γ.app c x.2.2))) x.1 =
    smulApp G (F.obj σ.left) (invApp G (γ.app c x.2.2)) x.1
  rw [hF, hχ]

variable (k d : ℕ) (e : k + (d + 1) = n) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- The cell of a point of the looping. -/
noncomputable abbrev objectCell :
    loopObjects (loopDirection e) C ⟶ (C.obj (1 : ℕ)).obj (op (morphismIndex n k)) :=
  LoopMorphismsSanity.value _ (not_looped_id (loopDirection e)) C

/-- The cell of an arrow out of the unit of the looping. -/
noncomputable abbrev arrowCell :
    loopUnitArrows (loopDirection e) C ⟶ (C.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1))) :=
  LoopMorphismsSanity.value _ (not_outOfUnit_id (loopDirection e)) C

/-- A strict theory takes the point to the image of the lift of the suspended point. -/
theorem liftedEvalLoopPoint_ofNatTrans
    (α : liftDiagram.{w} (framedSuspension k d e) ⟶ Functor.uncurry.obj C) :
    (objectCell k d e C).app _ ((liftedEvalLoopPoint k d e C).app _ (coherentNat.ofNatTrans α)) =
      (α.app _).app _ (ULift.up (suspendedObject k d e (PBordFrGamma.point (d + 1)))) := by
  refine (congrArg ((objectCell k d e C).app _) (coherentNat.precomp_ofNatTrans _ _)).trans ?_
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-- A strict theory takes the half-interval to the image of the lift of the suspended one. -/
theorem liftedEvalLoopHalfInterval_ofNatTrans
    (α : liftDiagram.{w} (boundarySuspension k d e) ⟶ Functor.uncurry.obj C) :
    (arrowCell k d e C).app _
        ((liftedEvalLoopHalfInterval k d e C).app _ (coherentNat.ofNatTrans α)) =
      (α.app _).app _
        (ULift.up (suspendedArrow k d e (halfInterval d) (isTrivialOn_halfInterval d))) := by
  refine (congrArg ((arrowCell k d e C).app _) (coherentNat.precomp_ofNatTrans _ _)).trans ?_
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-- Restriction of a strict theory is precomposition with the lift of the inclusion. -/
theorem liftedLoopTheoriesRestriction_ofNatTrans
    (α : liftDiagram.{w} (boundarySuspension k d e) ⟶ Functor.uncurry.obj C) :
    (liftedLoopTheoriesRestriction k d e C).app _ (coherentNat.ofNatTrans α) =
      coherentNat.ofNatTrans (Functor.whiskerRight (cubeProductMap e (Functor.whiskerRight
        (Functor.uncurry.map (halfIntervalEndModInclusion d)) (Mod.forget _)))
          SSet.uliftFunctor.{w, 0} ≫ α) :=
  coherentNat.precomp_ofNatTrans _ _

/-- **The action.**  The translate by the lift of `g` of a strict theory takes the lift of a cell to
the value at the lift of its translate by `g⁻¹`. -/
theorem evalAt_smul_ofNatTrans {G : SSet.{0}} [GrpObj G]
    (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G) (g : (liftSSet.{w} G) _⦋0⦌)
    (α : liftDiagram.{w} F ⟶ Functor.uncurry.obj C)
    (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (p : ((liftDiagram.{w} F).obj x) _⦋0⦌) :
    (coherentNat.evalAt (F := liftDiagram.{w} F) x p).app _
        (smulApp (liftSSet.{w} G) (liftedTheories F C).X g (coherentNat.ofNatTrans α)) =
      (α.app x).app _
        (ULift.up (smulApp G (F.obj x).X (invApp G (ULift.down g)) (ULift.down p))) := by
  show SSet.yonedaEquiv (((CoherentFamily.ofNatTrans α _).translate (liftSSet.{w} G)
    (SSet.yonedaEquiv.symm g)).evalAt x p) = _
  rw [SSet.yonedaEquiv_symm_zero, CoherentFamily.evalAt_translate_const,
    CoherentFamily.evalAt_ofNatTrans, SSet.yonedaEquiv_const]
  rfl

/-- **Compatibility.**  A simplex `g` of the lifted group of `O(d)` acts on the framed theories as
`diag(g, 1)` of `O(d + 1)` does. -/
theorem liftedFramedLoopTheories_smul_restrict {Δ : SimplexCategoryᵒᵖ}
    (g : (liftSSet.{w} (orthogonalSing d)).obj Δ) (Z : (liftedFramedLoopTheories k d e C).X.obj Δ) :
    smulApp (liftSSet.{w} (orthogonalSing (d + 1))) (liftedFramedLoopTheories k d e C).X
        ((liftSSet.map.{w} (extSing.map (blockInclusion d))).app Δ g) Z =
      smulApp (liftSSet.{w} (orthogonalSing d)) (liftedFramedLoopTheories k d e C).X g Z := by
  let : ∀ X, ModObj (liftSSet.{w} (orthogonalSing (d + 1)))
      ((liftDiagram.{w} (framedSuspension k d e)).obj X) :=
    fun X => liftSSet.modObj _ ((framedFull k d e).obj X).X
  let φ : CoherentFamily (liftDiagram.{w} (framedSuspension k d e)) (Functor.uncurry.obj C)
    (SSet.stdSimplex.obj Δ.unop) := Z.1
  let γ : SSet.stdSimplex.obj Δ.unop ⟶ liftSSet.{w} (orthogonalSing d) := SSet.yonedaEquiv.symm g
  refine Subtype.ext ?_
  show φ.translate (liftSSet.{w} (orthogonalSing (d + 1))) (SSet.yonedaEquiv.symm
      ((liftSSet.map.{w} (extSing.map (blockInclusion d))).app Δ g)) =
    φ.translate (liftSSet.{w} (orthogonalSing d)) γ
  refine Eq.trans (congrArg (fun γ' => φ.translate (liftSSet.{w} (orthogonalSing (d + 1))) γ') ?_)
    (translate_restrict (liftSSet.map.{w} (extSing.map (blockInclusion d)))
      (fun c g => congrArg ULift.up (ContinuousMap.ext fun _ => map_inv (blockInclusion d) _))
      (fun X c g x => congrArg ULift.up
        (smul_framedSuspension k d e X c (ULift.down g) (ULift.down x))) γ φ)
  exact (SSet.yonedaEquiv_symm_comp (n := Δ.unop) g _).symm

/-- **The target.**  The target of the value at the half-interval is the value of the restriction
at the framed end. -/
theorem liftedEvalLoopHalfInterval_comp_loopTarget :
    liftedEvalLoopHalfInterval k d e C ≫ loopTarget (loopDirection e) C =
      liftedLoopTheoriesRestriction k d e C ≫
        coherentNat.precomp (liftCell.{w} (cubeProductCell (orthogonalSing d) k e
          (framedDiagram d) (framedEnd d))) (Functor.uncurry.obj C) := by
  refine (coherentNat.precomp_comp _ _ _).symm.trans (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
  refine congrArg (fun t => coherentNat.precomp t _) ?_
  have h := (SuspensionSanity.target_suspensionUnitCell (orthogonalSing d) k e (boundaryDiagram d)
    (halfInterval d) (isTrivialOn_halfInterval d)).trans ((congrArg
      (cubeProductCell (orthogonalSing d) k e (boundaryDiagram d))
        (inclusion_framedEnd d).symm).trans (SuspensionSanity.cubeProductCell_map
          (orthogonalSing d) k e (framedDiagram d)
          (Functor.uncurry.map (halfIntervalEndModInclusion d)) (framedEnd d)).symm)
  refine NatTrans.ext (funext fun x => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  exact congrArg ULift.up (congrArg (fun t => (t.app x).app Δ
    (ULift.up (ULift.down s) : ULift.{0} ((pointedCell _).obj x))) h)

end Strict

section Universal

variable (k d : ℕ) (e : k + (d + 1) = n)

/-- The target whose strict theories are the strict maps out of a lifted diagram. -/
noncomputable abbrev universalTarget {G : SSet.{0}} [GrpObj G]
    (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G) :
    SegalGamma ⥤ NUpleSimplicialSpace.{w} n :=
  Functor.curry.obj (liftDiagram.{w} F)

/-- The universal strict theory on a lifted diagram. -/
noncomputable def universalTheory {G : SSet.{0}} [GrpObj G]
    (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G) :
    (liftedTheories F (universalTarget.{w} F)).X _⦋0⦌ :=
  coherentNat.ofNatTrans (Functor.currying.counitIso.app _).inv

/-- **An example.**  In every universe the universal theory takes the point to the lift of the
suspended point. -/
theorem liftedEvalLoopPoint_universal :
    (objectCell k d e _).app _ ((liftedEvalLoopPoint k d e
        (universalTarget.{w} (framedSuspension k d e))).app _ (universalTheory _)) =
      ULift.up (suspendedObject k d e (PBordFrGamma.point (d + 1))) :=
  (liftedEvalLoopPoint_ofNatTrans k d e _ _).trans (by rfl)

/-- The value of the universal theory at the point is not the value at the empty manifold. -/
theorem liftedEvalLoopPoint_universal_ne_unit :
    (objectCell k d e _).app _ ((liftedEvalLoopPoint k d e
        (universalTarget.{w} (framedSuspension k d e))).app _ (universalTheory _)) ≠
      ULift.up (suspendedObject k d e (((framedDiagram d).map
        (Prod.mkHom (toBasePoint (1 : ℕ)) (𝟙 _) :
          (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _) ⟶
            ((1 : ℕ), op (zeroIndex (d + 1))))).hom.app _ (PBordFrGamma.point (d + 1)))) :=
  fun h => point_ne_unit d (suspendedObject_injective k d e
    (congrArg ULift.down ((liftedEvalLoopPoint_universal k d e).symm.trans h))).symm

/-- The universal framed theory is moved by every matrix of size `d + 1` other than the unit one. -/
theorem smul_universalFramed_ne {g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ} (hg : g ≠ 1) :
    smulApp (liftSSet.{w} (orthogonalSing (d + 1))) (liftedFramedLoopTheories k d e
        (universalTarget.{w} (framedFull k d e))).X
        (ULift.up (FreeBoundaryActionSanity.vertexAt g)) (universalTheory (framedFull k d e)) ≠
      universalTheory (framedFull k d e) := by
  intro h
  have h1 := congrArg ((coherentNat.evalAt (F := liftDiagram.{w} (framedFull k d e))
    (G := Functor.uncurry.obj (universalTarget.{w} (framedFull k d e))) _
      (ULift.up (suspendedObject k d e (PBordFrGamma.point (d + 1))))).app (op ⦋0⦌)) h
  have h2 := congrArg ULift.down (((evalAt_smul_ofNatTrans _ (framedFull k d e)
    (ULift.up (FreeBoundaryActionSanity.vertexAt g)) _ _ _).symm.trans h1).trans
      (coherentNat.evalAt_ofNatTrans _ _ _))
  have h3 := suspendedObject_injective k d e ((SuspensionSanity.smul_suspensionCell
    (orthogonalSing (d + 1)) k e (Functor.uncurry.obj (PBordFrGamma.mod (d + 1) (d + 1))) _
      (PBordFrGamma.point (d + 1)) _).symm.trans h2)
  exact PBordFrGamma.rotate_point_ne (d + 1) (g := g⁻¹) (inv_ne_one.2 hg) h3

/-- **An example with free boundary.**  In every universe the universal theory takes the
half-interval to the lift of the suspended one. -/
theorem liftedEvalLoopHalfInterval_universal :
    (arrowCell k d e _).app _ ((liftedEvalLoopHalfInterval k d e
        (universalTarget.{w} (boundarySuspension k d e))).app _ (universalTheory _)) =
      ULift.up (suspendedArrow k d e (halfInterval d) (isTrivialOn_halfInterval d)) :=
  (liftedEvalLoopHalfInterval_ofNatTrans k d e _ _).trans (by rfl)

/-- The value of the universal theory at the half-interval is the value at no arrow of a manifold
with empty far end, such as the unit. -/
theorem liftedEvalLoopHalfInterval_universal_ne_unit
    (q : ((boundaryDiagram d).obj
      (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _)).X _⦋0⦌)
    (hq : (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (boundaryDiagram d ⋙ Mod.forget _)) q)
    (hempty : q.1.2 (Fin.last 1) (0 : Fin 1) = ∅) :
    (arrowCell k d e _).app _ ((liftedEvalLoopHalfInterval k d e
        (universalTarget.{w} (boundarySuspension k d e))).app _ (universalTheory _)) ≠
      ULift.up (suspendedArrow k d e q hq) := fun h =>
  evalLoopHalfInterval_universal_ne_unit k d e q hq hempty
    ((evalLoopHalfInterval_universal k d e).trans
      (congrArg ULift.down ((liftedEvalLoopHalfInterval_universal k d e).symm.trans h)))

/-- **An example of restriction.**  In every universe the restriction of the universal theory with
free boundary takes the point to the lift of the suspended point, with empty free boundary. -/
theorem liftedEvalLoopPoint_restriction_universal :
    (objectCell k d e _).app _ ((liftedEvalLoopPoint k d e
        (universalTarget.{w} (boundarySuspension k d e))).app _
          ((liftedLoopTheoriesRestriction k d e _).app _ (universalTheory _))) =
      ULift.up (((cubeProductCell (orthogonalSing d) k e (boundaryDiagram d)
        (((Functor.uncurry.map (halfIntervalEndModInclusion d)).app
          (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).hom.app _
            (PBordFrGamma.point (d + 1)))).app _).app _
        (generator _ (not_looped_id (loopDirection e)))) := by
  refine (congrArg (fun Z => (objectCell k d e _).app _ ((liftedEvalLoopPoint k d e _).app _ Z))
    (liftedLoopTheoriesRestriction_ofNatTrans k d e _ _)).trans ?_
  refine (liftedEvalLoopPoint_ofNatTrans k d e _ _).trans ?_
  exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (SuspensionSanity.cubeProductCell_map (orthogonalSing d) k e (framedDiagram d)
      (Functor.uncurry.map (halfIntervalEndModInclusion d)) (PBordFrGamma.point (d + 1))) _) _) _)

/-- The universal theory with free boundary is moved by every matrix other than the unit one. -/
theorem smul_universalBoundary_ne {g : Matrix.orthogonalGroup (Fin d) ℝ} (hg : g ≠ 1) :
    smulApp (liftSSet.{w} (orthogonalSing d)) (liftedBoundaryLoopTheories k d e
        (universalTarget.{w} (boundarySuspension k d e))).X
        (ULift.up (FreeBoundaryActionSanity.vertexAt g))
        (universalTheory (boundarySuspension k d e)) ≠
      universalTheory (boundarySuspension k d e) := by
  intro h
  have h1 := congrArg ((coherentNat.evalAt (F := liftDiagram.{w} (boundarySuspension k d e))
    (G := Functor.uncurry.obj (universalTarget.{w} (boundarySuspension k d e))) _
      (ULift.up (suspendedArrow k d e (halfInterval d) (isTrivialOn_halfInterval d)))).app
        (op ⦋0⦌)) h
  have h2 := congrArg ULift.down (((evalAt_smul_ofNatTrans _ (boundarySuspension k d e)
    (ULift.up (FreeBoundaryActionSanity.vertexAt g)) _ _ _).symm.trans h1).trans
      (coherentNat.evalAt_ofNatTrans _ _ _))
  have h3 := suspendedArrow_injective k d e (isTrivialOn_smul_halfInterval d
      (invApp (orthogonalSing d) (FreeBoundaryActionSanity.vertexAt g)))
    (isTrivialOn_halfInterval d) ((smul_suspensionUnitCell k d e _ _ _ _).symm.trans h2)
  exact inv_ne_one.2 hg (FreeBoundaryActionSanity.rotatedCone_injective
    (Eq.trans h3 FreeBoundaryActionSanity.rotatedCone_one.symm))

end Universal

/-- The integers in the universe `w`, with only identity morphisms. -/
noncomputable abbrev largeIntegers : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1 :=
  (gammaConst 1).obj (AddCommMonCat.of (ULift.{w} ℤ))

/-- The lift of the small integers is mapped to those in the universe `w`. -/
noncomputable def toLargeIntegers : liftGamma.{w} integers ⟶ largeIntegers.{w} where
  app m :=
    { app := fun K => { app := fun Δ => ↾fun x i => ULift.up ((ULift.down x : Fin m → ℤ) i) } }
  naturality m m' f := by
    ext K Δ x
    refine funext fun j => ?_
    show ULift.up (gammaPush f.hom.toFun (ULift.down x : Fin m → ℤ) j) =
      gammaPush f.hom.toFun (fun i => ULift.up ((ULift.down x : Fin m → ℤ) i)) j
    refine (map_sum (AddEquiv.ulift.{0, w} (α := ℤ)).symm _ _).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> rfl

/-- **A theory of the source's kind, in every universe.**  The integers with only identity
morphisms are symmetric monoidal complete with duals.  With no looping, counting with signs is a
framed theory with values in them, whose value at the suspended `±` point is `±1`. -/
theorem exists_liftedFramedLoopTheory_integers (e0 : 0 + (0 + 1) = 1) :
    IsSymmetricMonoidalComplete largeIntegers.{w} ∧ HasDuals largeIntegers.{w} ∧
      ∃ Z : (liftedFramedLoopTheories 0 0 e0 largeIntegers.{w}).X _⦋0⦌, ∀ ε : ℤˣ,
        ∃ x : ((framedSuspension 0 0 e0).obj
            (((1 : ℕ), op (zeroIndex 1)) : SegalGamma × _)).X _⦋0⦌,
          (coherentNat.evalAt (F := liftDiagram.{w} (framedSuspension 0 0 e0))
              (G := Functor.uncurry.obj largeIntegers.{w}) _ (ULift.up x)).app _ Z =
            gammaConst.ofElement 1 (op (zeroIndex 1)) (ULift.up ((ε : ℤˣ) : ℤ)) := by
  let α : framedSuspension 0 0 e0 ⋙ Mod.forget _ ⟶ Functor.uncurry.obj integers :=
    SuspensionSanity.zeroHom e0 (framedDiagram 0 ⋙ Mod.forget _) ≫
      { app := fun X => (SignedCount.signedCountGamma.app X.1).app X.2
        naturality := fun _ _ f =>
          (Functor.uncurry.map SignedCount.signedCountGamma).naturality f }
  let β : liftDiagram.{w} (framedSuspension 0 0 e0) ⟶
      Functor.uncurry.obj (liftGamma.{w} integers) :=
    { app := fun X => SSet.uliftFunctor.{w, 0}.map (α.app X)
      naturality := fun X Y f => (Functor.whiskerRight α SSet.uliftFunctor.{w, 0}).naturality f }
  refine ⟨isSymmetricMonoidalComplete_gammaConst 1 (ULift.{w} ℤ),
    (hasDuals_monoidGamma_iff (ULift.{w} ℤ) 1).2 fun x => AddGroup.isAddUnit x,
    coherentNat.ofNatTrans (β ≫ Functor.uncurry.map toLargeIntegers), fun ε => ?_⟩
  obtain ⟨x, hx⟩ := exists_suspended_eq 0 e0 (PBordFrGamma.signedPoint 1 ε)
  refine ⟨x, (coherentNat.evalAt_ofNatTrans _ _ _).trans
    (funext fun i => congrArg ULift.up (congrFun (?_ : _ = fun _ => ((ε : ℤˣ) : ℤ)) i))⟩
  refine (congrArg (((SignedCount.signedCountGamma.app (1 : ℕ)).app
      (op (zeroIndex 1))).app (op ⦋0⦌)) hx).trans ?_
  exact (SignedCount.signedCountGamma_app_vertex _).trans
    (funext fun _ => BordFrGammaSanity.signedCount_signedPoint ε)

end StandardForms.AnySize.LoopTheoriesSanity
