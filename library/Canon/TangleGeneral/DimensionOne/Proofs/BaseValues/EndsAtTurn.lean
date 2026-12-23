import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedTurnValues

/-!
# The ends of a minimum at one turn

Over one turn the directions are constant, so what an extremum leaves on the boundary of its cell
is one map to the configurations in two colours, coloured along the simplices.  So the ends at a
turn only depend on the values of the configurations in two colours, by restriction along it.

## Main definitions

* `TangleGeneral.DimensionOne.constantEnds up u`: the ends at one direction, in two colours.

## Main results

* `TangleGeneral.DimensionOne.endsBoundary_constant`: the ends over constant directions.
* `TangleGeneral.DimensionOne.lift_const_extremumEnds`: the ends at one turn.
* `TangleGeneral.DimensionOne.pointedConfigurations_ends`: those over an object.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HigherBord HigherTangle
open Canon (mapSpace)
open TangleGeneral.Glued (prismMap)
open TangleGeneral.Local (Diagram insertAt singMap graph)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} (up : Bool)

/-- **The ends of an extremum at one direction**, as configurations in two colours. -/
def constantEnds (u : Directions k 0) : cellBoundary k ⟶ timedLabelled (basePlanes k Bool) :=
  insertAt _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) ≫ endsBoundary up u ≫
    forgetSimplex k ⦋0⦌

/-- **Over constant directions the ends are those at the direction, coloured along the
simplices.** -/
theorem endsBoundary_constant (u : Directions k 0) (m : ℕ) :
    endsBoundary up (u.spatial fun _ : Fin (m + 1) ↦ 0) =
      (prismMap (constantEnds up u)).app ⦋m⦌ ≫ (configBase k).app ⦋m⦌ := by
  refine diagram_hom_ext fun K L z ↦ ?_
  let θ := (SSet.const (X := cellBoundary k |>.obj K) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :
    (Δ[0] : SSet.{0}) _⦋0⦌)).app L z.1
  have e : ∀ (b : Bool) (s : ExtSimplex L.unop.len),
      (u.endCurve b).toFun
          (ExtSimplex.map (fun _ : Fin (m + 1) ↦ (0 : Fin 1))
            (ExtSimplex.map (SSet.stdSimplex.objEquiv z.2).toOrderHom s)) =
        (u.endCurve b).toFun (ExtSimplex.map (SSet.stdSimplex.objEquiv θ).toOrderHom s) :=
    fun b s ↦ congrArg (u.endCurve b).toFun (Subsingleton.elim _ _)
  refine Prod.ext
    (Labels.LabelledSimplex.ext_label (PBordSimplex.ext ?_ ?_) fun q hq hq' ↦ ?_) rfl
  · exact (endsFace_I _ _ _ _).trans (endsFace_I _ _ _ _).symm
  · refine Set.ext fun x ↦
      (mem_endsFace_M _ _ _ _ _).trans (Iff.trans ?_ (mem_endsFace_M _ _ _ _ _).symm)
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun b ↦
      iff_of_eq (congrArg (x.2.1 = ·) (e b x.2.2))
  · obtain ⟨-, -, b, h⟩ := (mem_endsFace_M _ _ _ _ _).1 hq
    refine (endsFace_label _ _ _ _ ⟨q, hq⟩ h).trans (Prod.ext rfl ?_)
    exact (congrArg Prod.snd (endsFace_label up z.1.1.down
      (u.spatial (SSet.stdSimplex.objEquiv θ).toOrderHom) (paramSides up θ) ⟨q, hq'⟩
      (h.trans (e b q.2))) :).symm

variable (Z : Diagram (k + (0 + 1)))

/-- **At one turn the ends are restrictions of the values in two colours.** -/
theorem lift_const_extremumEnds (a : (turns k) _⦋0⦌) :
    lift (SSet.const a) (𝟙 (configurations k Z)) ≫ extremumEnds k Z up =
      singMap (graph (configBase k)) Z ≫
        mapSpace.precomp (constantEnds up (turnDirections a)) Z := by
  refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  obtain ⟨⟨m⟩⟩ := l
  have h : (boundaryFamily k up).app ⦋m⦌ ((SSet.const a).app (op ⦋m⦌) y) =
      (prismMap (constantEnds up (turnDirections a))).app ⦋m⦌ ≫ (configBase k).app ⦋m⦌ :=
    endsBoundary_constant up (turnDirections a) m
  refine diagram_hom_ext fun K L z ↦ ?_
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h K) L) z
  exact congrArg (fun w ↦ ((y : (Local.prismed (configFamily k)).obj ⦋m⦌ ⟶ Z).app K).app L
    (w, z.2)) h'

variable {C : HigherCat.NUpleSimplicialSpace.{0} (k + (0 + 1))}

/-- Over an object, the ends at one turn are restrictions of the values in two colours. -/
theorem pointedConfigurations_ends (x : C.Obj) (a : (turns k) _⦋0⦌) :
    lift (SSet.const a) (𝟙 (pointedConfigurations (timedEmpty (basePlanes k Bool)) x)) ≫
        turns k ◁ pullback.fst _ (Pointed.constPoint _ C x) ≫
          extremumEnds k (Canon.InjectiveReplacement.obj C) up =
      configToColours (timedEmpty (basePlanes k Bool)) x ≫
        constFibreι (timedEmpty (basePlanes k Bool)) x ≫
          mapSpace.precomp (constantEnds up (turnDirections a)) _ := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (pullback.lift_fst _ _ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (pullback.fst _ _ ≫ ·) (lift_const_extremumEnds up _ a))
  rw [lift_whiskerLeft_assoc, ← Category.assoc _ _ (extremumEnds k _ up), comp_lift,
    SSet.comp_const, Category.comp_id, Category.id_comp]

end TangleGeneral.DimensionOne
