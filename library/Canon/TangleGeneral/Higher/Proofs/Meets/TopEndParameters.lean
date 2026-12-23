import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneSources
import Canon.TangleGeneral.Higher.Proofs.Meets.TopTurnLift

/-!
# The parameters of ends at the top axis from their planes and sources

The fields at the end of the top axis are read at parameters of the meet with a sign, so these must
exist before any graph over the end is chosen.  Sources over natural planes of a meet give the
frames; when natural marks over the parameters have covectors independent on the turns, the sign of
the determinant there is natural and constant, and it is the sign of the parameters.

## Main definitions

* `TangleGeneral.Higher.PlaneSources.IsSigned`: marks whose covectors have natural signs.
* `TangleGeneral.Higher.PlaneSources.parameters`: **the parameters with a sign.**

## Main results

* `TangleGeneral.Higher.PlaneSources.parameters_fst`: their frames are those of the planes.
* `TangleGeneral.Higher.PlaneSources.sign_parameters_pos`: **the marks have their sign.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open HigherCat (extSimplexTop)
open TangleGeneral.Labels (baseMap PathSpace pathStart)
open TangleGeneral.Generation (chirality)
open TangleGeneral.Continuous
open CartesianMonoidalCategory (fst snd lift)
open scoped Matrix

noncomputable section

namespace TangleGeneral.Higher.PlaneSources

variable {k m : ℕ} {ι : Type*} {X : SSet.{0}} {S : SimplexData X} {r : Fin (k + (m + 1))}
  (P : PlaneSources S r) (w : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, Mark k (m + 1)))

/-- **Marks with natural signs on the turns**: their covectors are independent there, and they are
those of the simplices, naturally. -/
structure IsSigned : Prop where
  /-- The covectors are independent on the turns. -/
  det_ne_zero : ∀ {L} (D : S.Data L) s, covectorDet (w D s, P.turns D s) ≠ 0
  /-- The marks depend on the simplices alone. -/
  mark_congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s, w D s = w D' s
  /-- They commute with maps of vertices. -/
  mark_natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) s,
    w (S.comap f D) s = w D (ExtSimplex.map f.unop.toOrderHom s)

variable {w} (hP : P.IsSigned w) {L L' : SimplexCategoryᵒᵖ}

/-- The covectors on the turns. -/
def turnDets (D : S.Data L) : C(ExtSimplex L.unop.len, {x : ℝ // x ≠ 0}) :=
  ⟨fun s ↦ ⟨covectorDet (w D s, P.turns D s), hP.det_ne_zero D s⟩,
    (covectorDet.continuous.comp ((w D).continuous.prodMk (P.turns D).continuous)).subtype_mk _⟩

/-- The turns with the signs of the covectors. -/
def signedTurn (D : S.Data L) : C(ExtSimplex L.unop.len, CapTurn k (m + 1) × Bool) :=
  (P.turns D).prodMk (signOf.comp (P.turnDets hP D))

/-- They commute with maps of parameters. -/
theorem signedTurn_map (f : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len) :
    P.signedTurn hP (S.choose (X.map f x)) s =
      P.signedTurn hP (S.choose x) (ExtSimplex.map f.unop.toOrderHom s) := by
  have e : S.toSimplex (S.choose (X.map f x)) = S.toSimplex (S.comap f (S.choose x)) := by
    rw [S.toSimplex_comap, S.toSimplex_choose, S.toSimplex_choose]
  have ht := (congrArg (fun γ ↦ γ s) (P.turns_congr e)).trans (P.turns_natural (S.choose x) f s)
  have hm := (hP.mark_congr e s).trans (hP.mark_natural f (S.choose x) s)
  exact Prod.ext ht (congrArg signOf (Subtype.ext (congrArg₂
    (fun w γ ↦ covectorDet (w, γ)) hm ht)))

/-- The signed turns of the families. -/
def signedTurns :
    X ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (CapTurn k (m + 1) × Bool) where
  app _ := ↾fun x ↦ P.signedTurn hP (S.choose x)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    ContinuousMap.ext (P.signedTurn_map hP f x)

variable {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hmeet : P.InMeet (Fin.last (m + 1)) g)

/-- **The parameters with a sign.** -/
def parameters : X ⟶ withSign (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}) :=
  lift (P.frames hmeet) (signPart (P.signedTurns hP))

/-- **Their frames are those of the planes.** -/
theorem parameters_fst : P.parameters hP hmeet ≫ fst _ _ = P.frames hmeet :=
  CartesianMonoidalCategory.lift_fst _ _

/-- **The marks have the sign of the parameters** on the starts of their frames. -/
theorem sign_parameters_pos (D : S.Data L) (s : ExtSimplex L.unop.len) :
    0 < chirality (show Bool from ((P.parameters hP hmeet).app L (S.toSimplex D)).2) *
      (Matrix.of fun a i ↦ (w D s).1 a ⬝ᵥ horizontalIncl k (m + 1)
        (startDir (P.frame hmeet D s) (Pi.single i 1))).det := by
  refine chirality_mul_det_startDir_pos _ _ ?_
  have e : S.toSimplex (S.choose (S.toSimplex D)) = S.toSimplex D := S.toSimplex_choose _
  have h := chirality_signOf_mul_pos (hP.det_ne_zero (S.choose (S.toSimplex D)) s)
  refine h.trans_eq (congrArg₂ (fun b x ↦ chirality b * x) ?_ ?_)
  · exact (signPart_app (P.signedTurns hP) (S.toSimplex D) s).symm
  · refine congrArg₂ (fun w γ ↦ covectorDet (w, γ)) (hP.mark_congr e s) ?_
    exact (congrArg (fun γ ↦ γ s) (P.turns_congr e)).trans
      (Subtype.ext (ContinuousMap.ext fun τ ↦ (P.plane_frames hmeet D s τ).symm))

end TangleGeneral.Higher.PlaneSources

end
