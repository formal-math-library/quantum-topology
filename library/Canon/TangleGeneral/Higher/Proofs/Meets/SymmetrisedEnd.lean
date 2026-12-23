import Canon.TangleGeneral.Higher.Proofs.Birth.ReplacePlane
import Canon.TangleGeneral.Higher.Proofs.Meets.EndPlane
import Canon.TangleGeneral.Higher.Proofs.Meets.TailEnd

/-!
# Graphs symmetrised at the end of the tail of a meet

Graphs over any projections onto planes of frames of a meet may take the projections onto these
planes which are orthogonal for the products of the chosen maps without changing their deformation
or their parameters.  These projections are symmetric, as the tail of a meet asks at its end.

## Main definitions

* `TangleGeneral.Higher.GraphChoice.symmetrised`: **graphs with these projections.**

## Main results

* `TangleGeneral.Higher.GraphChoice.stage_symmetrised`: the deformation stays.
* `TangleGeneral.Higher.GraphChoice.tailFrames_symmetrised`: **the parameters stay.**
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Continuous

noncomputable section

-- The paths with starts in a meet are subtypes nested deeper than the default.
set_option maxRecDepth 1000

namespace TangleGeneral.Higher

namespace GraphChoice

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1)
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {r : Fin (k + (m + 1))} {S : SimplexData (Z : SSet.{0})}
  (C : GraphChoice S r) (hmeet : C.EndsInMeet p fun i : s ↦ g i)
  (hstay : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (x : ExtSimplex L.unop.len),
    C.plane w D x.1 = C.plane (fun _ ↦ 1) D x.1)

/-- The symmetric projections of the data, at all times. -/
def symmPlanes {L : SimplexCategoryᵒᵖ} (_ : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    (Fin (L.unop.len + 1) → ℝ) → (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ) :=
  meetEndPlane hone (C.tailFrames hmeet D)

/-- They form fields. -/
theorem isPlaneField_symmPlanes {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) : IsPlaneField (C.symmPlanes hone hmeet w D) :=
  isPlaneField_meetEndPlane hone (C.tailFrames hmeet D)

include hstay in
/-- They fix the planes of the graphs. -/
theorem symmPlanes_eq_self_iff {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) (x : ExtSimplex L.unop.len) (y : Fin (k + (m + 1)) → ℝ) :
    C.symmPlanes hone hmeet w D x.1 y = y ↔ C.plane w D x.1 y = y := by
  refine (meetEndPlane_eq_self_iff hone (C.tailFrames hmeet D) x y).trans
    ((C.plane_eq_self_iff_tailFrames hmeet D x y).symm.trans ?_)
  rw [hstay w D x]

/-- They depend on the families alone. -/
theorem symmPlanes_congr {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L}
    (e : S.toSimplex D = S.toSimplex D') (x : ExtSimplex L.unop.len) :
    C.symmPlanes hone hmeet w D x.1 = C.symmPlanes hone hmeet w D' x.1 := by
  exact congrArg (fun z ↦ meetEndPlane hone z x.1) (C.tailFrames_congr hmeet e)

/-- They are natural. -/
theorem symmPlanes_comap {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (x : ExtSimplex L'.unop.len) :
    C.symmPlanes hone hmeet (w ∘ f.unop.toOrderHom) (S.comap f D) x.1 =
      C.symmPlanes hone hmeet w D (ExtSimplex.map f.unop.toOrderHom x).1 := by
  exact (congrArg (fun z ↦ meetEndPlane hone z x.1) (C.tailFrames_comap hmeet f D)).trans
    (meetEndPlane_map hone (C.tailFrames hmeet D) f x)

/-- **The graphs over the symmetric projections** onto their planes, when these stay. -/
def symmetrised : GraphChoice S r :=
  C.replacePlane (C.symmPlanes hone hmeet)
    (C.isPlaneField_symmPlanes hone hmeet)
    (C.symmPlanes_eq_self_iff hone hmeet hstay) (C.symmPlanes_congr hone hmeet)
    (C.symmPlanes_comap hone hmeet)

/-- The deformation is the same. -/
theorem stage_symmetrised : (C.symmetrised hone hmeet hstay).stage = C.stage :=
  C.stage_replacePlane (C.symmPlanes hone hmeet)
    (C.isPlaneField_symmPlanes hone hmeet)
    (C.symmPlanes_eq_self_iff hone hmeet hstay) (C.symmPlanes_congr hone hmeet)
    (C.symmPlanes_comap hone hmeet)

/-- Its planes are those of the meet. -/
theorem endsInMeet_symmetrised :
    (C.symmetrised hone hmeet hstay).EndsInMeet p fun i : s ↦ g i := fun D x ↦
  ⟨startDir (smoothPoint (C.tailFrames hmeet D) x).1,
    (smoothPoint (C.tailFrames hmeet D) x).2, Submodule.ext fun y ↦
      (meetEndPlane_eq_self_iff hone (C.tailFrames hmeet D) x y).symm.trans
        ⟨fun e ↦ ⟨y, e⟩, by
          rintro ⟨u, rfl⟩
          exact (C.isPlaneField_symmPlanes hone hmeet (fun _ ↦ 1) D).idem x u⟩⟩

/-- **The parameters stay.** -/
theorem tailFrames_symmetrised {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (C.symmetrised hone hmeet hstay).tailFrames
        (C.endsInMeet_symmetrised hone hmeet hstay) D =
      C.tailFrames hmeet D :=
  congrArg (fun φ ↦ φ.app L (S.toSimplex D))
    (endFrames_congr (C := C.symmetrised hone hmeet hstay)
      (C.endsInMeet_symmetrised hone hmeet hstay) C hmeet
      (C.sourceTurn_replacePlane (C.symmPlanes hone hmeet)
    (C.isPlaneField_symmPlanes hone hmeet)
        (C.symmPlanes_eq_self_iff hone hmeet hstay)
        (C.symmPlanes_congr hone hmeet)
        (C.symmPlanes_comap hone hmeet)))

end GraphChoice

end TangleGeneral.Higher

end
