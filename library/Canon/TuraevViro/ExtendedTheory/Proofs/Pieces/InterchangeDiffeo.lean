/-
The interchange of gluing through a cylinder and disjoint union.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassSum
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.DefectTQFT.Orbifold.PrismCylinder

/-!
# Interchange with a cylinder between

Two gluings with a cylinder between, side by side, are the gluing of the two unions with the
cylinder over the union between, by the isomorphism made of the one of gluings of unions and the
one of cylinders over unions.  It keeps each part and, on the cylinders, both coordinates.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.interchangeDiffeo_glueR`, `interchangeDiffeo_glueL_glueL`,
  `interchangeDiffeo_prism_left`, `interchangeDiffeo_prism_right`: its values.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.interchangeDiffeo`: the isomorphism.
-/

open BordismB DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {m : ℕ} {L L' M M' N N' : BordismB.ClosedOrientedManifold m} (f : BordismB L M)
  (f' : BordismB L' M') (g : BordismB M N) (g' : BordismB M' N')

/-- The interchange isomorphism: the union of the two gluings with cylinders between onto the
gluing of the unions. -/
def interchangeDiffeo :
    CollarDiffeo ((glue (glue f (cylinder M)) g).sum (glue (glue f' (cylinder M')) g'))
      (glue (glue (f.sum f') (cylinder (M.sum M'))) (g.sum g')) :=
  (sumGlueDiffeo (glue f (cylinder M)) (glue f' (cylinder M')) g g').symm.trans
    (glueDiffeo ((sumGlueDiffeo f f' (cylinder M) (cylinder M')).symm.trans
      (glueDiffeo (CollarDiffeo.refl (f.sum f')) (cylinderSumIso M M')))
      (CollarDiffeo.refl (g.sum g')))

/-- The inverse of the isomorphism of gluings of unions on the first piece. -/
theorem sumGlueDiffeo_symm_glueL {A : BordismB L M} {C : BordismB L' M'}
    (T : BordismB M N) (T' : BordismB M' N') (w : (A.sum C).carrier) :
    (sumGlueDiffeo A C T T').symm (Sum.map (glueL A T) (glueL C T') w) =
      glueL (A.sum C) (T.sum T') w :=
  (congrArg (sumGlueDiffeo A C T T').symm (sumGlueDiffeo_glueL A C T T' w).symm).trans
    ((sumGlueDiffeo A C T T').toDiffeomorph.symm_apply_apply _)

/-- The inverse of the isomorphism of gluings of unions on the second piece. -/
theorem sumGlueDiffeo_symm_glueR (T : BordismB M N) (T' : BordismB M' N')
    (w : (T.sum T').carrier) :
    (sumGlueDiffeo f f' T T').symm (Sum.map (glueR f T) (glueR f' T') w) =
      glueR (f.sum f') (T.sum T') w :=
  (congrArg (sumGlueDiffeo f f' T T').symm (sumGlueDiffeo_glueR f f' T T' w).symm).trans
    ((sumGlueDiffeo f f' T T').toDiffeomorph.symm_apply_apply _)

/-- On the parts of the second piece. -/
theorem interchangeDiffeo_glueR (w : (g.sum g').carrier) :
    interchangeDiffeo f f' g g'
        (Sum.map (glueR (glue f (cylinder M)) g) (glueR (glue f' (cylinder M')) g') w) =
      glueR (glue (f.sum f') (cylinder (M.sum M'))) (g.sum g') w :=
  (congrArg (glueDiffeo _ _)
    (sumGlueDiffeo_symm_glueR (glue f (cylinder M)) (glue f' (cylinder M')) g g' w)).trans
    (glueDiffeo_glueR _ _ w)

/-- On the parts of the first piece. -/
theorem interchangeDiffeo_glueL_glueL (w : (f.sum f').carrier) :
    interchangeDiffeo f f' g g'
        (Sum.map (glueL (glue f (cylinder M)) g ∘ glueL f (cylinder M))
          (glueL (glue f' (cylinder M')) g' ∘ glueL f' (cylinder M')) w) =
      glueL (glue (f.sum f') (cylinder (M.sum M'))) (g.sum g')
        (glueL (f.sum f') (cylinder (M.sum M')) w) := by
  have key : ∀ v, interchangeDiffeo f f' g g'
      (Sum.map (glueL (glue f (cylinder M)) g) (glueL (glue f' (cylinder M')) g') v) =
      glueL (glue (f.sum f') (cylinder (M.sum M'))) (g.sum g')
        (glueDiffeo (CollarDiffeo.refl (f.sum f')) (cylinderSumIso M M')
          ((sumGlueDiffeo f f' (cylinder M) (cylinder M')).symm v)) := fun v =>
    (congrArg (glueDiffeo _ _) (sumGlueDiffeo_symm_glueL g g' v)).trans
      (glueDiffeo_glueL ((sumGlueDiffeo f f' (cylinder M) (cylinder M')).symm.trans
        (glueDiffeo (CollarDiffeo.refl (f.sum f')) (cylinderSumIso M M')))
        (CollarDiffeo.refl (g.sum g')) v)
  refine Eq.trans ?_ ((key (Sum.map (glueL f (cylinder M)) (glueL f' (cylinder M')) w)).trans
    (congrArg _ ((congrArg (glueDiffeo _ _)
      (sumGlueDiffeo_symm_glueL (cylinder M) (cylinder M') w)).trans (glueDiffeo_glueL _ _ w))))
  rcases w with w | w <;> rfl

/-- On the cylinders, the coordinates are kept. -/
theorem interchangeDiffeo_glueL_glueR (w : ((cylinder M).sum (cylinder M')).carrier) :
    interchangeDiffeo f f' g g'
        (Sum.map (glueL (glue f (cylinder M)) g ∘ glueR f (cylinder M))
          (glueL (glue f' (cylinder M')) g' ∘ glueR f' (cylinder M')) w) =
      glueL (glue (f.sum f') (cylinder (M.sum M'))) (g.sum g')
        (glueR (f.sum f') (cylinder (M.sum M')) (cylinderSumIso M M' w)) := by
  have key : ∀ v, interchangeDiffeo f f' g g'
      (Sum.map (glueL (glue f (cylinder M)) g) (glueL (glue f' (cylinder M')) g') v) =
      glueL (glue (f.sum f') (cylinder (M.sum M'))) (g.sum g')
        (glueDiffeo (CollarDiffeo.refl (f.sum f')) (cylinderSumIso M M')
          ((sumGlueDiffeo f f' (cylinder M) (cylinder M')).symm v)) := fun v =>
    (congrArg (glueDiffeo _ _) (sumGlueDiffeo_symm_glueL g g' v)).trans
      (glueDiffeo_glueL ((sumGlueDiffeo f f' (cylinder M) (cylinder M')).symm.trans
        (glueDiffeo (CollarDiffeo.refl (f.sum f')) (cylinderSumIso M M')))
        (CollarDiffeo.refl (g.sum g')) v)
  refine Eq.trans ?_ ((key (Sum.map (glueR f (cylinder M)) (glueR f' (cylinder M')) w)).trans
    (congrArg _ ((congrArg (glueDiffeo _ _)
      (sumGlueDiffeo_symm_glueR f f' (cylinder M) (cylinder M') w)).trans
        (glueDiffeo_glueR _ _ w))))
  rcases w with w | w <;> rfl

/-- On a point of the cylinder of the first summand given by its coordinates. -/
theorem interchangeDiffeo_prism_left (t : Set.Icc (0 : ℝ) 1) (y : M.carrier) :
    interchangeDiffeo f f' g g' (Sum.inl (glueL (glue f (cylinder M)) g
        (glueR f (cylinder M) (toPrismSpace m M.carrier (t, y))))) =
      glueL (glue (f.sum f') (cylinder (M.sum M'))) (g.sum g')
        (glueR (f.sum f') (cylinder (M.sum M'))
          (toPrismSpace m (M.sum M').carrier (t, Sum.inl y))) :=
  (interchangeDiffeo_glueL_glueR f f' g g' (Sum.inl _)).trans rfl

/-- On a point of the cylinder of the second summand given by its coordinates. -/
theorem interchangeDiffeo_prism_right (t : Set.Icc (0 : ℝ) 1) (y : M'.carrier) :
    interchangeDiffeo f f' g g' (Sum.inr (glueL (glue f' (cylinder M')) g'
        (glueR f' (cylinder M') (toPrismSpace m M'.carrier (t, y))))) =
      glueL (glue (f.sum f') (cylinder (M.sum M'))) (g.sum g')
        (glueR (f.sum f') (cylinder (M.sum M'))
          (toPrismSpace m (M.sum M').carrier (t, Sum.inr y))) :=
  (interchangeDiffeo_glueL_glueR f f' g g' (Sum.inr _)).trans rfl

end ShortProofs.TuraevViroExtended.Pieces

end
