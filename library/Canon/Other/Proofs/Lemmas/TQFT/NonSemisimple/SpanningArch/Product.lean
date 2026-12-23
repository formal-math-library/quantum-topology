import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyParts
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphsAlong
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpanningArch.Cover
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# The pants join two balls to one

The two small balls as states of empty surfaces, side by side, followed by the exchange of the
middle parts and then by the pants beside the empty cylinder, are the large ball.

## Main definitions

* `Canon.SpanningArch.ballState`, `Canon.SpanningArch.pairedBalls`, `Canon.SpanningArch.exchanged`,
  `Canon.SpanningArch.withPants`.

## Main results

* `Canon.SpanningArch.isPants_pants`, `Canon.SpanningArch.isGluing_product`.
-/

noncomputable section

open CategoryTheory Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.SpanningArch

open RoundPants (planePoint couponPoint)
open CollaredDomain (incl val_incl)
open DecoratedSurface (gradingSphere Relabelling)
open DecoratedCobordism

variable (r : ℕ) [r.AtLeastTwo]

/-- The pants cut by the arch are the pants between spheres of degree zero. -/
theorem isPants_pants : IsPants 0 0 (pants r) := by
  refine ⟨by norm_num, rfl, rfl, rfl, rfl, ⟨rfl, fun _ ↦ rfl⟩,
    fun _ _ _ h ↦ absurd h Sum.inr_ne_inl, RoundPants.domain.val,
    ⟨RoundPants.domain.contMDiff_val, RoundPants.domain.val_injective,
      fun x ↦ (RoundPants.domain.bijective_differential_val x).1,
      RoundPants.domain.isOrientationPreserving_val, RoundPants.domain.range_val,
      fun _ hx ↦ pantsPiece.val_image r hx, pantsPiece.band_planar r, ?_⟩,
    RoundPants.val_inFace_inl, RoundPants.val_inFace_inr, RoundPants.val_outFace, ?_, ?_, ?_⟩
  · intro p q γ hp hq h
    refine pantsPiece.pathValue_eq_zero r (finite_pantsBase r) ?_ p q γ hp hq h
    rintro z (⟨x, ⟨c, rfl⟩, rfl⟩ | ⟨x, ⟨c, rfl⟩, rfl⟩)
    · obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
      · rw [show (pantsSource r).basePoint (finSumFinEquiv (Sum.inl c)) = Sum.inl _ from
          congrArg (Sum.map _ _) (finSumFinEquiv.symm_apply_apply _)]
        exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
          (val_inFace_left SphereCurves.southPole)).trans
            (by simp [planePoint, SphereCurves.southPole])
      · rw [show (pantsSource r).basePoint (finSumFinEquiv (Sum.inr c)) = Sum.inr _ from
          congrArg (Sum.map _ _) (finSumFinEquiv.symm_apply_apply _)]
        exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
          (val_inFace_right SphereCurves.southPole)).trans
            (by simp [planePoint, SphereCurves.southPole])
    · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
        (val_outFace_large SphereCurves.southPole)).trans
          (by simp [planePoint, SphereCurves.southPole])
  all_goals
    have hl := crossing_left.height_left
    have hl' := crossing_left.height_right
    have hr := crossing_right.height_left
    have hr' := crossing_right.height_right
    have ho := crossing_outer.height_left
    have ho' := crossing_outer.height_right
    norm_num at hl hl' hr hr' ho ho'
  · refine ⟨(0 : Fin 3), (pantsPiece.val_band (left_mem_Icc.2 zero_le_one)).trans ?_,
      (pantsPiece.val_band (right_mem_Icc.2 zero_le_one)).trans ?_⟩ <;>
    · ext i
      fin_cases i <;> norm_num [Piece.abscissa, archPoint, planePoint, hl, hl', ho]
  · refine ⟨(1 : Fin 3), (pantsPiece.val_band (left_mem_Icc.2 zero_le_one)).trans ?_,
      (pantsPiece.val_band (right_mem_Icc.2 zero_le_one)).trans ?_⟩ <;>
    · ext i
      fin_cases i <;> norm_num [Piece.abscissa, archPoint, planePoint, hl', hr]
  · refine ⟨(2 : Fin 3), (pantsPiece.val_band (left_mem_Icc.2 zero_le_one)).trans ?_,
      (pantsPiece.val_band (right_mem_Icc.2 zero_le_one)).trans ?_⟩ <;>
    · ext i
      fin_cases i <;> norm_num [Piece.abscissa, archPoint, planePoint, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, hr', ho']

/-- A ball as a state of an empty surface beside its sphere. -/
def ballState (b : BallData) (A : DecoratedSurface r) [IsEmpty A.surface.carrier] :
    DecoratedCobordism (DecoratedSurface.empty r) (A.disjointUnion (gradingSphere r 0)) :=
  (b.cobordism r).relabel (Relabelling.ofEmptyLeft A (gradingSphere r 0))

variable (A B : DecoratedSurface r) [IsEmpty A.surface.carrier] [IsEmpty B.surface.carrier]

/-- The two small balls side by side, out of one empty surface. -/
def pairedBalls : DecoratedCobordism (DecoratedSurface.empty r)
    ((A.disjointUnion (gradingSphere r 0)).disjointUnion
      (B.disjointUnion (gradingSphere r 0))) :=
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have : IsEmpty
      ((DecoratedSurface.empty r).disjointUnion (DecoratedSurface.empty r)).surface.carrier :=
    inferInstanceAs (IsEmpty
      ((ClosedOrientedManifold.empty 2).carrier ⊕ (ClosedOrientedManifold.empty 2).carrier))
  ((ballState r leftBall A).disjointSum (ballState r rightBall B)).changeEmptyIn

/-- The two balls with the spheres brought to the end. -/
def exchanged : DecoratedCobordism (DecoratedSurface.empty r)
    ((A.disjointUnion B).disjointUnion ((gradingSphere r 0).disjointUnion (gradingSphere r 0))) :=
  (pairedBalls r A B).relabel
    (Relabelling.sumFour A B (gradingSphere r 0) (gradingSphere r 0))

/-- The pants beside the cylinder of the empty part. -/
def withPants : DecoratedCobordism
    ((A.disjointUnion B).disjointUnion ((gradingSphere r 0).disjointUnion (gradingSphere r 0)))
    ((A.disjointUnion B).disjointUnion (gradingSphere r 0)) :=
  (A.disjointUnion B).identityCylinder.disjointSum (pants r)

/-- The large ball as a state. -/
def productBall : DecoratedCobordism (DecoratedSurface.empty r)
    ((A.disjointUnion B).disjointUnion (gradingSphere r 0)) :=
  have : IsEmpty (A.disjointUnion B).surface.carrier :=
    inferInstanceAs (IsEmpty (A.surface.carrier ⊕ B.surface.carrier))
  ballState r outerBall (A.disjointUnion B)

theorem injective_differential_sumElim {E H M M' N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M'] [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ M'] {f : M → N} {g : M' → N}
    (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g)
    (hf' : ∀ x, Injective (differential I I f x)) (hg' : ∀ x, Injective (differential I I g x))
    (x : M ⊕ M') : Injective (differential I I (Sum.elim f g) x) := by
  rcases x with x | x
  · have h := mfderiv_comp x (((hf.sumElim hg).mdifferentiable (by simp)) _)
      ((ContMDiff.inl (n := (1 : ℕ∞ω)) (I := I) (M := M) (M' := M')).mdifferentiable
        one_ne_zero x)
    rw [Sum.elim_comp_inl, mfderiv_sumInl (q := x) (p := Sum.inl x)] at h
    intro u v e
    refine hf' x ?_
    rw [differential, h]
    exact e
  · have h := mfderiv_comp x (((hf.sumElim hg).mdifferentiable (by simp)) _)
      ((ContMDiff.inr (n := (1 : ℕ∞ω)) (I := I) (M := M) (M' := M')).mdifferentiable
        one_ne_zero x)
    rw [Sum.elim_comp_inr, mfderiv_sumInr (q' := x)] at h
    intro u v e
    refine hg' x ?_
    rw [differential, h]
    exact e

theorem subsingleton_spherePair : Subsingleton (RealFirstCohomology
    (((A.disjointUnion B).disjointUnion
      ((gradingSphere r 0).disjointUnion (gradingSphere r 0))).surface.carrier)) := by
  have hs : Subsingleton (RealFirstCohomology (gradingSphere r 0).surface.carrier) := by
    have : Subsingleton (singularHomology 1 (UnitSphere 2)) :=
      subsingleton_singularHomology_sphere (m := 2) finrank_euclideanSpace_fin one_ne_zero
        (by norm_num)
    exact ⟨fun u v ↦ AddMonoidHom.ext fun z ↦
      (congrArg u (Subsingleton.elim (α := singularHomology 1 (UnitSphere 2)) z 0)).trans
        ((map_zero u).trans ((map_zero v).symm.trans
          (congrArg v (Subsingleton.elim (α := singularHomology 1 (UnitSphere 2)) z 0)).symm))⟩
  have : IsEmpty (A.disjointUnion B).surface.carrier :=
    inferInstanceAs (IsEmpty (A.surface.carrier ⊕ B.surface.carrier))
  exact ⟨fun _ _ ↦ RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap (Subsingleton.elim _ _)
    (RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap (hs.elim _ _) (hs.elim _ _))⟩

end Canon.SpanningArch

end
