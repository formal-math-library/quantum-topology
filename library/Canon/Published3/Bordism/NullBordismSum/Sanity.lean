/-
Tests for disjoint unions of null-bordisms.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.GluckCriterion.DomainSum
import Canon.Lemmas.Bordism.RoundDisc
import Canon.Published3.Bordism.NullBordismSum

/-!
# Tests for disjoint unions of null-bordisms

* In the bordism category, the disjoint union is the tensor product of the two morphisms, after the
  identification of the empty manifold with its disjoint union with itself.
* If two bordisms are disjoint domains of an oriented manifold, their disjoint union is the union of
  the domains; for instance two disjoint closed discs in the plane.
* The disjoint union of two discs is not connected, and that of two empty manifolds is empty.
-/

namespace Published3.NullBordismSumSanity

open Set BordismB BordismB.ClosedOrientedManifold CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

variable {m : ℕ} {N N' : ClosedOrientedManifold m} {W : BordismB (empty m) N}
  {W' : BordismB (empty m) N'}

/-- **Link.**  The class of the disjoint union is the tensor product of the classes in the monoidal
category of bordisms. -/
theorem mk_nullBordismSum (W : BordismB (empty m) N) (W' : BordismB (empty m) N') :
    (Hom.mk (nullBordismSum W W') : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ N') =
      (λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫ (Hom.mk W ⊗ₘ Hom.mk W') :=
  (Hom.ofDiffeo_comp_mk (W.sum W') (emptySum (empty m)).symm _).symm

/-- **Property.**  The boundary of the disjoint union is that of the two manifolds. -/
theorem outEnd_nullBordismSum (y : (N.sum N').carrier) :
    (nullBordismSum W W').outEnd y = Sum.map W.outEnd W'.outEnd y :=
  outEnd_sum W W' y

/-- **Property.**  The disjoint union of two bordisms that are disjoint domains of an oriented
manifold is the union of the domains. -/
theorem isDomain_union {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] [T2Space X] {o : Manifold.Orientation I X}
    {ι : W.carrier → X} {ι' : W'.carrier → X} (h : IsDomain o W ι) (h' : IsDomain o W' ι')
    (hd : Disjoint (range ι) (range ι')) :
    IsDomain o (nullBordismSum W W') (Sum.elim ι ι') ∧
      range (Sum.elim ι ι') = range ι ∪ range ι' :=
  ⟨h.sum h' hd, Sum.elim_range ι ι'⟩

/-- The inclusion of the unit disc followed by a translation. -/
noncomputable def shiftedDisc (c : EuclideanSpace ℝ (Fin 2)) :
    roundDisc.carrier → EuclideanSpace ℝ (Fin 2) :=
  (c + ·) ∘ roundDiscVal

/-- The disc is the closed disc with centre `c` in the plane. -/
theorem isDomain_shiftedDisc (c : EuclideanSpace ℝ (Fin 2)) :
    IsDomain (Manifold.Orientation.euclidean 2) roundDisc (shiftedDisc c) ∧
      range (shiftedDisc c) = Metric.closedBall c 1 := by
  have hs : ∀ a : EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡 2) (𝓡 2) ∞ (a + ·) := fun a =>
    (contDiff_const.add contDiff_id).contMDiff
  have h0 : IsDomain (Manifold.Orientation.euclidean 2) roundDisc roundDiscVal :=
    ⟨isSmoothDomain_roundDiscVal.injective, isSmoothDomain_roundDiscVal.contMDiff,
      isSmoothDomain_roundDiscVal.lift, preserves_roundDiscVal⟩
  refine ⟨h0.comp_left (add_right_injective c) (hs c)
    (fun {E' _ _ H' _} J {S _ _} f s hf => ?_) ?_, ?_⟩
  · exact ((hs (-c)).contMDiffAt.comp s hf).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => (neg_add_cancel_left c (f u)).symm)
  · refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun z =>
      Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [fderiv_const_add, fderiv_fun_id]
    simp [ContinuousLinearMap.det]
  · rw [shiftedDisc, range_comp, range_roundDiscVal]
    simp

/-- **Value.**  Two closed discs in the plane whose centres have distance greater than two. -/
theorem isDomain_two_discs {c c' : EuclideanSpace ℝ (Fin 2)} (h : 2 < dist c c') :
    IsDomain (Manifold.Orientation.euclidean 2) (nullBordismSum roundDisc roundDisc)
        (Sum.elim (shiftedDisc c) (shiftedDisc c')) ∧
      range (Sum.elim (shiftedDisc c) (shiftedDisc c')) =
        Metric.closedBall c 1 ∪ Metric.closedBall c' 1 := by
  obtain ⟨h1, h2⟩ := isDomain_shiftedDisc c
  obtain ⟨h3, h4⟩ := isDomain_shiftedDisc c'
  rw [← h2, ← h4]
  refine isDomain_union h1 h3 ?_
  rw [h2, h4]
  exact Metric.closedBall_disjoint_closedBall (by linarith)

/-- **Counterexample.**  The disjoint union of two discs is not connected. -/
theorem not_connectedSpace_two_discs :
    ¬ ConnectedSpace (nullBordismSum roundDisc roundDisc).carrier :=
  have := nonempty_roundDisc
  not_connectedSpace_sum roundDisc.carrier roundDisc.carrier

/-- **Value.**  The disjoint union of two empty manifolds is empty. -/
theorem isEmpty_nullBordismSum_empty :
    IsEmpty (nullBordismSum (emptyBordism (empty 1) (empty 1))
      (emptyBordism (empty 1) (empty 1))).carrier :=
  inferInstanceAs (IsEmpty ((emptyBordism (empty 1) (empty 1)).carrier ⊕
    (emptyBordism (empty 1) (empty 1)).carrier))

end Published3.NullBordismSumSanity
