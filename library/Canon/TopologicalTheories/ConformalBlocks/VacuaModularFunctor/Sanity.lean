/-
Tests of the vacua modular functors.
-/
import Canon.Bordism.ModularFunctor.Sanity
import Canon.TopologicalTheories.ConformalBlocks.Labels.Sanity
import Canon.TopologicalTheories.ConformalBlocks.Sewing.Sanity
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor.Sanity
import Canon.TopologicalTheories.ConformalBlocks.VacuaModularFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Rescale
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.UnionSwap
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Unique
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.VacuaClass
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.VacuaValues
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.VacuaFunctor
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.VacuaTorusImages

/-!
# Tests of the vacua modular functors

There is one at every `N` and `K`; the vacua modular functors are exactly the functors isomorphic
to one of them with its glueing rescaled label by label.

* The space of a surface has the dimension of the vacua of any pointed curve on it, with any number
  of further points.  The torus gives the number of Young diagrams with fewer than `N` rows and at
  most `K` columns, `(N - 1 + K).choose K`, so `K + 1` for `sl(2)`; the sphere with one point of a
  label other than `0` gives zero, with two points a line for dual labels alone, and with a box
  among three points the fusion rule of the vector representation.
* The integer `n` acts on an empty surface by `exp (-π i c n / 4)`, a full turn at a point of
  label `1` of `sl(2)` at level one by `i`: functors with a trivial anomaly, or mirror to them in
  that turn, are none.  From one Lagrangian subgroup of the torus to another a morphism does not
  act by the anomaly alone.
* One identification carries the morphisms and the sewing: a section vanishes near a degenerate
  curve where its components vanish.
* Disjoint unions are seen: the exchange of two summands exchanges the factors.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB BordismB.MarkedSurface
open _root_.ModularFunctor (LabelSet)

namespace FarTopology.ConformalBlocks.VacuaModularFunctorTest

open VacuaFunctorTest

attribute [local instance] isEmpty_carrier EmptySurface.isEmpty_pointIndex

variable {V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 1)}

/-- **The vacua of `sl(2)` at level one make a vacua modular functor**, on spaces which are
those of the covariantly constant sections. -/
theorem exists_isVacuaModularFunctor :
    ∃ V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) 1),
      IsVacuaModularFunctor V ∧ Nonempty (SectionIdentification V) :=
  let ⟨V, e, he⟩ := exists_isVacuaIdentification_level (le_rfl : 2 ≤ 2) 1
  ⟨V, ⟨e, he⟩, ⟨e⟩⟩

/-- **The scalar of each label is free**: rescaled glueing isomorphisms give again a vacua
modular functor. -/
theorem isVacuaModularFunctor_rescale (h : IsVacuaModularFunctor V)
    (a : LevelLabel (le_rfl : 2 ≤ 2) 1 → ℂˣ) : IsVacuaModularFunctor (rescale a V) :=
  h.rescale a

/-- **Nothing else is free**: any two vacua modular functors of `sl(N)` at level `K` are
isomorphic once the glueing of one is rescaled label by label. -/
theorem exists_isomorphism_rescale_of_isVacuaModularFunctor {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {V W : BordismB.ModularFunctor (LevelLabel hN K)} (hV : IsVacuaModularFunctor V)
    (hW : IsVacuaModularFunctor W) :
    ∃ a : LevelLabel hN K → ℂˣ,
      Nonempty (BordismB.ModularFunctor.Isomorphism (rescale a V) W) :=
  hV.exists_isomorphism_rescale hW

/-- The spaces of covariantly constant sections are finite-dimensional. -/
theorem finiteDimensional_sectionSpace (h : IsVacuaModularFunctor V)
    (X : MarkedSurface.Labeled (LevelLabel (le_rfl : 2 ≤ 2) 1)) :
    FiniteDimensional ℂ (sectionSpace X) := by
  obtain ⟨e, -⟩ := h
  exact (e X).finiteDimensional

/-- On an empty surface the space of sections is a line. -/
theorem finrank_sectionSpace_empty (h : IsVacuaModularFunctor V) :
    Module.finrank ℂ (sectionSpace (emptyObject le_rfl 1)) = 1 := by
  obtain ⟨e, -⟩ := h
  rw [← (e _).finrank_eq]
  exact V.finrank_empty _ (isEmpty_carrier le_rfl 1)

/-- The integer `1` multiplies the space of the empty surface by `exp (-π i / 4)`. -/
theorem map_anomalyMorphism (h : IsVacuaModularFunctor V) (x : V.obj (emptyObject le_rfl 1)) :
    V.map (anomalyMorphism le_rfl 1) x = Complex.exp (-(Real.pi * Complex.I) / 4) • x := by
  obtain ⟨e, he⟩ := h
  have h1 := isVacuaIdentification_anomaly he x
  norm_num at h1
  refine (e _).injective ?_
  rw [map_smul, EmptySurface.eq_constantSection _ _ (e _ (V.map _ x)) isEmptyElim,
    EmptySurface.eq_constantSection _ _ (Complex.exp (-(Real.pi * Complex.I) / 4) • e _ x)
      isEmptyElim]
  exact congrArg (EmptySurface.constantSection _ _) h1

/-- A functor on which the integer `1` acts trivially on the empty surface is not one. -/
theorem not_isVacuaModularFunctor_of_anomaly_trivial
    (htriv : ∀ x, V.map (anomalyMorphism le_rfl 1) x = x) : ¬ IsVacuaModularFunctor V := by
  intro h
  have : Nontrivial (V.obj (emptyObject le_rfl 1)) := Module.nontrivial_of_finrank_eq_succ (n := 0)
    (V.finrank_empty _ (isEmpty_carrier le_rfl 1))
  obtain ⟨x, hx⟩ := exists_ne (0 : V.obj (emptyObject le_rfl 1))
  have e := (map_anomalyMorphism h x).symm.trans (htriv x)
  have h1 : (Complex.exp (-(Real.pi * Complex.I) / 4) - 1) • x = 0 := by
    rw [sub_smul, one_smul, e, sub_self]
  have h2 := congrArg Complex.im (sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hx))
  simp [Complex.exp_im, neg_div] at h2

open scoped Topology in
/-- **One identification carries both**: the integer `1` acts on the empty surface by
`exp (-π i / 4)` in the same identification in which a vector whose components vanish at a curve
vanishes at the curves plumbed from it with small parameters. -/
theorem exists_identification_anomaly_sewn (h : IsVacuaModularFunctor V) :
    ∃ e : SectionIdentification V,
      (∀ x, value _ (e _ (V.map (anomalyMorphism le_rfl 1) x)) =
        Complex.exp (-(Real.pi * Complex.I) / 4) * value _ (e _ x)) ∧
      ∀ (S S' : MarkedSurface) (p q : S.points)
        (g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
          Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)))
        (G : S.Glueing p q g S') (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (l : S'.points → LevelLabel (le_rfl : 2 ≤ 2) 1)
          (x : V.obj (Labeled.mk S' l)),
          (∀ μ, (e _ (V.glueIso G l x μ)).1 m c = 0) →
            ∀ c', PointedCurve.IsPlumbed G c t c' → (e _ x).1 m c' = 0 := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun x => ?_, fun S S' p q g G m c hc => ?_⟩
  · have h := isVacuaIdentification_anomaly he x
    norm_num at h
    exact h
  · filter_upwards [SewingTest.eventually_eq_of_isSewing he.2.2 G c hc] with t ht l x hx c' hc'
    refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
    have h0 := ht l x 0 (fun μ => (hx μ).trans (by simp; rfl)) c' hc' u
    rw [map_zero] at h0
    exact h0

/-- **The Verlinde number of the torus**: at `N = 2` and level `K` the covariantly constant
sections of the torus without points have dimension `K + 1`. -/
theorem finrank_sectionSpace_torus {K : ℕ}
    {V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) K)} (h : IsVacuaModularFunctor V)
    (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (l : (SphereTorus.markedTorusWith ∅ r').points → LevelLabel (le_rfl : 2 ≤ 2) K) :
    Module.finrank ℂ (sectionSpace (Labeled.mk (SphereTorus.markedTorusWith ∅ r') l)) = K + 1 := by
  obtain ⟨e, -⟩ := h
  rw [← (e _).finrank_eq, ModularFunctorSanity.finrank_obj_torus V r' l]
  exact LevelLabel.Test.natCard_two K

/-- **One point with a label other than `0`**: the sphere has no section but zero. -/
theorem finrank_sectionSpace_sphere_one {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {V : BordismB.ModularFunctor (LevelLabel hN K)} (h : IsVacuaModularFunctor V)
    (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (l : P → LevelLabel hN K) (x : P) (hx : ∀ z : P, z = x) (hl : l x ≠ LabelSet.one) :
    Module.finrank ℂ (sectionSpace (Labeled.mk (markedSphere P r) l)) = 0 := by
  obtain ⟨e, -⟩ := h
  rw [← (e _).finrank_eq]
  exact (V.finrank_sphere_one P r l x hx).2 hl

/-- **There is one at every `N` and every level.** -/
theorem exists_isVacuaModularFunctor_level {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    ∃ V : BordismB.ModularFunctor (LevelLabel hN K), IsVacuaModularFunctor V :=
  let ⟨V, e, he⟩ := exists_isVacuaIdentification_level hN K
  ⟨V, e, he⟩

/-- **What is isomorphic to an identified functor is one.** -/
theorem isVacuaModularFunctor_of_isomorphism {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {V W : BordismB.ModularFunctor (LevelLabel hN K)} {e : SectionIdentification V}
    (he : IsVacuaIdentification V e) (I : BordismB.ModularFunctor.Isomorphism V W) :
    IsVacuaModularFunctor W :=
  VacuaClass.of_isomorphism ⟨e, he⟩ I

/-- **One class**: the vacua modular functors are the copies of one of them rescaled label by
label. -/
theorem isVacuaModularFunctor_iff {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {V W : BordismB.ModularFunctor (LevelLabel hN K)} (hV : IsVacuaModularFunctor V) :
    IsVacuaModularFunctor W ↔ ∃ a : LevelLabel hN K → ℂˣ,
      Nonempty (BordismB.ModularFunctor.Isomorphism (rescale a V) W) :=
  VacuaClass.iff_exists_isomorphism_rescale hV

/-- **The spaces are vacua**: the dimension is that of the vacua of any pointed curve on the
surface, whatever the number of its further points. -/
theorem finrank_obj_eq_finrank_vacua {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {V : BordismB.ModularFunctor (LevelLabel hN K)} (h : IsVacuaModularFunctor V)
    (X : Labeled (LevelLabel hN K)) {m : ℕ} (c : PointedCurve X.toMarkedSurface m) :
    Module.finrank ℂ (V.obj X) = Module.finrank ℂ (vacua hN c (labelWeight X)) :=
  VacuaClass.finrank_obj_eq_vacua h X c

/-- **The Verlinde number of the torus of `sl(N)`**: the number of Young diagrams with fewer than
`N` rows and at most `K` columns, `(N - 1 + K).choose K`. -/
theorem finrank_sectionSpace_torus_diagrams {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {V : BordismB.ModularFunctor (LevelLabel hN K)} (h : IsVacuaModularFunctor V)
    (r' : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (l : (SphereTorus.markedTorusWith ∅ r').points → LevelLabel hN K) :
    Module.finrank ℂ (sectionSpace (Labeled.mk (SphereTorus.markedTorusWith ∅ r') l)) =
        Nat.card (YoungDiagram.admissible N K) ∧
      Module.finrank ℂ (sectionSpace (Labeled.mk (SphereTorus.markedTorusWith ∅ r') l)) =
        (N - 1 + K).choose K := by
  obtain ⟨e, -⟩ := h
  rw [← (e _).finrank_eq, ModularFunctorSanity.finrank_obj_torus V r' l]
  exact ⟨VacuaClass.natCard_levelLabel_eq_admissible, VacuaClass.natCard_levelLabel⟩

/-- **Two fundamental labels of `sl(3)` on the sphere**: a line when the second is the dual of the
first, no section but zero when it is the same. -/
theorem finrank_sectionSpace_sphere_two
    {V : BordismB.ModularFunctor (LevelLabel (le_of_lt (Nat.lt_succ_self 2)) 1)}
    (h : IsVacuaModularFunctor V) (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier)))
    (l : P → LevelLabel (le_of_lt (Nat.lt_succ_self 2)) 1) (x y : P) (hxy : x ≠ y)
    (hP : ∀ z : P, z = x ∨ z = y) (hx : l x = LevelLabel.Test.fundamental) :
    (l y = LabelSet.dual LevelLabel.Test.fundamental →
        Module.finrank ℂ (sectionSpace (Labeled.mk (markedSphere P r) l)) = 1) ∧
      (l y = LevelLabel.Test.fundamental →
        Module.finrank ℂ (sectionSpace (Labeled.mk (markedSphere P r) l)) = 0) := by
  obtain ⟨e, -⟩ := h
  rw [← (e _).finrank_eq]
  refine ⟨fun hy => (V.finrank_sphere_two P r l x y hxy hP).1 ?_,
    fun hy => (V.finrank_sphere_two P r l x y hxy hP).2 ?_⟩
  · rw [hx, hy, LabelSet.dual_dual]
  · rw [hx, hy]
    exact LevelLabel.Test.dual_fundamental.2.symm

/-- **The fusion rule with the box**: for `sl(2)` three boxes on the sphere give zero, and two
boxes with a trivial label a line. -/
theorem finrank_obj_sphere_boxes {K : ℕ}
    {V : BordismB.ModularFunctor (LevelLabel (le_rfl : 2 ≤ 2) K)} (h : IsVacuaModularFunctor V)
    {P : Finset (ClosedOrientedManifold.sphere 2).carrier}
    {R : ∀ x : P, Module.RaySpace
      (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier))}
    (l : P → LevelLabel (le_rfl : 2 ≤ 2) K) (x y z : P) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hP : ∀ w : P, w = x ∨ w = y ∨ w = z) (hz : (l z).weight.1 = fun _ => 1)
    (hx : (l x).weight.1 = fun _ => 1) :
    ((l y).weight.1 = (fun _ => 1) →
        Module.finrank ℂ (V.obj (Labeled.mk (markedSphere P R) l)) = 0) ∧
      ((l y).weight.1 = 0 → Module.finrank ℂ (V.obj (Labeled.mk (markedSphere P R) l)) = 1) :=
  VacuaValues.finrank_obj_sphere_three_boxes_two h l x y z hxy hxz hyz hP hz hx

/-- **The central charge at every `N` and `K`**: on an empty surface the integer `n` acts by
`exp (-π i c n / 4)` with `c = K (N² - 1) / (K + N)`. -/
theorem map_eq_smul_empty {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {V : BordismB.ModularFunctor (LevelLabel hN K)} (h : IsVacuaModularFunctor V)
    (X : Labeled (LevelLabel hN K)) [IsEmpty X.toMarkedSurface.surface.carrier] (f : X ⟶ X)
    (x : V.obj X) :
    V.map f x = Complex.exp (-((Real.pi : ℂ) * Complex.I *
      ((K : ℂ) * ((N : ℂ) ^ 2 - 1) / ((K : ℂ) + N)) * f.toMorphism.weight) / 4) • x :=
  VacuaClass.map_eq_smul_of_empty h X f x

/-- **An example with the anomaly**: at every `N` and `K` some vacua modular functor has the
integer `n` act on empty surfaces by `exp (-π i c n / 4)`. -/
theorem exists_isVacuaModularFunctor_anomaly {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    ∃ V : BordismB.ModularFunctor (LevelLabel hN K), IsVacuaModularFunctor V ∧
      ∀ (X : Labeled (LevelLabel hN K)) [IsEmpty X.toMarkedSurface.surface.carrier] (f : X ⟶ X)
        (x : V.obj X),
        V.map f x = Complex.exp (-((Real.pi : ℂ) * Complex.I *
          ((K : ℂ) * ((N : ℂ) ^ 2 - 1) / ((K : ℂ) + N)) * f.toMorphism.weight) / 4) • x :=
  let ⟨V, hV⟩ := exists_isVacuaModularFunctor_level hN K
  ⟨V, hV, fun X _ f x => map_eq_smul_empty hV X f x⟩

/-- **The conformal weight is seen**: a functor in which a full turn at a point of label `1` of
`sl(2)` at level one multiplies by `-i`, where the vacua give `i`, is none. -/
theorem not_isVacuaModularFunctor_of_mirror_turn
    (h : ∀ x : V.obj (standardLabeled fun _ : Fin 2 => VacuaValues.levelOneBox),
      V.map (pointTurnHom (fun _ : Fin 2 => VacuaValues.levelOneBox) 0 1 0) x = -Complex.I • x) :
    ¬ IsVacuaModularFunctor V :=
  VacuaValues.not_isVacuaModularFunctor_of_turn h

/-- The vacua give `i` there. -/
theorem map_pointTurn (h : IsVacuaModularFunctor V)
    (x : V.obj (standardLabeled fun _ : Fin 2 => VacuaValues.levelOneBox)) :
    V.map (pointTurnHom (fun _ : Fin 2 => VacuaValues.levelOneBox) 0 1 0) x = Complex.I • x :=
  VacuaValues.map_pointTurnHom_levelOne h x

open AlgebraicTopology Manifold.FlatTorus QuantisationTheory.VacuaTests in
/-- **The Lagrangian subgroup acts**: at a positive level the identity of the torus from the line
of one circle to that of the other does not act by the anomaly of its integer alone. -/
theorem exists_map_ne_anomaly {N : ℕ} {hN : 2 ≤ N} {K : ℕ} (hK : 0 < K)
    {V : BordismB.ModularFunctor (LevelLabel hN K)} (h : IsVacuaModularFunctor V) (s : ℤ) :
    ∃ (e : SectionIdentification V)
      (x : V.obj (labeledTorus hN K isIntegralLagrangian_flatTorus_span_windingClassOne))
      (c : PointedCurve (labeledTorus hN K
        isIntegralLagrangian_flatTorus_span_windingClassOne).toMarkedSurface 1)
      (c' : PointedCurve (labeledTorus hN K
        isIntegralLagrangian_flatTorus_span_windingClassTwo).toMarkedSurface 1),
      PointedCurve.IsImage (QuantisationTheory.VacuaTests.idDiffeo
          isIntegralLagrangian_flatTorus_span_windingClassOne
          isIntegralLagrangian_flatTorus_span_windingClassTwo) c c' ∧
        ¬ IsPushforward hN (QuantisationTheory.VacuaTests.idDiffeo
            isIntegralLagrangian_flatTorus_span_windingClassOne
            isIntegralLagrangian_flatTorus_span_windingClassTwo)
          (labelWeight (labeledTorus hN K isIntegralLagrangian_flatTorus_span_windingClassOne))
          (labelWeight (labeledTorus hN K isIntegralLagrangian_flatTorus_span_windingClassTwo))
          (fun p => absurd p.2 (Finset.notMem_empty _))
          (frameFactor (centralCharge N K) 0 s • (e _ x).1 1 c)
          ((e _ (V.map (idMorphism hN K isIntegralLagrangian_flatTorus_span_windingClassOne
            isIntegralLagrangian_flatTorus_span_windingClassTwo s) x)).1 1 c') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨Φ, Ψ, c, c', hΨ, hc, hn⟩ := exists_isSectionImage_not_anomaly hN hK s
  obtain ⟨x, rfl⟩ := (e _).surjective Φ
  refine ⟨e, x, c, c', hc, ?_⟩
  rwa [(existsUnique_isSectionImage _ _).unique (he.1 _ _ _ x) hΨ]

/-- **Disjoint unions are seen**: the exchange of the two surfaces of a union acts as the exchange
of the factors, with scalar one. -/
theorem hasSymmetricUnion_of_isVacuaModularFunctor {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {V : BordismB.ModularFunctor (LevelLabel hN K)} (h : IsVacuaModularFunctor V) :
    HasSymmetricUnion V :=
  h.hasSymmetricUnion

end FarTopology.ConformalBlocks.VacuaModularFunctorTest

end
