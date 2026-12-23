import Canon.Published2.SimpleDiagram.Empty
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Surface.SmoothMulticurveTwoPunctures
import Canon.Skein.MultiCurve.DehnThurston

/-!
# Tests for the empty simple diagram

The empty set is the only member of the class, the class has value one in the skein algebra, and
in the punctured half-plane the circle about the puncture belongs to another class.
-/

namespace Published2.SimpleDiagram.EmptySanity

open scoped Manifold ContDiff

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The empty set is the only multicurve isotopic to the empty simple diagram. -/
theorem mem_empty_iff {C : Set F} : C ∈ empty F ↔ C = ∅ := by
  refine (Surface.SmoothMulticurveClass.mem_mk_iff _).trans
    ⟨fun h => Surface.smoothIsotopic_empty_right_iff.1 h.2, ?_⟩
  rintro rfl
  exact ⟨Surface.isSmoothMulticurve_empty, Surface.SmoothIsotopic.refl _⟩

/-- The members of every other class have a loop. -/
theorem nonempty_of_ne_empty {c : Surface.SmoothMulticurveClass F} (hc : c ≠ empty F)
    {C : Set F} (hC : C ∈ c) : C.Nonempty := by
  by_contra h
  exact hc (Surface.SmoothMulticurveClass.eq_of_mem hC
    (mem_empty_iff.2 (Set.not_nonempty_iff_eq_empty.1 h)))

/-- The empty simple diagram represents the unit of the skein algebra of an oriented surface. -/
theorem curveClass_eq_one (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)
    {C : Set F} (hC : C ∈ empty F) : Skein.curveClass o R A C = 1 := by
  obtain rfl := mem_empty_iff.1 hC
  rw [Skein.curveClass_of_forall_isInteriorPoint o R A (C := (∅ : Set F)) (fun _ h => h.elim),
    Set.empty_prod, Skein.FramedLink.ofSet_empty]
  rfl

/-- In the half-plane without the point `(2, 0)`, a circle about that point is not in the empty
simple diagram. -/
theorem circle_notMem_empty :
    {x : Skein.SurfaceDiagram.PuncturedPlane.surface |
      (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = 1} ∉ empty _ := by
  intro h
  obtain ⟨h, h'⟩ := h
  exact Surface.mk_empty_ne_mk_core _ h h'.symm

/-- The half-plane with that circle in it: not every class is the empty simple diagram. -/
theorem exists_ne_empty : ∃ c, c ≠ empty Skein.SurfaceDiagram.PuncturedPlane.surface :=
  ⟨.mk _ Surface.isSmoothMulticurve_core, fun h => circle_notMem_empty (h ▸ ⟨_, rfl⟩)⟩

/-- A system of curves without trivial components is the empty reduced multicurve exactly if the
union of its curves is in the empty simple diagram. -/
theorem reducedMultiCurve_mk_eq_empty_iff {B : Finset F} (D : SimpleCurveSystem (𝓡∂ 2) F B)
    (hD : ∀ c, ¬ D.IsTrivial c) :
    ReducedMultiCurve.mk D hD = ReducedMultiCurve.empty (𝓡∂ 2) F B ↔
      (⋃ c, D.path c '' CurveDiagram.dom c) ∈ empty F := by
  have hE : (⋃ c, (SimpleCurveSystem.empty (𝓡∂ 2) F B).path c '' CurveDiagram.dom c) = ∅ :=
    Set.iUnion_eq_empty.2 fun c => c.elim Fin.elim0 Fin.elim0
  rw [mem_empty_iff]
  constructor
  · let f : {X : SimpleCurveSystem (𝓡∂ 2) F B // ∀ c, ¬ X.IsTrivial c} → Prop :=
      fun X => (⋃ c, X.1.path c '' CurveDiagram.dom c) = ∅
    have hf : ∀ X Y : {X : SimpleCurveSystem (𝓡∂ 2) F B // ∀ c, ¬ X.IsTrivial c},
        SimpleCurveSystem.IsotopicRel (B : Set F) (⋃ c, X.1.path c '' CurveDiagram.dom c)
          (⋃ c, Y.1.path c '' CurveDiagram.dom c) → f X = f Y := by
      rintro X Y ⟨h, -, -, -, hXY⟩
      simp only [f, ← hXY, Set.image_eq_empty]
    exact fun h => (congrArg (Quot.lift f hf) h).mpr hE
  · intro h
    refine Quot.sound ⟨fun _ => Homeomorph.refl F, continuous_snd, rfl, fun _ _ _ => rfl, ?_⟩
    rw [hE, h, Set.image_empty]

end Published2.SimpleDiagram.EmptySanity
