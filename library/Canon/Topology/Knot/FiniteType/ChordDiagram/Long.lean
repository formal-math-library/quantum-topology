import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.UnitInterval


noncomputable section

open scoped TensorProduct

namespace LinearChordDiagram

variable (R : Type*) [CommRing R]

def fourTermRelators (n : ℕ) : Submodule R ({D : LinearChordDiagram // D.degree = n} →₀ R) :=
  Submodule.span R {x | ∃ (D : Fin 4 → LinearChordDiagram) (h : ∀ i, (D i).degree = n),
    IsFourTerm (D 0) (D 1) (D 2) (D 3) ∧
      x = .single ⟨D 1, h 1⟩ 1 - .single ⟨D 0, h 0⟩ 1 + .single ⟨D 3, h 3⟩ 1 - .single ⟨D 2, h 2⟩ 1}

abbrev FramedModule (n : ℕ) : Type _ :=
  ({D : LinearChordDiagram // D.degree = n} →₀ R) ⧸ fourTermRelators R n

abbrev GradedFramedModule : Type _ := DirectSum ℕ (FramedModule R)

/-- The closure map `(A_n^fr)_long → A_n^fr`: the linear map which takes the class of a long chord
diagram with `n` chords to the class of the chord diagram on the circle got by joining the two ends
of the line. It exists because the closure of a four-term combination on the line is a four-term
combination on the circle.

See more: cdm-vassiliev-book p.116
See more: cdm-vassiliev-book p.116
Convention: the coefficients are any commutative ring, a field in the source. -/
def closeUp (n : ℕ) : FramedModule R n →ₗ[R] ChordDiagram.FramedModule R n :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain R R fun D => ⟨ChordDiagram.mk D.1, D.2⟩) <|
    Submodule.span_le.2 fun _ ⟨D, h, h4, hx⟩ => Submodule.subset_span ⟨D, h, h4, by
      subst hx; simp only [map_sub, map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]⟩

def intersectionNumber (D : LinearChordDiagram) : ℕ := Nat.card D.intersectionGraph.edgeSet

def IsTwoTerm (D E : LinearChordDiagram) : Prop :=
  (∃ D₂ D₃, IsFourTerm D D₂ D₃ E) ∨ ∃ D₁ D₄, IsFourTerm D₁ D E D₄

def arcPoint (n i : ℕ) (t : ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨Complex.exp ((Real.pi * (i + t / 4) / n : ℝ) * Complex.I), Metric.mem_closedBall.2
    (le_of_eq (by rw [dist_zero_right, Complex.norm_exp_ofReal_mul_I]))⟩

abbrev RibbonPiece (D : LinearChordDiagram) : Type :=
  Metric.closedBall (0 : ℂ) 1 ⊕ {i // i < D.pair i} × unitInterval × Set.Icc (-1 : ℝ) 1

inductive RibbonGlue (D : LinearChordDiagram) : D.RibbonPiece → D.RibbonPiece → Prop
  | start (k : {i // i < D.pair i}) (t : Set.Icc (-1 : ℝ) 1) :
      RibbonGlue D (.inr (k, 0, t)) (.inl (arcPoint D.degree k t))
  | finish (k : {i // i < D.pair i}) (t : Set.Icc (-1 : ℝ) 1) :
      RibbonGlue D (.inr (k, 1, t)) (.inl (arcPoint D.degree (D.pair k) (-t)))

def RibbonSurface (D : LinearChordDiagram) : Type := Quot D.RibbonGlue

instance (D : LinearChordDiagram) : TopologicalSpace D.RibbonSurface :=
  inferInstanceAs (TopologicalSpace (Quot D.RibbonGlue))

def chordLoop (D : LinearChordDiagram) (k : {i // i < D.pair i}) :
    Path (Quot.mk D.RibbonGlue (.inl (arcPoint D.degree k 0)) : D.RibbonSurface)
      (Quot.mk D.RibbonGlue (.inl (arcPoint D.degree k 0))) :=
  have hq : Continuous (Quot.mk D.RibbonGlue) := continuous_quot_mk
  Path.trans
    (Path.cast
      { toFun := fun s => Quot.mk D.RibbonGlue (.inr (k, s, ⟨0, by norm_num⟩))
        continuous_toFun := hq.comp (continuous_inr.comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
        source' := rfl
        target' := rfl }
      (Quot.sound (RibbonGlue.start k ⟨0, by norm_num⟩)).symm
      (by simpa using (Quot.sound (RibbonGlue.finish k ⟨0, by norm_num⟩)).symm))
    (Path.map (show Path (arcPoint D.degree (D.pair k) 0) (arcPoint D.degree k 0) from
      { toFun := fun s => ⟨AffineMap.lineMap (arcPoint D.degree (D.pair k) 0 : ℂ)
          (arcPoint D.degree k 0 : ℂ) (s : ℝ), (convex_closedBall (0 : ℂ) 1).lineMap_mem
            (arcPoint _ _ _).2 (arcPoint _ _ _).2 s.2⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) })
      (hq.comp continuous_inl))

def pairPerm (D : LinearChordDiagram) : Equiv.Perm (Fin (2 * D.degree)) :=
  Function.Involutive.toPerm (fun i => ⟨D.pair i, by_contra fun h => absurd ((D.pair_eq_self i).1
    (((D.pair_eq_self _).2 (not_lt.1 h)).symm.trans (D.pair_pair i))) (not_le.2 i.2)⟩)
    fun i => Fin.ext (D.pair_pair i)

def boundaryPerm (D : LinearChordDiagram) : Equiv.Perm (Fin (2 * D.degree)) :=
  (finRotate _).trans D.pairPerm

def boundaryCount (D : LinearChordDiagram) : ℕ :=
  if D.degree = 0 then 1 else Multiset.card D.boundaryPerm.partition.parts

def genus (D : LinearChordDiagram) : ℕ := (D.degree + 1 - D.boundaryCount) / 2

end LinearChordDiagram

namespace ChordDiagram

def intersectionNumber (C : ChordDiagram) : ℤ := (Quot.out C).intersectionNumber

def IsTwoTerm (C C' : ChordDiagram) : Prop :=
  ∃ D E : LinearChordDiagram, mk D = C ∧ mk E = C' ∧ D.IsTwoTerm E

abbrev RibbonSurface (C : ChordDiagram) : Type := (Quot.out C).RibbonSurface

def genus (C : ChordDiagram) : ℕ := (Quot.out C).genus

end ChordDiagram

namespace LinearChordDiagramAlgebra

variable (R : Type*) [CommRing R]

def mk (D : LinearChordDiagram) : LinearChordDiagramAlgebra R :=
  RingQuot.mkAlgHom R (LinearChordDiagram.Rel R) (MonoidAlgebra.of R LinearChordDiagram D)

def diagramComul (D : LinearChordDiagram) :
    LinearChordDiagramAlgebra R ⊗[R] LinearChordDiagramAlgebra R :=
  ∑ J ∈ D.chords.powerset, mk R (D.restrict J) ⊗ₜ mk R (D.restrict (D.chords \ J))

end LinearChordDiagramAlgebra
