/-
Tests for the link over a plane diagram with a height function.
-/
import Canon.Published3.Diagram.HeightLift
import Canon.Diagram.Projection.Sanity
import Canon.Lemmas.Diagram.PlaneLift

/-!
# Tests for `Published3.IsCompatibleHeight` and `Published3.heightLift`

* Values: the curves of the link written out; the diagram is the vertical projection of the link.
* Every link is of this form: the links that project onto `D` are the links over `D`, and the
  heights are determined by the link.
* Every diagram has a compatible height function.  The heights between two compatible ones are
  compatible, and so all links over a diagram are isotopic: they are the links with this diagram.
* Examples: the unknot over the round circle, the kinked unknot over the figure eight, and the left
  trefoil over the curve with three crossings.
* Non-examples: a constant is not a height function for the figure eight, and neither are the
  negatives of compatible heights; these belong to the mirror image.
-/

namespace Published3

namespace HeightLiftSanity

open scoped Manifold ContDiff
open Diagram Diagram.PlaneDiagram

variable {n : ℕ} {D : PlaneDiagram n} {h h' : Fin n → ℝ → ℝ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Value. The curves of the link: the first two coordinates are those of the diagram, the third
one is the height. -/
theorem heightLift_apply (hh : IsCompatibleHeight D h) (i : Fin n) (t : ℝ) :
    heightLift hh i t = !₂[D i t 0, D i t 1, h i t] := rfl

/-- **The diagram is the projection of the link.** -/
theorem isProjectionOf_heightLift (hh : IsCompatibleHeight D h) :
    D.IsProjectionOf (heightLift hh) := by
  refine ⟨fun i t => PiLp.ext fun k => ?_, hh.isOver_iff⟩
  fin_cases k <;> simp [vertProj, heightLift_apply]

/-- The heights of a link that projects onto `D` are compatible with `D`. -/
theorem isCompatibleHeight_of_isProjectionOf (hL : D.IsProjectionOf L) :
    IsCompatibleHeight D fun i t => L i t 2 where
  contDiff i := contDiff_euclidean.1 (L.contDiff i) 2
  periodic i t := by simp only [L.periodic i t]
  isOver_iff := hL.2

/-- **Every link that projects onto `D` is a link over `D`**, for exactly one height function. -/
theorem isProjectionOf_iff_existsUnique : D.IsProjectionOf L ↔
    ∃! h : Fin n → ℝ → ℝ, ∃ hh : IsCompatibleHeight D h, heightLift hh = L := by
  constructor
  · intro hL
    refine ⟨_, ⟨isCompatibleHeight_of_isProjectionOf hL, ?_⟩, ?_⟩
    · ext i t k
      rw [heightLift_apply, hL.1 i t]
      fin_cases k <;> simp [vertProj]
    · rintro h ⟨hh, rfl⟩
      rfl
  · rintro ⟨h, ⟨hh, rfl⟩, -⟩
    exact isProjectionOf_heightLift hh

/-- **Every plane diagram has a compatible height function.** -/
theorem exists_isCompatibleHeight (D : PlaneDiagram n) : ∃ h, IsCompatibleHeight D h := by
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  exact ⟨_, isCompatibleHeight_of_isProjectionOf hL⟩

/-- The heights on the way from one compatible height function to another are compatible: the links
over `D` are joined by a vertical isotopy. -/
theorem isCompatibleHeight_segment (hh : IsCompatibleHeight D h) (hh' : IsCompatibleHeight D h')
    {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    IsCompatibleHeight D fun i t => (1 - u) * h i t + u * h' i t where
  contDiff i := (contDiff_const.mul (hh.contDiff i)).add (contDiff_const.mul (hh'.contDiff i))
  periodic i t := by simp only [hh.periodic i t, hh'.periodic i t]
  isOver_iff i j s t hst hne := by
    have e := hh.isOver_iff i j s t hst hne
    have e' := hh'.isOver_iff i j s t hst hne
    constructor
    · intro ho
      have a := e.1 ho
      have a' := e'.1 ho
      rcases h0.eq_or_lt with rfl | hu
      · linarith
      · nlinarith
    · intro hlt
      by_contra ho
      have a := not_lt.1 (mt e.2 ho)
      have a' := not_lt.1 (mt e'.2 ho)
      nlinarith

/-- **The link does not depend on the heights**, up to isotopy. -/
theorem isotopicB_heightLift (hh : IsCompatibleHeight D h) (hh' : IsCompatibleHeight D h') :
    (heightLift hh).IsotopicB (heightLift hh') :=
  (isProjectionOf_heightLift hh).isotopic (isProjectionOf_heightLift hh')

/-- The links with the diagram `D` are the links isotopic to the link over `D`. -/
theorem isDiagramOf_iff_isotopicB_heightLift (hh : IsCompatibleHeight D h) :
    D.IsDiagramOf L ↔ L.IsotopicB (heightLift hh) :=
  (isProjectionOf_heightLift hh).isDiagramOf_iff_isotopic

/-- Example. The round circle at height `0` is the unknot. -/
theorem heightLift_roundPlane :
    ∃ hh : IsCompatibleHeight Example.roundPlane fun _ _ => 0, heightLift hh = Knot.unknot := by
  obtain ⟨h, ⟨hh, e⟩, -⟩ := isProjectionOf_iff_existsUnique.1 roundPlane_isProjectionOf_unknot
  have h0 : h = fun _ _ => 0 := funext fun i => funext fun t => by
    rw [← show heightLift hh i t 2 = h i t from rfl, e]
    rfl
  subst h0
  exact ⟨hh, e⟩

/-- Example. The figure eight with the height `cos t` is the kinked unknot. -/
theorem heightLift_kinkPlane :
    ∃ hh : IsCompatibleHeight Example.kinkPlane fun _ t => Real.cos t,
      heightLift hh = Knot.kinkKnot 0 := by
  obtain ⟨h, ⟨hh, e⟩, -⟩ := isProjectionOf_iff_existsUnique.1 (kinkPlane_isProjectionOf_kinkKnot 0)
  have h0 : h = fun _ t => Real.cos t := funext fun i => funext fun t => by
    rw [← show heightLift hh i t 2 = h i t from rfl, e, Knot.kinkKnot_apply_two, add_zero]
  subst h0
  exact ⟨hh, e⟩

/-- Example. Every link over the trefoil diagram is a left trefoil. -/
theorem heightLift_trefoilPlane {h : Fin 1 → ℝ → ℝ}
    (hh : IsCompatibleHeight Example.trefoilPlane h) : (heightLift hh).IsotopicB Knot.leftTrefoil :=
  (isProjectionOf_heightLift hh).isotopic trefoilPlane_isProjectionOf_leftTrefoil

/-- Non-example. A constant is not a height function for the figure eight, whose branches would
meet. -/
theorem not_isCompatibleHeight_const (c : ℝ) :
    ¬ IsCompatibleHeight Example.kinkPlane fun _ _ => c := fun hh =>
  lt_irrefl c ((hh.isOver_iff 0 0 0 Real.pi (Example.kinkPlane_zero_eq_pi 0 0)
    (Example.not_sameParam_zero_pi 0 0)).1 (Example.kinkPlane_isOver_zero 0))

/-- The negatives of the heights belong to the mirror image: the link over the mirror image of the
diagram is the mirror image of the link. -/
theorem heightLift_mirror (hh : IsCompatibleHeight D h) :
    ∃ hh' : IsCompatibleHeight D.mirror fun i t => -h i t,
      heightLift hh' = (heightLift hh).mirror := by
  obtain ⟨h', ⟨hh', e⟩, -⟩ :=
    isProjectionOf_iff_existsUnique.1 (isProjectionOf_heightLift hh).mirror
  have h0 : h' = fun i t => -h i t := funext fun i => funext fun t => by
    rw [← show heightLift hh' i t 2 = h' i t from rfl, e]
    rfl
  subst h0
  exact ⟨hh', e⟩

/-- Non-example. With the negative of the height `cos t` the figure eight gets the wrong branch on
top. -/
theorem not_isCompatibleHeight_neg :
    ¬ IsCompatibleHeight Example.kinkPlane fun _ t => -Real.cos t := by
  intro hh
  have e := (hh.isOver_iff 0 0 0 Real.pi (Example.kinkPlane_zero_eq_pi 0 0)
    (Example.not_sameParam_zero_pi 0 0)).1 (Example.kinkPlane_isOver_zero 0)
  norm_num at e

end HeightLiftSanity

end Published3
