import Canon.TangleGeneral.Higher.Proofs.Birth.NormaliseFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.NormaliseStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStage

/-!
# Normalising numbers after a straight move

The frames of a straight move give numbers which normalise its straight members at the end.  The
shifts and sizes by numbers of data, ramped by the values at the vertices, are natural and start at
zero and one.

## Main definitions

* `TangleGeneral.Higher.FrameChoice.endNumbers`: the numbers of the straight members at the end.

## Main results

* `TangleGeneral.Higher.NormalNumbers.numbers_zero`: the zoom by them starts at the identity.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Generation (vertexRamp vertexRamp_comp)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)}

namespace NormalNumbers

variable (N : NormalNumbers S) {L : SimplexCategoryᵒᵖ}

/-- The shifts and sizes at given times depend on the simplices alone. -/
theorem numbers_congr (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L}
    (h : S.toSimplex D = S.toSimplex D') (s : ExtSimplex L.unop.len) :
    N.shift w D s.1 = N.shift w D' s.1 ∧
      normalSize k n (N.rampRadius w D) s.1 = normalSize k n (N.rampRadius w D') s.1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := N.congr h s
  constructor <;> funext i <;> cases i using Fin.lastCases <;>
    simp [shift, rampRadius, normalShift, normalSize, h₁, h₂, h₃, h₄, h₅]

/-- They commute with maps of vertices. -/
theorem numbers_natural {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (s : ExtSimplex L'.unop.len) :
    N.shift (w ∘ f.unop.toOrderHom) (S.comap f D) s.1 =
        N.shift w D (ExtSimplex.map f.unop.toOrderHom s).1 ∧
      normalSize k n (N.rampRadius (w ∘ f.unop.toOrderHom) (S.comap f D)) s.1 =
        normalSize k n (N.rampRadius w D) (ExtSimplex.map f.unop.toOrderHom s).1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := N.natural f D s
  have hw : vertexRamp (w ∘ f.unop.toOrderHom) s.1 =
      vertexRamp w (ExtSimplex.map f.unop.toOrderHom s).1 := vertexRamp_comp w _ s.1
  constructor <;> funext i <;> cases i using Fin.lastCases <;>
    simp [shift, rampRadius, normalShift, normalSize, h₁, h₂, h₃, h₄, h₅, hw]

/-- **They start at zero and one.** -/
theorem numbers_zero (D : S.Data L) (s : ExtSimplex L.unop.len) :
    N.shift (fun _ ↦ 0) D s.1 = 0 ∧ normalSize k n (N.rampRadius (fun _ ↦ 0) D) s.1 = 1 :=
  normal_of_standard (c := fun u ↦ vertexRamp (fun _ ↦ 0) u • N.centre D u) (e := N.speed D)
    (x₀ := fun u ↦ vertexRamp (fun _ ↦ 0) u * N.inflection D u)
    (e₀ := fun u ↦ vertexRamp (fun _ ↦ 0) u * N.value D u) (r := N.rampRadius (fun _ ↦ 0) D)
    (w := s.1) (by simp) (by simp) (by simp) (by simp [rampRadius])

end NormalNumbers

namespace FrameChoice

variable {i : ℕ} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} (C : FrameChoice S ax R)
  (hne : ∀ {L} (D : S.Data L) u,
    (C.frame D).lift u (dualRow ((C.frame D).rows u) (Fin.last i)) ax ≠ 0)
  (hneg : ∀ {L} (D : S.Data L) u, (C.frame D).endSlope u < 0)

/-- **The numbers of the straight members at the end**: the line of the axis with the cubic. -/
def endNumbers : NormalNumbers S where
  centre D := (C.frame D).endBase ax
  speed D := (C.frame D).endSpeed ax
  inflection D := (C.frame D).endInflection
  value D := (C.frame D).endValue
  radius D u := inflectionRadius ((C.frame D).endSlope u)
  smooth D := (C.isStraightFrame D).contDiff_endNumbers (hne D) (hneg D)
  radius_pos D u := inflectionRadius_pos (hneg D u)
  congr {L D D'} h s := by
    have e := ((C.congr h).2.2 s).2
    exact ⟨congrArg (fun G ↦ G.endBase ax 0) e, congrArg (fun G ↦ G.endSpeed ax 0) e,
      congrArg (fun G ↦ G.endInflection 0) e, congrArg (fun G ↦ G.endValue 0) e,
      congrArg (fun G ↦ inflectionRadius (G.endSlope 0)) e⟩
  natural {L L'} f D s := by
    have e := ((C.natural f D).2.2 s).2
    exact ⟨congrArg (fun G ↦ G.endBase ax 0) e, congrArg (fun G ↦ G.endSpeed ax 0) e,
      congrArg (fun G ↦ G.endInflection 0) e, congrArg (fun G ↦ G.endValue 0) e,
      congrArg (fun G ↦ inflectionRadius (G.endSlope 0)) e⟩

end FrameChoice

end TangleGeneral.Higher
