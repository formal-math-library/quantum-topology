import Canon.Other.Proofs.QuantumInvariant.StringNet.Space
import Mathlib.Analysis.Complex.Circle

/-!
# String nets on the annulus between two boundary values

A boundary value on the standard circle is a finite set of coloured points. The string nets of the
annulus `S¹ × [0, 1]` between two of them are the morphisms from one to the other. The annulus is
drawn in the plane as `1 ≤ ‖z‖ ≤ 2`, with `S¹ × 1` as the inner and `S¹ × 0` as the outer circle,
which makes the orientation of the product that of the plane.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Canon.StringNet

universe w s v u

variable {S : Type s} [TopologicalSpace S] {C : Type u}

/-- A boundary value given by a finite family of distinct coloured points. -/
def BoundaryValue.ofFintype {α : Type} [Fintype α] (point : α → S) (colour : α → C)
    (h : Function.Injective point) : BoundaryValue S C where
  size := Fintype.card α
  point := point ∘ (Fintype.equivFin α).symm
  colour := colour ∘ (Fintype.equivFin α).symm
  point_injective := h.comp (Fintype.equivFin α).symm.injective

/-- The open annulus `1 < ‖z‖ < 2` of the plane, the inside of `S¹ × [0, 1]`. -/
def annulus : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}

/-- The closed annulus `1 ≤ ‖z‖ ≤ 2`. -/
def closedAnnulus : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

/-- The point of the annulus at height `t` over a point `u` of the circle. -/
def annulusPoint (u : Circle) (t : ℝ) : ℂ := ((2 - t : ℝ) : ℂ) * u

/-- The norm of a point at height at most `2`. -/
theorem norm_annulusPoint (u : Circle) {t : ℝ} (ht : t ≤ 2) : ‖annulusPoint u t‖ = 2 - t := by
  rw [annulusPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]

/-- Points of the circle at one height below `2` are distinct. -/
theorem annulusPoint_injective {t : ℝ} (ht : t < 2) :
    Function.Injective fun u => annulusPoint u t := fun u u' h =>
  Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith : (2 - t : ℝ) ≠ 0)) h)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The boundary value on the two circles of the annulus for morphisms from `V` to `W`: the points
of `V` on `S¹ × 1` with the duals of their objects, the points of `W` on `S¹ × 0` with their
objects, all read towards the points.


-/
def annulusValue (V W : BoundaryValue Circle C) : BoundaryValue ℂ C :=
  .ofFintype (Sum.elim (fun x => annulusPoint (V.point x) 1) fun x => annulusPoint (W.point x) 0)
    (Sum.elim (fun x => (V.colour x)ᘁ) W.colour) (by
      rintro (x | x) (y | y) h
      · exact congrArg Sum.inl (V.point_injective (annulusPoint_injective (by norm_num) h))
      · have := congrArg norm h
        simp only [Sum.elim_inl, Sum.elim_inr, norm_annulusPoint _ (show (1 : ℝ) ≤ 2 by norm_num),
          norm_annulusPoint _ (show (0 : ℝ) ≤ 2 by norm_num)] at this
        norm_num at this
      · have := congrArg norm h
        simp only [Sum.elim_inl, Sum.elim_inr, norm_annulusPoint _ (show (1 : ℝ) ≤ 2 by norm_num),
          norm_annulusPoint _ (show (0 : ℝ) ≤ 2 by norm_num)] at this
        norm_num at this
      · exact congrArg Sum.inr (W.point_injective (annulusPoint_injective (by norm_num) h)))

/-- The place of a boundary point of the annulus: a point of `V` or a point of `W`. -/
def annulusEnd (V W : BoundaryValue Circle C) :
    Fin (annulusValue V W).size ≃ Fin V.size ⊕ Fin W.size :=
  (Fintype.equivFin (Fin V.size ⊕ Fin W.size)).symm

/-- The colours on the two circles of the annulus. -/
@[simp]
theorem annulusValue_colour (V W : BoundaryValue Circle C) (x : Fin V.size ⊕ Fin W.size) :
    (annulusValue V W).colour ((annulusEnd V W).symm x) =
      Sum.elim (fun x => (V.colour x)ᘁ) W.colour x :=
  congrArg (Sum.elim (fun x => (V.colour x)ᘁ) W.colour) ((annulusEnd V W).apply_symm_apply x)

/-- The points on the two circles of the annulus. -/
@[simp]
theorem annulusValue_point (V W : BoundaryValue Circle C) (x : Fin V.size ⊕ Fin W.size) :
    (annulusValue V W).point ((annulusEnd V W).symm x) =
      Sum.elim (fun x => annulusPoint (V.point x) 1) (fun x => annulusPoint (W.point x) 0) x :=
  congrArg (Sum.elim (fun x => annulusPoint (V.point x) 1) fun x => annulusPoint (W.point x) 0)
    ((annulusEnd V W).apply_symm_apply x)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategory C]

/-- The string-net space of the annulus `S¹ × [0, 1]` with the dual of `V` on `S¹ × 1` and `W` on
`S¹ × 0`: the morphisms from `V` to `W` in the category of boundary values.

-/
abbrev AnnulusSpace (V W : BoundaryValue Circle C) : Type _ :=
  Space k SurfaceOrientation.plane annulus (annulusValue V W)

end Canon.StringNet
