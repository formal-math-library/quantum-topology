import Canon.PlanarAlgebra.AnnularTL.Diagram
import Mathlib.Data.PNat.Defs
import Mathlib.Algebra.Ring.Parity

/-!
# Shaded annular diagrams

The boundary of a shaded annular diagram is a circle with `2k` marked points, the interval in
front of the point `0` being unshaded, or a circle without marked points next to an unshaded or
to a shaded region. A diagram between two such boundaries is shaded when a checkerboard shading
of its regions agrees with both.

## Main definitions

* `AnnularTL.ShadedObj`: the boundaries `0⁺`, `0⁻` and `[k]` for `1 ≤ k`.
* `AnnularTL.Diagram.IsShaded`: diagrams with a checkerboard shading that agrees with the
  boundaries.
* `AnnularTL.ShadedDiagram`: shaded diagrams between two boundaries.
-/

namespace AnnularTL

/-- The objects of the shaded annular Temperley–Lieb category: `empty false` is `0⁺`, a circle
without marked points next to an unshaded region, `empty true` is `0⁻`, next to a shaded one,
and `marked k` is a circle with `2k` marked points whose distinguished interval is unshaded.

See more: jones-annular-structure-subfactors p.5
See more: jones-planar-algebras-i p.108
Convention: the distinguished interval is the one that ends at the point numbered 0; the sign `+` is given to the unshaded empty boundary, as for the space `P₀⁺` of a planar algebra, so the signs `±` are exchanged with respect to authors who write `+` for shaded regions. -/
inductive ShadedObj : Type
  | empty (shaded : Bool)
  | marked (k : ℕ+)
  deriving DecidableEq

namespace ShadedObj

/-- Half the number of marked points: the weight of the object.

See more: jones-annular-structure-subfactors p.5
See more: jones-planar-algebras-i p.108 -/
def weight : ShadedObj → ℕ
  | empty _ => 0
  | marked k => k

/-- The number of marked points: `2k` on `[k]`, none on `0⁺` and `0⁻`.

See more: jones-annular-structure-subfactors p.5
See more: jones-planar-algebras-i p.108 -/
abbrev size (x : ShadedObj) : ℕ :=
  2 * x.weight

/-- Whether the interval just in front of the lifted point numbered `j` is shaded: the shading
alternates along a circle with marked points, and is constant on a circle without. -/
def gapShade : ShadedObj → ℤ → Bool
  | empty s, _ => s
  | marked _, j => decide (j % 2 ≠ 0)

end ShadedObj

namespace Diagram

variable {n p : ℕ}

/-- No curve with both ends on the inner circle passes over the inner interval in front of the
point numbered `j`. -/
def InnerGapExposed (D : Diagram n p) (j : ℤ) : Prop :=
  ∀ a b, D.arc (Sum.inl a) = Sum.inl b → ¬ (a.pos < j ∧ j ≤ b.pos)

/-- No curve with both ends on the outer circle passes over the outer interval in front of the
point numbered `j`. -/
def OuterGapExposed (D : Diagram n p) (j : ℤ) : Prop :=
  ∀ a b, D.arc (Sum.inr a) = Sum.inr b → ¬ (a.pos < j ∧ j ≤ b.pos)

/-- The regions of a diagram have a checkerboard shading that agrees with the shadings of the two
boundary circles: the regions on the left of each curve joining the circles agree, and, if no
curve joins them, the shading of the region next to the exposed inner intervals differs from that
next to the exposed outer ones exactly when the number of closed curves is odd.

See more: jones-annular-structure-subfactors p.38
See more: jones-planar-algebras-i p.108 -/
def IsShaded (x y : ShadedObj) (D : Diagram x.size y.size) : Prop :=
  (∀ a b, D.arc (Sum.inl a) = Sum.inr b → x.gapShade a.pos = y.gapShade b.pos) ∧
    ((∀ a, (D.arc (Sum.inl a)).isLeft) → ∀ i j, D.InnerGapExposed i → D.OuterGapExposed j →
      (x.gapShade i == y.gapShade j) = decide (D.loops % 2 = 0))

/-- The radial diagram of an object is shaded. -/
theorem isShaded_id (x : ShadedObj) : IsShaded x x (Diagram.id x.size) := by
  refine ⟨fun a b h => ?_, fun h i j _ _ => ?_⟩
  · obtain rfl : a = b := by simpa [Diagram.id] using h
    rfl
  · rcases x with s | k
    · simp [ShadedObj.gapShade, Diagram.id]
    · have := h (0, ⟨0, Nat.mul_pos Nat.two_pos k.pos⟩)
      simp [Diagram.id] at this

/-- The rotation by two marked points is shaded. -/
theorem isShaded_rotation_two (k : ℕ+) :
    IsShaded (.marked k) (.marked k) (Diagram.rotation _ 2) := by
  refine ⟨fun a b h => ?_, fun h => ?_⟩
  · obtain rfl : a.shift 2 = b := by simpa [Diagram.rotation, Diagram.id,
      Diagram.shiftInner, Boundary.shiftInner] using h
    simp [ShadedObj.gapShade, Point.pos_shift, Int.add_emod_right]
  · have := h (0, ⟨0, Nat.mul_pos Nat.two_pos k.pos⟩)
    simp [Diagram.rotation, Diagram.id, Diagram.shiftInner, Boundary.shiftInner] at this

/-- An even number of concentric closed curves joins a boundary without marked points to itself,
an odd number to the one of the other shading. -/
theorem isShaded_concentric (s : Bool) (e : ℕ) :
    IsShaded (.empty s) (.empty (if e % 2 = 0 then s else !s)) (Diagram.concentric e) := by
  refine ⟨fun a => (a.2 : Fin 0).elim0, fun _ i j _ _ => ?_⟩
  by_cases h : e % 2 = 0 <;> cases s <;> simp [ShadedObj.gapShade, Diagram.concentric, h]

end Diagram

/-- A diagram of the shaded annular Temperley–Lieb category from `x` (inner circle) to `y`
(outer circle), up to isotopy fixing both circles. -/
abbrev ShadedDiagram (x y : ShadedObj) : Type :=
  {D : Diagram x.size y.size // D.IsShaded x y}

namespace ShadedDiagram

/-- The rotation `ρ` of the object `[k]` by two marked points: radial curves turned by `2π/k`.

See more: jones-annular-structure-subfactors p.6
See more: jones-planar-algebras-i p.109 -/
def rho (k : ℕ+) : ShadedDiagram (.marked k) (.marked k) :=
  ⟨Diagram.rotation _ 2, Diagram.isShaded_rotation_two k⟩

/-- A single closed curve around the hole, from a boundary without marked points to the one of
the other shading. -/
def singleLoop (s : Bool) : ShadedDiagram (.empty s) (.empty !s) :=
  ⟨Diagram.concentric 1, Diagram.isShaded_concentric s 1⟩

/-- Two concentric closed curves around the hole, from a boundary without marked points to
itself.

See more: standard notion (Jones, The annular structure of subfactors, §2) -/
def doubleLoop (s : Bool) : ShadedDiagram (.empty s) (.empty s) :=
  ⟨Diagram.concentric 2, Diagram.isShaded_concentric s 2⟩

end ShadedDiagram

end AnnularTL
