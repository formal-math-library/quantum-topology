/-
Planar star algebras and C*-planar algebras, after V. F. R. Jones, Planar algebras I, section 1.
-/
import Canon.PlanarAlgebra.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# C*-planar algebras

An involution on the labels gives an involution on tangles: reflect the tangle in a horizontal
line and replace every label by its adjoint.  A presentation over the real or complex numbers
is a C*-planar algebra when it is a finite-dimensional, non-degenerate planar algebra, the
presenting map respects the involutions, and the partition function is positive.

## Main definitions

* `PlanarAlgebraB.TangleB.star`: the reflected tangle with adjoint labels.
* `PlanarAlgebraB.Presentation.IsCStar`: C*-planar algebras.
-/

universe u v w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

section Star

variable [∀ k, Star (L k)]

/-- The slice reflected in a horizontal line: a cup becomes a cap and conversely, and a box
gets the adjoint label. -/
def Slice.star : Slice L → Slice L
  | (i, Sum.inl c) => (i, Sum.inl (!c))
  | (i, Sum.inr x) => (i, Sum.inr ⟨x.1, Star.star x.2⟩)

/-- The list of slices reflected in a horizontal line, with adjoint labels. -/
def starWord (w : List (Slice L)) : List (Slice L) :=
  (w.map Slice.star).reverse

theorem Slice.pos_star (g : Slice L) : g.star.pos = g.pos := by
  rcases g with ⟨i, c | x⟩ <;> rfl

theorem Slice.top_star (g : Slice L) : g.star.top = g.bot := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> rfl

theorem Slice.bot_star (g : Slice L) : g.star.bot = g.top := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> rfl

theorem starWord_cons (g : Slice L) (w : List (Slice L)) :
    starWord (g :: w) = starWord w ++ [g.star] := by
  simp [starWord]

theorem starWord_append (w w' : List (Slice L)) :
    starWord (w ++ w') = starWord w' ++ starWord w := by
  simp [starWord]

theorem Slice.Fits.star {s : Bool} {a : ℕ} {g : Slice L} (h : g.Fits s a) :
    g.star.Fits s (a - g.top + g.bot) := by
  rcases g with ⟨i, (_ | _) | x⟩
  · have h' : i + 2 ≤ a := h
    show i ≤ a - 2 + 0
    omega
  · have h' : i ≤ a := h
    show i + 2 ≤ a - 0 + 2
    omega
  · have h' : i + x.1 ≤ a ∧ shade s i = false := h
    show i + x.1 ≤ a - x.1 + x.1 ∧ shade s i = false
    exact ⟨by omega, h'.2⟩

theorem Valid.star {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) :
    Valid s b (starWord w) a := by
  induction w generalizing a with
  | nil =>
    have h' : a = b := h
    subst h'
    rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    rw [starWord_cons]
    refine (ih hw).append ⟨hg.star, ?_⟩
    have htop := hg.pos_add_top_le
    show a - g.top + g.bot - g.star.top + g.star.bot = a
    rw [Slice.top_star, Slice.bot_star]
    omega

theorem starWord_map_cap (f : ℕ → ℕ) (l : List ℕ) :
    starWord (l.map fun t => (Slice.cap (f t) : Slice L)) = l.reverse.map fun t => Slice.cup (f t) := by
  simp [starWord, Function.comp_def, Slice.star, Slice.cap, Slice.cup, List.map_reverse]

theorem starWord_map_cup (f : ℕ → ℕ) (l : List ℕ) :
    starWord (l.map fun t => (Slice.cup (f t) : Slice L)) = l.reverse.map fun t => Slice.cap (f t) := by
  simp [starWord, Function.comp_def, Slice.star, Slice.cap, Slice.cup, List.map_reverse]

/-- Reflection turns an isotopy move into an isotopy move, possibly read backwards. -/
theorem Step.star {w w' : List (Slice L)} (h : Step (fun _ => True) w w') :
    Step (fun _ => True) (starWord w) (starWord w') ∨
      Step (fun _ => True) (starWord w') (starWord w) := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  simp only [starWord_append, ← List.append_assoc]
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, x, -, rfl, rfl | rfl⟩
  · exact Or.inl ⟨starWord v, starWord u, _, _, rfl, rfl, Or.inl ⟨⟨i, Or.inr rfl⟩, rfl⟩⟩
  · exact Or.inl ⟨starWord v, starWord u, _, _, rfl, rfl, Or.inl ⟨⟨i, Or.inl rfl⟩, rfl⟩⟩
  · refine Or.inr ⟨starWord v, starWord u, _, _, rfl, rfl,
      Or.inr (Or.inl ⟨g.star, (Slice.star (0, t)).2, d, ?_, ?_⟩)⟩
    · rw [Slice.pos_star, Slice.bot_star]
      rcases t with c | y <;> rfl
    · rw [Slice.pos_star, Slice.top_star]
      rcases t with c | y <;> rfl
  · refine Or.inl ⟨starWord v, starWord u, _, _, rfl, rfl,
      Or.inr (Or.inr ⟨i, k, Star.star x, trivial, rfl, Or.inr ?_⟩)⟩
    rw [starWord_append, starWord_cons, starWord_map_cap, starWord_map_cup, List.reverse_reverse]
    simp [Slice.star, Slice.box]
  · refine Or.inl ⟨starWord v, starWord u, _, _, rfl, rfl,
      Or.inr (Or.inr ⟨i, k, Star.star x, trivial, rfl, Or.inl ?_⟩)⟩
    rw [starWord_append, starWord_cons, starWord_map_cap, starWord_map_cup, List.reverse_reverse]
    simp [Slice.star, Slice.box]

/-- The adjoint of a tangle: the tangle reflected in a horizontal line, every label being
replaced by its adjoint. -/
def TangleB.star {s : Bool} {a b : ℕ} : TangleB L s a b → TangleB L s b a :=
  Quot.lift (fun w => TangleB.ofWord (starWord w.1) w.2.star) fun w w' h =>
    h.star.elim (fun h' => Quot.sound h') fun h' =>
      (TangleB.ofWord_eq_of_step w'.2.star w.2.star h').symm

end Star

section CStar

variable {𝕜 : Type w} [RCLike 𝕜] {P : ℕ → Type v} [∀ k, InvolutiveStar (L k)]
  [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)]
  {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

/-- The adjoint of a formal combination of tangles: the coefficients are conjugated and the
tangles replaced by their adjoints. -/
noncomputable def TangleB.starCombination {s : Bool} {a b : ℕ}
    (x : MonoidAlgebra 𝕜 (TangleB L s a b)) : MonoidAlgebra 𝕜 (TangleB L s b a) :=
  MonoidAlgebra.mapDomain TangleB.star (MonoidAlgebra.map (starRingEnd 𝕜 : 𝕜 →+ 𝕜) x)

/-- A presentation over the real or complex numbers, of star algebras with conjugate linear
adjoints on labels with an involution, is a C*-planar algebra when it is a planar algebra, every
level is finite-dimensional, it is non-degenerate, the presenting map is a homomorphism of star
algebras, taking the adjoint of a combination of tangles to the adjoint of its image, and the
partition function is positive: the closure around the left of the adjoint of a combination of
tangles times that combination has a non-negative real value.

See more: jones-planar-algebras-i p.27 ; jones-planar-algebras-i p.25 ; jones-planar-algebras-i p.23 -/
def Presentation.IsCStar [∀ k, StarModule 𝕜 (P k)] (Φ : Presentation 𝕜 L P incl) : Prop :=
  Φ.IsPlanar ∧ (∀ k, Module.Finite 𝕜 (P k)) ∧ Φ.IsNondegenerate ∧
    (∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
      Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y)) ∧
    ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)), ∃ r : ℝ, 0 ≤ r ∧
      Φ.partitionFunction (shade false k)
        (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) = (r : 𝕜)

end CStar

end PlanarAlgebraB
