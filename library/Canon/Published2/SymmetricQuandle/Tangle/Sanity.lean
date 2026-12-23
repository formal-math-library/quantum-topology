/-
Tests for colourings of tangle diagrams by symmetric quandles.
-/
import Canon.Diagram.RationalTangle
import Canon.Lemmas.Links2.SymmetricQuandle.ConnectedCode
import Canon.Published2.InvolutionColouring.Class
import Canon.Published2.SymmetricQuandle.Tangle
import Canon.Skein.Quandle.Basic

/-!
# Tests for colourings of tangle diagrams

* Without end points the colourings are those of link diagrams, and so are those of the regions.
* Two vertical strands are coloured by any two elements, and the regions on their left, between them
  and on their right are coloured accordingly.
* A crossing of two arcs, coloured by involutions or by integers.
-/

namespace Published2.SymmetricQuandle.TangleSanity

open Quandles Diagram TangleB.PD

variable {X : Type*} [Quandle X] {ρ : GoodInvolution X}

/-! ### Link diagrams -/

/-- The colourings of a diagram without end points are those of the link diagram. -/
theorem exists_equiv_link (D : Diagram.PD) (ρ : GoodInvolution X) :
    ∃ e : TangleColouring (ofLinkCode D) ρ ≃ Colouring D ρ,
      ∀ C, (∀ d, (e C).dart d = C.dart (Sum.inl d)) ∧ ∀ i, (e C).loop i = C.loop i := by
  have hov : ∀ d : D.Dart, (ofLinkCode D).isOver d = D.isOver d :=
    fun d => (D.isOver_eq d.1 d.2).symm
  refine ⟨{ toFun := fun C => ⟨fun d => C.dart (Sum.inl d), C.loop,
              fun d => C.dart_edge (Sum.inl d), fun d hd => C.dart_over d ((hov d).trans hd),
              fun d hd => C.dart_under d ((hov d).trans hd)⟩
            invFun := fun C => ⟨Sum.elim C.dart isEmptyElim, C.loop, ?_,
              fun d hd => C.dart_over d ((hov d).symm.trans hd),
              fun d hd => C.dart_under d ((hov d).symm.trans hd)⟩
            left_inv := fun C => TangleColouring.ext (funext ?_) rfl
            right_inv := fun C => rfl }, fun C => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · rintro (d | p)
    exacts [C.dart_edge d, isEmptyElim p]
  · rintro (d | p)
    exacts [rfl, isEmptyElim p]

/-- A diagram without end points is connected exactly when the link diagram is. -/
theorem numPieces_add_loops_iff (D : Diagram.PD) :
    numPieces (ofLinkCode D).edge + (ofLinkCode D).loops = 1 ↔ D.IsConnected :=
  numPieces_ofLinkCode_iff D

/-- The colourings of the regions of a diagram without end points are those of the link diagram. -/
theorem exists_corner_eq_iff (D : Diagram.PD) (hD : D.IsConnected) {Y : Type*} (A : SetAction ρ Y)
    (C : TangleColouring (ofLinkCode D) ρ) (C' : Colouring D ρ)
    (hC : ∀ d, C'.dart d = C.dart (Sum.inl d)) (r : D.Dart → Y) :
    (∃ R : TangleRegionColouring ((numPieces_add_loops_iff D).2 hD) C A,
        ∀ d, R.corner (Sum.inl d) = r d) ↔
      ∃ R : RegionColouring hD C' A, R.corner = r := by
  have hrot : ∀ d : D.Dart, rotPerm D.numCrossings 0 0 (Sum.inl d) = Sum.inl (D.rot d) := by
    rintro ⟨c, i⟩
    exact congrArg (fun j => Sum.inl (c, j)) (finRotate_apply (n := 4) i)
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨⟨r, R.loop, fun d => ?_, fun d => ?_⟩, rfl⟩
    · rw [← hR, ← hR, ← R.corner_next (Sum.inl d)]
      exact congrArg R.corner (hrot _).symm
    · rw [← hR, ← hR, hC]
      exact R.corner_edge (Sum.inl d)
  · rintro ⟨R, rfl⟩
    refine ⟨⟨Sum.elim R.corner isEmptyElim, R.loop, ?_, ?_⟩, fun _ => rfl⟩
    · rintro (d | p)
      · exact (congrArg _ (hrot _)).trans (R.corner_next d)
      · exact isEmptyElim p
    · rintro (d | p)
      · exact (R.corner_edge d).trans (by rw [hC]; rfl)
      · exact isEmptyElim p

/-! ### Small tangles -/

/-- Two vertical strands have any two colours. -/
theorem exists_equiv_inftyTangle (ρ : GoodInvolution X) :
    ∃ e : TangleColouring inftyTangle ρ ≃ X × X, ∀ C, e C =
      (C.dart (Sum.inr endSW), C.dart (Sum.inr endSE)) := by
  refine ⟨{ toFun := fun C => (C.dart (Sum.inr endSW), C.dart (Sum.inr endSE))
            invFun := fun p =>
              ⟨Sum.elim (fun x => x.1.elim0) (Sum.elim ![p.1, p.2] ![ρ p.1, ρ p.2]),
                fun i => i.elim0, ?_, fun x => x.1.elim0, fun x => x.1.elim0⟩
            left_inv := fun C => TangleColouring.ext (funext ?_) (funext fun i => i.elim0)
            right_inv := fun _ => rfl }, fun _ => rfl⟩
  · rintro (x | i | i)
    · exact x.1.elim0
    · fin_cases i <;> rfl
    · fin_cases i
      exacts [(ρ.involutive _).symm, (ρ.involutive _).symm]
  · rintro (x | i | i)
    · exact x.1.elim0
    · fin_cases i <;> rfl
    · fin_cases i
      exacts [(C.dart_edge (Sum.inr endSW)).symm, (C.dart_edge (Sum.inr endSE)).symm]

/-- If the two directions of an arc have opposite numbers as colours, a vertical strand has opposite
colours at its two ends. -/
theorem dart_endNW : ∀ (ρ : GoodInvolution (Quandle.Trivial ℤ))
    (C : TangleColouring inftyTangle ρ) (x : ℤ), (∀ y : ℤ, ρ y = (-y : ℤ)) →
      C.dart (Sum.inr endSW) = x → C.dart (Sum.inr endNW) = (-x : ℤ) := by
  rintro ρ C _ hρ rfl
  exact (C.dart_edge (Sum.inr endSW)).trans (hρ _)

/-- So does the upper arc of a crossing. -/
theorem dart_endNE : ∀ (ρ : GoodInvolution (Quandle.Trivial ℤ))
    (C : TangleColouring (rationalTangle [1]) ρ) (x : ℤ), (∀ y : ℤ, ρ y = (-y : ℤ)) →
      C.dart (Sum.inr endSW) = x → C.dart (Sum.inr endNE) = (-x : ℤ) := by
  rintro ρ C _ hρ rfl
  let c : (rationalTangle [1]).Crossing := (0 : Fin 1)
  have h1 : C.dart (Sum.inl (c, 1)) = ρ (C.dart (Sum.inr endSW)) := C.dart_edge (Sum.inr endSW)
  have h3 : C.dart (Sum.inr endNE) = ρ (C.dart (Sum.inl (c, 3))) := C.dart_edge (Sum.inl (c, 3))
  rw [h3, show C.dart (Sum.inl (c, 3)) = _ from C.dart_over (c, 1) rfl, ρ.involutive, h1]
  exact hρ _

open InvolutionColouring in
/-- At a crossing coloured by a kei the arc from the end SW to the end NE, which passes over the
other one, has one colour `y`, and the other arc has a colour `x` at the end NW and `x * y` at the
end SE. -/
theorem dart_rationalTangle_one (h : Rack.IsInvolutory X)
    (C : TangleColouring (rationalTangle [1]) (keiInvolution X h)) :
    C.dart (Sum.inr endNE) = C.dart (Sum.inr endSW) ∧
      C.dart (Sum.inr endSE) = C.dart (Sum.inr endSW) ◃ C.dart (Sum.inr endNW) := by
  let c : (rationalTangle [1]).Crossing := (0 : Fin 1)
  have h0 : C.dart (Sum.inl (c, 0)) = C.dart (Sum.inr endNW) := C.dart_edge (Sum.inr endNW)
  have h1 : C.dart (Sum.inl (c, 1)) = C.dart (Sum.inr endSW) := C.dart_edge (Sum.inr endSW)
  have h2 : C.dart (Sum.inl (c, 2)) = C.dart (Sum.inr endSE) := C.dart_edge (Sum.inr endSE)
  have h3 : C.dart (Sum.inl (c, 3)) = C.dart (Sum.inr endNE) := C.dart_edge (Sum.inr endNE)
  rw [← h0, ← h1, ← h2, ← h3]
  exact ⟨C.dart_over (c, 1) rfl, C.dart_under (c, 0) rfl⟩

open InvolutionColouring in
/-- If the same crossing is coloured by integers, with the operation `x * y = 2 y - x`, the colour
at the end SE is twice the colour of the upper arc minus the colour at the end NW. -/
theorem dart_endSE : ∀ (h : Rack.IsInvolutory (Quandle.Dihedral 0))
    (C : TangleColouring (rationalTangle [1]) (keiInvolution (Quandle.Dihedral 0) h)) (x y z : ℤ),
      C.dart (Sum.inr endNW) = x → C.dart (Sum.inr endSW) = y → C.dart (Sum.inr endSE) = z →
        z = 2 * y - x := by
  rintro h C _ _ _ rfl rfl rfl
  exact (dart_rationalTangle_one h C).2

/-- Let an arc coloured by the integer `x` add `x` to the colour of a region.  If two vertical
strands are coloured by `1` in the upward direction, the colours of the regions grow by `1` at each
strand from right to left: the left region is on the right of the left strand directed downwards,
the middle one on the right of this strand directed upwards, and the right one on the right of the
right strand directed upwards. -/
theorem corner_inftyTangle : ∀ (hP : numPieces inftyTangle.edge + inftyTangle.loops = 1)
    (ρ : GoodInvolution (Quandle.Trivial ℤ)) (A : SetAction ρ ℤ) (C : TangleColouring inftyTangle ρ)
    (R : TangleRegionColouring hP C A), (∀ x r : ℤ, A.toPerm x r = r + x) →
      C.dart (Sum.inr endSW) = (1 : ℤ) → C.dart (Sum.inr endSE) = (1 : ℤ) →
        ∀ r : ℤ, R.corner (Sum.inr endSE) = r →
          R.corner (Sum.inr endSW) = r + 1 ∧ R.corner (Sum.inr endNW) = r + 2 := by
  intro _ ρ A C R hA h1 h2 r hr
  have e1 := R.corner_edge (Sum.inr endSE)
  have e2 := R.corner_edge (Sum.inr endSW)
  rw [h2, hA, hr] at e1
  rw [h1, hA] at e2
  have e3 : R.corner (Sum.inr endNE) = R.corner (Sum.inr endSW) := R.corner_next (Sum.inr endSW)
  have e4 : R.corner (Sum.inr endSW) = r + 1 := e3.symm.trans e1
  exact ⟨e4, (e2.trans (congrArg (· + 1) e4)).trans (by ring)⟩

end Published2.SymmetricQuandle.TangleSanity
