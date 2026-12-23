import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.StateSurface
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The cube of disoriented smoothings

The states of an oriented diagram form a cube whose edges are saddles. Each saddle adds or removes
the two marks of the changed crossing and joins them by a seam; the other marks stand on vertical
seams. Homological height is the number of `1`-smoothings less that of negative crossings.
-/

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology Sum

variable {D D' : LinkDiagram} (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
  (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))

/-- The seams of a surface along a bijection of crossings: vertical over a crossing that both
states resolve in the disoriented way, and from one mark to the other over one that only one of
them does. -/
def crossingMate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B' :=
  Sum.elim
    (fun m => if h : IsDisorientedAt D' B' (e m.1.1) then inr (⟨e m.1.1, h⟩, m.2)
      else inl (m.1, !m.2))
    fun m => if h : IsDisorientedAt D B (e.symm m.1.1) then inl (⟨e.symm m.1.1, h⟩, m.2)
      else inr (m.1, !m.2)

/-- The seams along a bijection of crossings pair entries with exits. -/
theorem isSeamPairing_crossingMate :
    IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B')
      (crossingMate e B B') := by
  have hl : ∀ m, crossingMate e B B' (inl m) = if h : IsDisorientedAt D' B' (e m.1.1) then
      inr (⟨e m.1.1, h⟩, m.2) else inl (m.1, !m.2) := fun _ => rfl
  have hr : ∀ m, crossingMate e B B' (inr m) = if h : IsDisorientedAt D B (e.symm m.1.1) then
      inl (⟨e.symm m.1.1, h⟩, m.2) else inr (m.1, !m.2) := fun _ => rfl
  have inv : ∀ x, crossingMate e B B' (crossingMate e B B' x) = x := by
    rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩)
    · by_cases h : IsDisorientedAt D' B' (e c)
      · rw [hl, dif_pos h, hr, dif_pos (by simpa using hc)]
        simp
      · rw [hl, dif_neg h, hl, dif_neg h]
        simp
    · by_cases h : IsDisorientedAt D B (e.symm c)
      · rw [hr, dif_pos h, hl, dif_pos (by simpa using hc)]
        simp
      · rw [hr, dif_neg h, hr, dif_neg h]
        simp
  refine ⟨inv, ?_⟩
  rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩)
  · show isEntry (disorientedSmoothing D B) (disorientedSmoothing D' B')
      (crossingMate e B B' (inl _)) = _
    rw [hl]
    split <;> simp [isEntry, disorientedSmoothing]
  · show isEntry (disorientedSmoothing D B) (disorientedSmoothing D' B')
      (crossingMate e B B' (inr _)) = _
    rw [hr]
    split <;> simp [isEntry, disorientedSmoothing]

/-- The links of the cylinder between a diagram and itself: each point with itself. -/
def samePoint (D : LinkDiagram) : EndPoint D D → EndPoint D D → Prop :=
  fun p q => ∃ x, p = inl x ∧ q = inr x

/-- The quantum shift of the summand of a state: `1` and `2` for the smoothings `0` and `1` of a
positive crossing, `-2` and `-1` for those of a negative one.

-/
def stateShift (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) : ℤ :=
  ∑ c, ((if D.isPositive c = true then 1 else -2) + if c ∈ B then 1 else 0)

/-- The number of pairs of a crossing changed from `B` to `B'` and a later crossing that `B`
resolves in the disoriented way. -/
def laterDisoriented (D : LinkDiagram) (B B' : Finset (Fin D.numCrossings)) : ℕ :=
  ∑ c ∈ B' \ B, (Finset.univ.filter fun x => c < x ∧ IsDisorientedAt D B x).card

/-- The sign of an edge from `B` to `B'`: `-1` to the number of later disoriented crossings. -/
def edgeSign (D : LinkDiagram) (B B' : Finset (Fin D.numCrossings)) : ℤ :=
  (-1) ^ laterDisoriented D B B'

/-- The states are the ends of an edge of the cube: the second has one more `1`-smoothing. -/
abbrev IsEdge (B B' : Finset (Fin D.numCrossings)) : Prop :=
  B ⊆ B' ∧ B'.card = B.card + 1

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The morphisms between the smoothings of two diagrams at two states. -/
abbrev StateHom (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) : Type _ :=
  (⟨disorientedSmoothing D B, stateShift D B⟩ : UndottedDisorientedCob R ω) ⟶
    ⟨disorientedSmoothing D' B', stateShift D' B'⟩

variable {B B'} in
/-- The morphism of a surface with given seams and joined points between two states. -/
noncomputable def stateHom
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (join : EndPoint D D' → EndPoint D D' → Prop) : StateHom R ω B B' :=
  UndottedDisorientedCob.ofSurface (stateSurface h join) (DisorientedSurface.isUndotted_ofLinks h _)

variable {R}

/-- The entry of the differential: between states that differ in one crossing the saddle there,
with the sign `-1` to the number of later crossings resolved in the disoriented way.



-/
noncomputable def edgeMap (D : LinkDiagram) (B B' : Finset (Fin D.numCrossings)) :
    StateHom R ω B B' :=
  if IsEdge B B' then
    (edgeSign D B B' : R) •
      stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) B B') (samePoint D)
  else 0

/-- The states of a height: the number of `1`-smoothings less that of negative crossings. -/
abbrev StateLayer (D : LinkDiagram) (r : ℤ) : Type :=
  {B : Finset (Fin D.numCrossings) // (B.card : ℤ) - D.numNegative = r}

variable (R)

/-- The formal direct sum of the disoriented smoothings of a height, each with the shift of its
state. -/
noncomputable def bracketObj (D : LinkDiagram) (r : ℤ) : Mat_ (UndottedDisorientedCob R ω) where
  ι := StateLayer D r
  X B := ⟨disorientedSmoothing D B.1, stateShift D B.1⟩

/-- The differential: the matrix of the signed saddles. -/
noncomputable def bracketHom (D : LinkDiagram) (r : ℤ) :
    bracketObj R ω D r ⟶ bracketObj R ω D (r + 1) :=
  fun B B' => edgeMap ω D B.1 B'.1

/-- Two successive differentials of the cube compose to zero, as they do for every diagram code
(`Canon.ClarkMorrisonWalker.isSquareZero`). -/
def IsSquareZero (D : LinkDiagram) : Prop :=
  ∀ r, bracketHom R ω D r ≫ bracketHom R ω D (r + 1) = 0

/-- The unit `i` of the Gaussian integers, a primitive fourth root of unity.

-/
def gaussianUnitI : GaussianIntˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩

end Canon.ClarkMorrisonWalker
