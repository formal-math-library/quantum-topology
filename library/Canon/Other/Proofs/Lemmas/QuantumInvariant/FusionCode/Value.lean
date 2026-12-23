import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Side
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarBlocks
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Transport
import Canon.Other.Proofs.QuantumInvariant.StateSum.Contraction
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Invariants

/-!
# The value of a code in a spherical category

Each upper circle gets a colour, each lower circle gives two blocks, one on each side, and their
vectors run over dual bases. The surface cut along the lower circles is planar, so the blocks
contract to a scalar, and the value is the sum of these scalars weighted by the dimensions of
the colours. A colour on an upper circle without crossings also gives the loop it is.

## Main definitions

* `Canon.StringNet.Block.scalarValue`: the scalar that a collection of blocks contracts to;
* `Canon.CrossingCode.colouredTerm`: the contraction at given colours of the segments;
* `Canon.CrossingCode.categoryValue`: the value of a code.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe w v u w' t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable [PivotalCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]

namespace StringNet.Block

variable {κ : Type w'} {F : κ → C} [HasScalarEnd_o k (𝟙_ C)]

open Classical in
/-- The scalar that a collection of blocks contracts to.


the scalar does not depend on the contraction. -/
def scalarValue (S : List (Block F)) : k :=
  if h : ∃ z, Evaluates S z then endScalar k h.choose else 0

end StringNet.Block

namespace CrossingCode

variable {k} {g g' n : ℕ} (c : CrossingCode g g' n) {F : Fin n → C}

omit [PivotalCategory C] [Preadditive C] in
/-- The objects of the ends on the left are those of the reversed word of the right, as the colour
is the same all along each upper circle. -/
theorem endsObject_sideWord_true (hF : ∀ p, F (c.nextUpper p) = F p) (j : Fin g') :
    endsObject F (c.sideWord j true) = endsObject F (TuraevViro.reverseEnds
        (c.sideWord j false)) := by
  have hrev : ∀ L : List (TangleEnd (Fin n)),
      TuraevViro.reverseEnds L = L.reverse.map TangleEnd.flip := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => simp [TuraevViro.reverseEnds, ih]
  have hpred : ∀ p, F (c.nextUpper.symm p) = F p := fun p => by
    rw [← hF (c.nextUpper.symm p), Equiv.apply_symm_apply]
  refine tensorList_congr ?_
  rw [hrev, sideWord, sideWord, cond_true, cond_false, ← List.map_reverse, List.map_map,
    List.map_map, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  cases hp : c.isPositive p <;>
    simp [sideEnd, hp, endObject, TangleEnd.flip, hpred]

/-- The blocks of all sides with given vectors. -/
def sideBlocks (φ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j false))
    (ψ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j true)) : List (StringNet.Block F) :=
  (List.finRange g').flatMap fun j => [⟨c.sideWord j true, ψ j⟩, ⟨c.sideWord j false, φ j⟩]

omit [PivotalCategory C] [Preadditive C] in
/-- The words of these blocks are the side words. -/
theorem map_word_sideBlocks (φ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j false))
    (ψ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j true)) :
    (c.sideBlocks φ ψ).map StringNet.Block.word = c.sideWords := by
  simp [sideBlocks, sideWords, List.map_flatMap]

omit [Preadditive C] in
/-- The blocks of a planar code contract to a scalar, whatever their vectors. -/
theorem IsPlanar.exists_evaluates {c : CrossingCode g g' n} (h : c.IsPlanar)
    (φ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j false))
    (ψ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j true)) :
    ∃ z, StringNet.Block.Evaluates (c.sideBlocks φ ψ) z :=
  StringNet.Block.exists_evaluates _ (by rw [map_word_sideBlocks]; exact h)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

variable (k) in
/-- The pairing of the vectors on the right of a lower circle with those on its left: the two
sides are capped nested. -/
def sidePairing (hF : ∀ p, F (c.nextUpper p) = F p) (j : Fin g') :
    (𝟙_ C ⟶ endsObject F (c.sideWord j false)) →ₗ[k]
      (𝟙_ C ⟶ endsObject F (c.sideWord j true)) →ₗ[k] k :=
  (TuraevViro.statePairing F k (c.sideWord j false)).compl₂
    (Linear.rightComp k (𝟙_ C) (eqToHom (c.endsObject_sideWord_true hF j)))

/-- The pairing of the two sides is non-degenerate. -/
theorem sidePairing_flip_bijective (hF : ∀ p, F (c.nextUpper p) = F p) (j : Fin g') :
    Function.Bijective (c.sidePairing k hF j).flip :=
  (TuraevViro.statePairing_flip_bijective F k _).comp
    ⟨fun f f' h => (cancel_mono (eqToHom (c.endsObject_sideWord_true hF j))).1 h,
      fun f => ⟨f ≫ eqToHom (c.endsObject_sideWord_true hF j).symm, by simp⟩⟩

variable (k) in
/-- The contraction of the blocks of all sides over dual bases at given colours of the segments. -/
def colouredTerm (hF : ∀ p, F (c.nextUpper p) = F p) : k :=
  pairingContraction (c.sidePairing k hF) (c.sidePairing_flip_bijective hF)
    fun φ ψ => StringNet.Block.scalarValue k (c.sideBlocks φ ψ)

omit [Preadditive C] [MonoidalPreadditive C] [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C] in
/-- A crossing and its successor lie on the same upper circle. -/
theorem IsSimple.exists_mem_upper_nextUpper {c : CrossingCode g g' n} (h : c.IsSimple) (p : Fin n) :
    ∃ i, p ∈ c.upper i ∧ c.nextUpper p ∈ c.upper i := by
  obtain ⟨i, hi, -⟩ := h.existsUnique_upper p
  exact ⟨i, hi, h.nextUpper_apply hi ▸ List.formPerm_apply_mem_of_mem hi⟩

variable {ι : Type t}

/-- The upper circle through a crossing of a simple code. -/
def IsSimple.upperCircle {c : CrossingCode g g' n} (h : c.IsSimple) (p : Fin n) : Fin g :=
  (h.existsUnique_upper p).choose

omit [Preadditive C] [MonoidalPreadditive C] [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C] in
/-- The upper circle of a crossing is the one whose list has it. -/
theorem IsSimple.upperCircle_eq_iff {c : CrossingCode g g' n} (h : c.IsSimple) {p : Fin n}
    {i : Fin g} : h.upperCircle p = i ↔ p ∈ c.upper i :=
  ⟨fun e => e ▸ (h.existsUnique_upper p).choose_spec.1,
    fun hp => ((h.existsUnique_upper p).choose_spec.2 i hp).symm⟩

/-- The colour of a segment: that of its upper circle. -/
def IsSimple.segmentColour {c : CrossingCode g g' n} (h : c.IsSimple) (J : ι → C)
    (col : Fin g → ι) (p : Fin n) : C :=
  J (col (h.upperCircle p))

omit [Category.{v} C] [Preadditive C] [MonoidalPreadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C] in
/-- The colour is the same all along each upper circle. -/
theorem IsSimple.segmentColour_nextUpper {c : CrossingCode g g' n} (h : c.IsSimple) (J : ι → C)
    (col : Fin g → ι) (p : Fin n) :
    h.segmentColour J col (c.nextUpper p) = h.segmentColour J col p := by
  obtain ⟨i, hi, hi'⟩ := h.exists_mem_upper_nextUpper p
  rw [segmentColour, segmentColour, h.upperCircle_eq_iff.2 hi, h.upperCircle_eq_iff.2 hi']

variable (k) [Fintype ι] (J : ι → C)

/-- The weight of a colouring: the dimension of each colour, and for a circle without crossings
also that of its loop. -/
def colourWeight (col : Fin g → ι) : k :=
  ∏ i, qdim k (J (col i)) * (if c.upper i = [] then qdim k (J (col i)) else 1)

open Classical in
/-- The value of a code in a spherical category with the colours `J`: the weighted sum over the
colours of the upper circles of the contractions of the blocks.

-/
def categoryValue : k :=
  if h : c.IsSimple then
    ∑ col : Fin g → ι,
      c.colourWeight k J col * c.colouredTerm k (h.segmentColour_nextUpper J col)
  else 0

/-- The value of a simple code. -/
theorem IsSimple.categoryValue_eq {c : CrossingCode g g' n} (h : c.IsSimple) :
    c.categoryValue k J =
      ∑ col : Fin g → ι,
        c.colourWeight k J col * c.colouredTerm k (h.segmentColour_nextUpper J col) :=
  dif_pos h

end CrossingCode

end Canon
