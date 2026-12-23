import Canon.Lemmas.TensorCat.SVec
import Canon.Published2.SimpleSuperSpace

/-!
# Tests for the simple super vector spaces
-/

namespace Published2.SimpleSuperSpaceTests

open CategoryTheory MonoidalCategory SimpleSuperSpace TensorCat

/-- The lines are simple. -/
theorem simple_line (p : Bool) : Simple (line p) := by
  cases p
  · exact SVec.simple_unit
  · exact SVec.simple_fermion

/-- **Every simple super vector space is isomorphic to exactly one of the two lines.** -/
theorem existsUnique_iso_line (X : SVec.1) [Simple X] : ∃! p, Nonempty (X ≅ line p) := by
  have h : ∀ p q, Nonempty (X ≅ line p) → Nonempty (X ≅ line q) → p = q := by
    rintro (_ | _) (_ | _) ⟨e⟩ ⟨e'⟩
    · rfl
    · exact (SVec.not_nonempty_fermion_iso_unit ⟨e'.symm ≪≫ e⟩).elim
    · exact (SVec.not_nonempty_fermion_iso_unit ⟨e.symm ≪≫ e'⟩).elim
    · rfl
  rcases SVec.nonempty_iso_unit_or_fermion_of_simple X with e | e
  · exact ⟨false, e, fun q hq => h q false hq e⟩
  · exact ⟨true, e, fun q hq => h q true hq e⟩

/-- **The parities add** in a tensor product of lines. -/
theorem nonempty_line_tensor_line_iso (p q : Bool) :
    Nonempty (line p ⊗ line q ≅ line (xor p q)) := by
  cases p
  · rw [Bool.false_xor]
    exact ⟨λ_ (line q)⟩
  · cases q
    · exact ⟨ρ_ _⟩
    · exact SVec.nonempty_fermion_tensor_fermion_iso_unit

/-- The parity involution is `-1` on the line of `true` and `1` on the other. -/
theorem parity_line (p : Bool) :
    SVec.parity (line p) = (if p then -1 else 1 : ℂ) • 𝟙 (line p) := by
  cases p
  · exact SVec.parity_unit.trans (one_smul ℂ _).symm
  · exact SVec.parity_fermion.trans (neg_one_smul ℂ _).symm

/-- The exchange of the factors of the square of a line is `-1` for the odd line alone. -/
theorem braiding_line (p : Bool) :
    (β_ (line p) (line p)).hom = (if p then -1 else 1 : ℂ) • 𝟙 (line p ⊗ line p) := by
  cases p
  · refine Eq.trans ?_ (one_smul ℂ _).symm
    rw [line, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  · exact SVec.braiding_fermion_fermion.trans (neg_one_smul ℂ _).symm

end Published2.SimpleSuperSpaceTests
