/-
Tests for the identity type DA bimodule of the algebra of a slice.
-/
import Canon.Published2.DABimodule.Identity
import Canon.Lemmas.BorderedKnot.Invariance.Identity

/-!
# Tests for the identity bimodule

* It is a type DA bimodule, adapted to the one-manifold of straight arcs.
* Its operation puts out the element which it takes.
* The tensor product with the identity bimodule gives every type DA bimodule back.
-/

namespace Published2.DABimodule.IdentitySanity

open BorderedKnot SliceAlgebra DAOperations

variable {m k : ℕ} {S : Finset ℕ}

/-- The bimodule of a slice in which nothing happens is the identity bimodule. -/
theorem straight_eq : straight m k S = identityBimodule m k S := by
  unfold straight identityBimodule
  congr 1
  funext s as s'
  rcases as with _ | ⟨a, _ | ⟨b, r⟩⟩
  · rfl
  · exact if_congr Iff.rfl rfl rfl
  · rfl

/-- The identity bimodule is a type DA bimodule. -/
theorem isDABimodule : (identityBimodule m k S).IsDABimodule :=
  straight_eq (m := m) ▸ straight_isDABimodule

/-- The identity bimodule belongs to the one-manifold which joins each point of one line to the same
point of the other. -/
theorem isAdapted : (identityBimodule m k S).IsAdapted Sum.swap :=
  ⟨straight_eq (m := m) ▸ straight_isGradedBy, fun ⟨x⟩ =>
    allowsOccupied_across.2 ⟨rfl, IdemState.le_add_one x⟩⟩

/-- The operation with one input puts the input out. -/
theorem op_singleton (a : PureElement m k S) :
    (identityBimodule m k S).op a.left [a] a.right = basisElem a :=
  if_pos ⟨rfl, rfl⟩

/-- The tensor product with the identity bimodule is the given bimodule, up to the names of the
generators. -/
theorem exists_box_equiv {m' k' : ℕ} {S' : Finset ℕ} {X : DAOperations m k S m' k' S'}
    (hX : X.IsDABimodule) : ∃ e : ((identityBimodule m k S).box X).Gen ≃ X.Gen, ∀ p,
      X.left (e p) = ((identityBimodule m k S).box X).left p ∧
      X.right (e p) = ((identityBimodule m k S).box X).right p ∧
      X.maslov (e p) = ((identityBimodule m k S).box X).maslov p ∧
      X.alexander (e p) = ((identityBimodule m k S).box X).alexander p ∧
      ∀ as q, X.op (e p) as (e q) = ((identityBimodule m k S).box X).op p as q := by
  obtain ⟨e, he⟩ := straight_eq (m := m) ▸ straight_box hX
  exact ⟨e, fun p => ⟨he.left p, he.right p, he.maslov p, he.alexander p, he.op p⟩⟩

end Published2.DABimodule.IdentitySanity
