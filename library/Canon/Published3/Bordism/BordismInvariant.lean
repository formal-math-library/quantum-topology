/-
The homomorphism given by a bordism invariant.
-/
import Canon.Published3.Bordism.Cobordant

/-!
# Bordism invariants

A bordism invariant of closed oriented manifolds of dimension `d` with values in an abelian group,
which is additive under disjoint union, is a homomorphism from the oriented bordism group `Ω_d`.

## Main definitions

* `Published3.bordismInvariantHom`: the homomorphism of an additive bordism invariant.
-/

namespace Published3

open BordismB

variable {d : ℕ}

/-- The **homomorphism `Ω_d → A` of a bordism invariant** `f` of closed oriented manifolds with
values in the abelian group `A`, which is equal on cobordant manifolds and additive under disjoint
union: it sends the class of `M` to `f M`.

See more: standard notion (the additive bordism invariants are the homomorphisms from the bordism group)
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.239.
See more: Freed, Bordism: Old and New, Lecture 1, introduction
Convention: the invariant of the second source is the signature, whose additivity is understood; here `f` is any invariant with the two properties. -/
def bordismInvariantHom {A : Type*} [AddCommGroup A] (f : ClosedOrientedManifold d → A)
    (hf : ∀ M N, AreCobordant M N → f M = f N) (hsum : ∀ M N, f (M.sum N) = f M + f N) :
    BordismGroup d →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) ((AddSubgroup.closure_le _).2 (by
    rintro x (⟨M, N, h, rfl⟩ | ⟨M, N, rfl⟩)
    · simp [hf M N h]
    · simp [hsum]))

end Published3
