/-
The inverse of the symmetrization map, from closed to open Jacobi diagrams.
-/
import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.Wheeling.Bijective

/-!
# From closed to open Jacobi diagrams

The symmetrization map places the legs of an open Jacobi diagram on the Wilson loop, an oriented
circle, in all possible orders and takes the average.  It is a linear isomorphism from the space
`B` of open diagrams to the space `C` of closed diagrams, the analogue of the theorem of Poincaré,
Birkhoff and Witt; its inverse is the map `τ` from closed to open diagrams.

## Main definitions

* `Published3.Jacobi.closedToOpen k`: the isomorphism `τ` from `C` to `B`.
-/

noncomputable section

namespace Published3.Jacobi

open _root_.Jacobi

/-- The linear isomorphism `τ : C → B` from the space of closed Jacobi diagrams, whose legs lie on
the Wilson loop, to the space of open Jacobi diagrams, whose legs are free, over a field `k` of
characteristic zero: the inverse of the symmetrization map `χ : B → C`, which sends an open diagram
with `n` legs to the average of the closed diagrams obtained by placing its legs on the Wilson loop
in the `n!` possible orders.

See more: cdm-vassiliev-book p.147
See more: bar-natan-vassiliev-invariants p.29
Convention: the map `χ` is the average over the `n!` orders, as in Chmutov, Duzhin and Mostovoy; Bar-Natan takes the sum. Every component of a diagram has a leg. -/
def closedToOpen (k : Type*) [Field k] [CharZero k] : ClosedSpace k ≃ₗ[k] OpenSpace k :=
  (LinearEquiv.ofBijective
    (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk) (fun _ : Unit => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) fun _ ht => absurd rfl ht)
    (symmetrizationAt_bijective_of_circle ⟨Or.inl rfl, rfl⟩ _ fun _ ht => absurd rfl ht)).symm

end Published3.Jacobi

end
