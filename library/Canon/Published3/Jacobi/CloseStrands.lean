import Canon.Jacobi.Stack

/-!
# The closure of strands to circles

A braid or a string link closes to a link with one component for every cycle of its permutation. On
Jacobi diagrams this joins the strands of a cycle end to end into one oriented circle.

## Main definitions

* `Published3.closeStrands k c`: the closure of the strands, those of each circle in the order of a
  list.
-/

namespace Published3

open Jacobi

variable {S T : Type}

/-- Lists that contain every strand once join the strands to circles. -/
theorem isJoining_circles {c : T → List S} (hc : IsCutting c) :
    IsJoining (fun _ : S => SiteKind.interval) (fun _ : T => SiteKind.circle) c :=
  ⟨hc, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inr rfl⟩⟩

/-- The **closure of strands to circles**, as a linear map from the Jacobi diagrams on the oriented
intervals `s : S` to the Jacobi diagrams on the oriented circles `t : T`. The lists `c t` contain
every interval once: they are the cycles of a permutation of the intervals. The end of each interval
is joined to the start of the next one in its list, and the end of the last interval of a list to
the start of the first. The graph of a diagram stays, and its legs lie on the circle `t` in the
order in which they lie on the first interval of `c t`, then on the second one, and so on.

See more: le-murakami-universal-vk p.23
Convention: the permutation is given by its cycles, each written as a list from any of its elements on; all intervals are oriented along the circles; the coefficients form any commutative ring. -/
noncomputable def closeStrands (k : Type*) [CommRing k] (c : T → List S)
    (hc : IsCutting c ∧ ∀ t, c t ≠ []) :
    TangleSpace k (fun _ : S => SiteKind.interval) →ₗ[k]
      TangleSpace k (fun _ : T => SiteKind.circle) :=
  TangleSpace.join k _ _ c (isJoining_circles hc.1)

end Published3
