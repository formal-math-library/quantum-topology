/-
The closure map of the stable pure braid group, after Chmutov–Duzhin–Mostovoy, Introduction to
Vassiliev knot invariants, §12.4.1, with values in the string links, framings forgotten.

Main declaration: `TangleB.FT.stableShortCircuitClosure`.
-/
import Canon.Tangle.ShortCircuit
import Canon.Braid.StablePureBraidGroup
import Canon.Lemmas.Tangle.ShortCircuitClosure

/-!
# The closure map of the stable pure braid group

The short-circuit closures `S_k` of the pure braids on `(2k + 1)m` strands do not change under
the stabilization maps, which add `2m` straight strands after the last strand. They are
therefore one map `S` on the union `P_∞` of these groups, the stable pure braid group: the
string link of an element of `P_∞` is the short-circuit closure of any pure braid that gives it.

## Main definitions

* `TangleB.FT.framedStableShortCircuitClosure m`: the closures with their blackboard framing.
* `TangleB.FT.stableShortCircuitClosure m`: the map `S` from the stable pure braid group for `m`
  components to the string links with `m` components.
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- The closure of an element of the stable pure braid group with its blackboard framing: the
map that the closures `framedShortCircuitClosure` induce on the direct limit, with which the
iterated stabilizations are compatible (`framedShortCircuitClosure_stabilizationLE`). -/
noncomputable def framedStableShortCircuitClosure (m : ℕ) (x : Braid.StablePureBraidGroup m) :
    of (List.replicate m true) ⟶ of (List.replicate m true) :=
  DirectLimit.lift (fun _ _ h => Braid.PureBraidGroup.stabilizationLE m h)
    (framedShortCircuitClosure m)
    (fun _ _ h β => (framedShortCircuitClosure_stabilizationLE m h β).symm) x

/-- The closure of an element of the stable pure braid group is a string link with some framing,
as the closure of every pure braid that gives it is. -/
theorem isStringLinkClass_framedStableShortCircuitClosure (m : ℕ)
    (x : Braid.StablePureBraidGroup m) :
    IsStringLinkClass (framedStableShortCircuitClosure m x) := by
  obtain ⟨k, β, rfl⟩ := Braid.StablePureBraidGroup.exists_of_eq x
  exact isStringLinkClass_framedShortCircuitClosure m k β

/-- The closure map `S` of the stable pure braid group `P_∞` for `m` components: it sends the
element of `P_∞` given by a pure braid `β` on `(2k + 1)m` strands to the short-circuit closure
`S_k β`, the string link with `m` components obtained by closing `β`.

It is well defined: two pure braids that give the same element of `P_∞` become equal after
straight strands have been added to both, and adding straight strands does not change the closed
braid, not even as a framed tangle (`framedStableShortCircuitClosure`).

See more: cdm-vassiliev-book p.366
See more: cdm-vassiliev-book p.367
See more: cdm-vassiliev-book p.367
Convention: a string link is an element of `TangleB.FT.stringLinks m`, as for `TangleB.FT.shortCircuitClosure`; any `m` is allowed, and for `m = 0` the only value is the empty tangle. -/
noncomputable def stableShortCircuitClosure (m : ℕ) (x : Braid.StablePureBraidGroup m) :
    stringLinks m :=
  ⟨unframe (framedStableShortCircuitClosure m x), framedStableShortCircuitClosure m x,
    isStringLinkClass_framedStableShortCircuitClosure m x, rfl⟩

end FT

end TangleB
