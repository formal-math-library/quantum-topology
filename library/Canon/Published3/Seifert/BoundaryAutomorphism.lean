/-
Automorphisms of the fundamental group of a surface with boundary that preserve the boundary.
-/
import Canon.Published3.Seifert.Orbifold

/-!
# Automorphisms that preserve the boundary

The fundamental group of a surface with boundary is free.  By the theorem of Dehn, Nielsen and Baer
for such surfaces, an automorphism of it is induced by a homeomorphism exactly if it permutes the
loops round the holes, up to conjugation and direction.

## Main definitions

* `Published3.Seifert.boundaryWord`: the loops round the holes.
* `Published3.Seifert.PreservesBoundary`: the condition on an automorphism.
-/

namespace Published3.Seifert

open FreeGroup (of)

variable {o : Bool} {g m : ℕ}

/-- The loops round the holes of a surface of genus `g` with `m + 1` holes.  Its fundamental group
is free on the generators of a closed surface with `m` cone points: the loops round the first `m`
holes are the generators `a_i`, and the loop round the last hole is the inverse of the long word
`a₁ ⋯ a_m [u₁, v₁] ⋯ [u_g, v_g]`, or `a₁ ⋯ a_m v₁² ⋯ v_g²`.

See more: wang-dehn-nielsen-baer p.3
Convention: the last hole is `none`; the surface is given by its orientability and its genus. -/
def boundaryWord : Option (Fin m) → FreeGroup (Generator g m o)
  | some i => of (.a i)
  | none => (orbifoldWord g m o)⁻¹

/-- The automorphism `Θ` of the fundamental group of a surface with `m + 1` holes **preserves the
boundary**, with the permutation `π` of the holes and the direction `ε = ±1`: it sends the loop
`s_i` round every hole to `l s_{π i} ^ (ε w(l)) l⁻¹`, for some element `l` of the group.  Here `w`
is the orientation character, which is `-1` at the cores of the crosscaps.

See more: wang-dehn-nielsen-baer p.3
Convention: wider: the surface need not be orientable; if it is, `w` is trivial. -/
def PreservesBoundary (Θ : FreeGroup (Generator g m o) ≃* FreeGroup (Generator g m o))
    (π : Equiv.Perm (Option (Fin m))) (ε : ℤˣ) : Prop :=
  ∀ i, ∃ l, Θ (boundaryWord i) =
    l * boundaryWord (π i) ^ ((ε * FreeGroup.lift Generator.sign l : ℤˣ) : ℤ) * l⁻¹

end Published3.Seifert
