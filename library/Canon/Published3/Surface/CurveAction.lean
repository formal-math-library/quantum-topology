/-
The action of the homeomorphisms of a punctured surface on its simple closed curves.
-/
import Canon.Lemmas.Surface.Curve
import Canon.Surface.MappingClassGroup

/-!
# The action of homeomorphisms on simple closed curves

Let `S` be a surface with a set `P` of punctures, given as marked points of `S`.  A homeomorphism
of `S` that maps `P` onto itself sends every simple closed curve of the punctured surface `S ∖ P`
to a simple closed curve of `S ∖ P`.  The diffeomorphisms of `S` that preserve the punctures,
`Surface.diffeoGroup`, are among these homeomorphisms.

## Main definitions

* `Published3.PuncturedCurve P`: the simple closed curves of the punctured surface `S ∖ P`.
* `Published3.curveAction P`: the action on them of the homeomorphisms that preserve `P`.
-/

namespace Published3

variable {S : Type*} [TopologicalSpace S]

/-- The simple closed curves of the surface `S` with the punctures `P`: the subsets of `S` that
are simple closed curves and contain no puncture. -/
abbrev PuncturedCurve (P : Set S) : Type _ :=
  {C : Set S // Surface.IsSimpleClosedCurve C ∧ Disjoint C P}

/-- The **action of homeomorphisms on simple closed curves**.  A self-homeomorphism `f` of the
surface `S` that maps the set `P` of punctures onto itself, in particular a diffeomorphism
preserving the punctures, sends a simple closed curve `C` of the punctured surface `S ∖ P` to its
image `f(C)`, which is again a simple closed curve of `S ∖ P`.  This is an action of the group of
these homeomorphisms: it is given as a homomorphism to the permutations of the set of simple
closed curves.

See more: standard textbooks
Convention: curves are subsets, unoriented and unparametrised, and need not be essential; no isotopy classes are taken; punctures are marked points, which may be permuted; all homeomorphisms preserving them act, the diffeomorphisms among them, and `S` may be any space. -/
def curveAction (P : Set S) : Homeomorph.preserving P →* Equiv.Perm (PuncturedCurve P) :=
  MonoidHom.toHomPerm
    { toFun := fun f C => ⟨(f : S ≃ₜ S) '' C.1, C.2.1.image (f : S ≃ₜ S).isEmbedding,
        ((Set.disjoint_image_iff (f : S ≃ₜ S).injective).2 C.2.2).mono_right (Eq.ge f.2)⟩
      map_one' := funext fun C => Subtype.ext (Set.image_id C.1)
      map_mul' := fun f g => funext fun C =>
        Subtype.ext (Set.image_comp (f : S ≃ₜ S) (g : S ≃ₜ S) C.1) }

end Published3
