import Canon.GroupCohomology.AbelianCocycle

/-!
# Abelian cocycles with trivial associator

## Main definition

* `Published2.AbelianCocycle.ofBicharacter b`: the abelian 3-cocycle `(1, b)` of a bicharacter `b`.
-/

namespace Published2.AbelianCocycle

open groupCohomology

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- The **abelian 3-cocycle of a bicharacter** `b` on an abelian group `G`: the pair `(1, b)`, for
which the associator of the category of `G`-graded vector spaces is trivial and the braiding of the
simple objects of degrees `g` and `h` is `b(g, h)`.

See more: egno-tensor-categories p.221 -/
def ofBicharacter (b : G →* G →* A) : mulAbelianCocycles₃ G A :=
  ⟨(1, fun g h => b g h), fun _ _ _ _ => by simp, fun g₁ g₂ g₃ => by simp [mul_comm],
    fun _ _ _ => by simp⟩

end Published2.AbelianCocycle
