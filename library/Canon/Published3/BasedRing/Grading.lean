/-
Gradings of based rings by groups.
-/
import Canon.RingTheory.ZPlusRing.Grading

/-!
# Gradings of based rings

A grading of a based ring by a group `G` gives every basis element a degree in `G`, in such a
way that degrees multiply along products.  The structure `BasedRing.Grading` carries the degree
function; here the property of being such a degree function has a name of its own, and so has
faithfulness.

* `Published3.IsGrading R deg`: the map `deg` gives the degrees of a grading of `R`.
* `Published3.IsFaithfulGrading R deg`: moreover every element of `G` is a degree.
-/

namespace Published3

variable {ι A : Type*} [Ring A] {G : Type*} [Group G]

/-- The map `deg` from the index set of the basis of a based ring `R` to a group `G` is a
**grading** of `R` by `G`: every basis element `b k` that occurs in a product `b i * b j` has the
degree `deg k = deg i * deg j`.  The components are the sets of the basis elements of one degree;
they partition the basis, and some of them may be empty.

Convention: the partition of the basis is given by the function that sends a basis element to the index of its part; the identity of the ring need not be a basis element.

See more: egno-tensor-categories p.75 -/
def IsGrading (R : BasedRing ι A) (deg : ι → G) : Prop :=
  ∃ gr : R.Grading G, gr.deg = deg

/-- A grading of a based ring by a group is **faithful** when none of its components is empty:
every element of the group is the degree of a basis element.

See more: egno-tensor-categories p.75 -/
def IsFaithfulGrading (R : BasedRing ι A) (deg : ι → G) : Prop :=
  IsGrading R deg ∧ Function.Surjective deg

end Published3
