/-
Families of curves on a surface: intersection numbers, links and filling.
-/
import Canon.Surface.CurveClass
import Canon.Surface.CurveGraph

/-!
# Families of curves on a surface

Curves are isotopy classes of simple closed curves.  The essential curves that avoid a multicurve
form its link in the curve complex; they are the essential curves of the complementary surface which
are not parallel to its boundary, and two of them lie in the same component of it when a chain of
crossing curves joins them.

## Main definitions

* `Published3.familyIntersection F a`: the intersection number of a curve with a family of curves.
* `Published3.multicurveLink F`: the link of a multicurve in the curve complex.
* `Published3.IsChainedOff F a b`: a chain of crossing curves in the link joins two curves.
* `Published3.FillsComplement F A`: the family `A` fills the complement of the multicurve `F`.
-/

namespace Published3

open Surface

variable {X : Type*} [TopologicalSpace X]

/-- The **intersection number** of the curve `a` with the finite family `F` of curves, for instance
a multicurve or the curves of a marking: the sum of its geometric intersection numbers with the
members of `F`.

See more: standard textbooks
Convention: curves are isotopy classes of simple closed curves; the sum lies in `ℕ∞`. -/
noncomputable def familyIntersection (F : Finset (CurveClass X)) (a : CurveClass X) : ℕ∞ :=
  ∑ b ∈ F, a.intersection b

/-- The **link** of the multicurve `F` in the curve complex: the set of the essential curves that
are not members of `F` and can be made disjoint from each member.

See more: masur-minsky-geometry-complex-curves p.6
Convention: curves are isotopy classes, disjoint when their geometric intersection number is `0`; `F` may be any finite family, and for the empty one the link consists of all essential curves. -/
def multicurveLink (F : Finset (CurveClass X)) : Set (CurveClass X) :=
  {a | (∃ (C : Set X) (hC : IsEssentialCurve C), CurveClass.mk C hC.1 = a) ∧ a ∉ F ∧
    ∀ b ∈ F, a.intersection b = 0}

/-- The curves `a` and `b` avoid the multicurve `F` and are **joined by a chain of crossing curves**
that avoid `F`: curves of the link of `F` that start with `a` and end with `b`, each of which
crosses the next.  So `a` and `b` lie in the same component of the complement of `F`.

See more: standard textbooks
Convention: two curves cross when their geometric intersection number is not `0`; every curve of the link is joined with itself. -/
def IsChainedOff (F : Finset (CurveClass X)) (a b : CurveClass X) : Prop :=
  a ∈ multicurveLink F ∧
    Relation.ReflTransGen (fun c d => d ∈ multicurveLink F ∧ c.intersection d ≠ 0) a b

/-- The family `A` of curves **fills** the complement of the multicurve `F`: every essential curve
that avoids `F` crosses a member of `A`.

See more: B. Farb and D. Margalit, A Primer on Mapping Class Groups, §1.3.2
Convention: the members of `A` need not avoid `F`; for the empty multicurve `F` the family fills the surface. -/
def FillsComplement (F : Finset (CurveClass X)) (A : Set (CurveClass X)) : Prop :=
  ∀ a ∈ multicurveLink F, ∃ b ∈ A, a.intersection b ≠ 0

end Published3
