/-
The shift by two of a planar algebra, after V. F. R. Jones, Planar algebras I, section 3.2.
-/
import Canon.Lemmas.PlanarAlgebra.PresentationBasics
import Canon.PlanarAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The shift by two of a planar algebra

One more straight string on the left of a tangle changes the shading, and two more strings keep it.
So every planar algebra has an endomorphism that adds two straight strings on the left of each
tangle. It carries the elements of level `k` to elements of level `k + 2`.

## Main definition

* `Published.PlanarAlgebra.shift Φ k`: the shift by two of the planar algebra presented by `Φ`.
-/

namespace Published.PlanarAlgebra

open PlanarAlgebraB

universe u v w

variable {L : ℕ → Type u} {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The tangle with two more straight strings on its left, as a homomorphism of monoids for the
stacking of tangles. -/
def addTwoStrands (L : ℕ → Type u) (k : ℕ) :
    TangleB L false k k →* TangleB L false (k + 2) (k + 2) where
  toFun T := T.addStrandLeft.addStrandLeft
  map_one' := rfl
  map_mul' := by
    rintro ⟨w⟩ ⟨w'⟩
    exact congrArg (Quot.mk _) (Subtype.ext (by simp))

/-- A combination of tangles with the value zero keeps this value when two straight strings are
added on the left of each tangle, since the two strings are part of an annular tangle. -/
theorem toFun_mapDomain_addTwoStrands (Φ : Presentation K L P incl) {k : ℕ}
    {x : MonoidAlgebra K (TangleB L false k k)} (hx : Φ.toFun k x = 0) :
    Φ.toFun (k + 2) (MonoidAlgebra.mapDomain (addTwoStrands L k) x) = 0 := by
  have h : Valid (L := Holed L) false (k + 2) [(2, Sum.inr ⟨k, none⟩)] (k + 2) :=
    ⟨⟨(Nat.add_comm 2 k).le, rfl⟩, by show k + 2 - k + k = k + 2; omega⟩
  rw [← Φ.annular k (k + 2) (AnnularTangle.ofWord _ ⟨h, rfl⟩) x hx]
  congr 2
  funext T
  obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
  refine TangleB.ofWord_congr ?_ _ _
  simp +arith [fill, Slice.fill, Slice.shift]

/-- The **shift by two** of a planar algebra: the endomorphism that adds two straight vertical
strings on the left of a tangle. On level `k` it is the homomorphism of algebras from `P k` to
`P (k + 2)` that carries the value of each tangle to the value of the tangle with the two strings.

See more: jones-planar-algebras-i p.77
Convention: the planar algebra is given by a presentation on labelled tangles, over any commutative ring, and the endomorphism by its value on each level. -/
noncomputable def shift (Φ : Presentation K L P incl) (k : ℕ) : P k →ₐ[K] P (k + 2) :=
  (Ideal.Quotient.liftₐ (RingHom.ker (Φ.toFun k))
    ((Φ.toFun (k + 2)).comp (MonoidAlgebra.mapDomainAlgHom K K (addTwoStrands L k)))
    fun _ hx => toFun_mapDomain_addTwoStrands Φ hx).comp
    (Ideal.quotientKerAlgEquivOfSurjective (Φ.surjective k)).symm

/-- The shift of the value of a tangle is the value of the tangle with two more strings on its
left. -/
theorem shift_toFun (Φ : Presentation K L P incl) {k : ℕ} (T : TangleB L false k k) :
    shift Φ k (Φ.toFun k (MonoidAlgebra.of K _ T)) =
      Φ.toFun (k + 2) (MonoidAlgebra.of K _ T.addStrandLeft.addStrandLeft) := by
  simp only [shift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
  exact congrArg (Φ.toFun (k + 2)) MonoidAlgebra.mapDomain_single

end Published.PlanarAlgebra
