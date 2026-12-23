import Canon.StatementNotions.WebsterWilliamson.QuotientStack
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Open substacks of a quotient stack

An open substack of the quotient of a space by a group is the quotient of an open subspace that the
group preserves. An example is the subspace where a semi-invariant function is invertible, that is,
a function that the group multiplies by invertible functions.

## Main definitions

* `WebsterWilliamson.QuotientStack.OpenPart S`: the open subspaces that the group preserves.
* `WebsterWilliamson.QuotientStack.SemiInvariant S`: the semi-invariant functions.
* `WebsterWilliamson.QuotientStack.SemiInvariant.openPart c`: the open subspace where a
  semi-invariant function is invertible.
-/

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [CommRing k]

/-- The open subspaces of the space of a quotient stack that the group preserves. A subspace `U` is
open, if for every point `x` with values in an algebra `A` there is an ideal of `A`, such that a map
of algebras takes `x` to a point of `U` if and only if it takes the ideal to a set that generates
the unit ideal. -/
def OpenPart (S : QuotientStack k) : Type 1 :=
  {U : ∀ (A : Type) [CommRing A] [Algebra k A], SubMulAction (S.Group A) (S.Points A) //
    ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), ∃ I : Ideal A,
      ∀ (B : Type) [CommRing B] [Algebra k B] (f : A →ₐ[k] B), mapPoint f x ∈ U B ↔ I.map f = ⊤}

variable {S : QuotientStack k}

namespace OpenPart

variable {U : OpenPart S} {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

theorem map (f : A →ₐ[k] B) {x : S.Points A} (h : x ∈ U.1 A) : mapPoint f x ∈ U.1 B := by
  obtain ⟨I, hI⟩ := U.2 A x
  have h' := (hI A (AlgHom.id k A)).1 ((mapPoint_id x).symm ▸ h)
  rw [hI, ← Ideal.map_top f, ← h']
  exact congrArg (Ideal.map f) (Ideal.map_id I).symm

/-- An open subspace contains a point, if it contains the restriction to a closed subscheme with a
nilpotent ideal. -/
theorem of_quotient {J : Ideal A} (hJ : IsNilpotent J) {x : S.Points A}
    (h : mapPoint (Ideal.Quotient.mkₐ k J) x ∈ U.1 (A ⧸ J)) : x ∈ U.1 A := by
  obtain ⟨I, hI⟩ := U.2 A x
  obtain ⟨a, ha, h'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1
    ((Ideal.eq_top_iff_one _).1 ((hI _ _).1 h))
  rw [← mapPoint_id x, hI]
  exact (Ideal.map_id I).trans
    (I.eq_top_of_isUnit_mem ha (hJ.isUnit_quotient_mk_iff.1 (h' ▸ isUnit_one)))

end OpenPart

variable (S) in
/-- The semi-invariant functions on the space of a quotient stack: the group multiplies them by
invertible functions. -/
def SemiInvariant : Type 1 :=
  {c : ∀ (A : Type) [CommRing A] [Algebra k A], S.Points A → A //
    (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
      (x : S.Points A), f (c A x) = c B (mapPoint f x)) ∧
    ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A) (x : S.Points A),
      Associated (c A (g • x)) (c A x)}

variable {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The value of a semi-invariant function at a point. -/
def SemiInvariant.value (c : SemiInvariant S) (x : S.Points A) : A := c.1 A x

theorem SemiInvariant.map_value (c : SemiInvariant S) (f : A →ₐ[k] B) (x : S.Points A) :
    f (c.value x) = c.value (mapPoint f x) :=
  c.2.1 A B f x

theorem SemiInvariant.associated_value_smul (c : SemiInvariant S) (g : S.Group A)
    (x : S.Points A) : Associated (c.value (g • x)) (c.value x) :=
  c.2.2 A g x

/-- The open subspace where a semi-invariant function is invertible. -/
def SemiInvariant.openPart (c : SemiInvariant S) : OpenPart S :=
  ⟨fun A _ _ ↦ ⟨{x | IsUnit (c.value x)}, fun g _ h ↦ (c.associated_value_smul g _).isUnit_iff.2 h⟩,
    fun A _ _ x ↦ ⟨Ideal.span {c.value x}, fun B _ _ f ↦ by
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top, c.map_value]
      rfl⟩⟩

end WebsterWilliamson.QuotientStack
