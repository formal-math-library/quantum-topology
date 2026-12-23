/-
The skein algebra of a marked surface with the corner arcs at its boundary punctures inverted.
-/
import Canon.Skein.MullerAlgebra
import Canon.Skein.MullerBasis
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-!
# The localized Müller algebra

Let `S` be an oriented surface with boundary whose boundary components are open intervals, the
boundary edges, and let the whole boundary be the marked locus.  A boundary puncture of `S` is an
end of `S` at which two boundary edges arrive.  A corner arc is an arc of the thickened surface
that goes once around such a puncture, from the edge that leaves it to the edge that arrives at
it; it cuts the corner of the puncture off from the surface.  The localized Müller algebra is
the skein algebra of the marked surface with a two-sided inverse added, freely, for the class of
every corner arc.

## Main definitions

* `Skein.LocalizedMullerSkein.cornerArcs o R q`: the classes of the corner arcs in the skein
  algebra.
* `Skein.LocalizedMullerSkein.Rel`: the relations of the localized algebra.
* `Skein.LocalizedMullerSkein o R q`: the localized Müller algebra, a ring and an `R`-algebra.
* `Skein.LocalizedMullerSkein.mkAlgHom`: the quotient map from the free algebra.
* `Skein.LocalizedMullerSkein.ofMullerSkein`: the canonical homomorphism from the skein algebra.
* `Skein.LocalizedMullerSkein.inv`: the inverse added for the class of a corner arc.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (q : Rˣ)

/-- The classes of the corner arcs of the oriented surface `S` in the skein algebra of the marked
surface whose marked locus is the whole boundary of `S`.

A corner arc is a tangle of the marked surface whose bands are the image of the standard corner
arc of the thickened half-plane (`Skein.cornerArc`, the vertical ribbon over the arc of parabola
around the origin, rising from its end over `(0, -1)` to its end over `(0, 1)`) under `ψ × f`.
Here `ψ` is a chart of `S` at a boundary puncture (`Skein.IsCornerChart`: the origin of the
half-plane stands for the puncture) which away from the origin is smooth with a differential
that carries the standard orientation of the half-plane to the orientation of `S`, and `f` is a
smooth change of heights with positive derivative.  So the arc goes around the puncture
counterclockwise, from the boundary edge that leaves the puncture to the boundary edge that
arrives at it, it cuts off from `S` a neighbourhood of the puncture, and its end on the edge
that arrives is the higher one.  The arc is not asked to be non-trivial. -/
def LocalizedMullerSkein.cornerArcs : Set (MullerSkein o (I.boundary S) R q) :=
  {x | ∃ (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (T : MarkedTangle I (I.boundary S)),
    IsCornerChart I ψ ∧ ContMDiffOn (𝓡∂ 2) I ∞ ψ {0}ᶜ ∧
    (∀ x ≠ 0, halfPlaneOrientation.PreservesAt o ψ x) ∧ IsHeightChange f ∧
    T.1.1 = Prod.map ψ f '' cornerArc ∧ x = MullerSkein.mk o (I.boundary S) R q T}

/-- The relations of the localized Müller algebra, between elements `a` and `b` of the free
algebra on a generator for every element of the skein algebra of the marked surface (the left
summand) and a generator for the class of every corner arc (the right summand): the generators
of the first kind add and multiply as the elements of the skein algebra do, the generator of a
scalar of the skein algebra is this scalar, and the generator of the second kind for the class
`c` of a corner arc is a left inverse and a right inverse of the generator of the first kind
for `c`. -/
def LocalizedMullerSkein.Rel
    (a b : FreeAlgebra R
      (MullerSkein o (I.boundary S) R q ⊕ LocalizedMullerSkein.cornerArcs o R q)) : Prop :=
  (∃ x y : MullerSkein o (I.boundary S) R q, a = FreeAlgebra.ι R (Sum.inl (x + y)) ∧
    b = FreeAlgebra.ι R (Sum.inl x) + FreeAlgebra.ι R (Sum.inl y)) ∨
  (∃ x y : MullerSkein o (I.boundary S) R q, a = FreeAlgebra.ι R (Sum.inl (x * y)) ∧
    b = FreeAlgebra.ι R (Sum.inl x) * FreeAlgebra.ι R (Sum.inl y)) ∨
  (∃ r : R, a = FreeAlgebra.ι R (Sum.inl (algebraMap R (MullerSkein o (I.boundary S) R q) r)) ∧
    b = algebraMap R _ r) ∨
  (∃ c : LocalizedMullerSkein.cornerArcs o R q,
    a = FreeAlgebra.ι R (Sum.inr c) * FreeAlgebra.ι R (Sum.inl c.1) ∧ b = 1) ∨
  (∃ c : LocalizedMullerSkein.cornerArcs o R q,
    a = FreeAlgebra.ι R (Sum.inl c.1) * FreeAlgebra.ι R (Sum.inr c) ∧ b = 1)

/-- The *localized Müller algebra* of the oriented surface `S` with boundary, over the
commutative ring `R` at the unit `q`: the algebra obtained from the skein algebra
`Skein.MullerSkein o (I.boundary S) R q` of the marked surface whose marked locus is the whole
boundary of `S` by formally inverting the class of the corner arc at every boundary puncture of
`S` (`Skein.LocalizedMullerSkein.cornerArcs`).

It is given by generators and relations: the quotient of the free `R`-algebra on a generator for
every element `x` of the skein algebra and a generator for the class `c` of every corner arc, by
the relations (`Skein.LocalizedMullerSkein.Rel`) which say that sending `x` to its generator is
a homomorphism of `R`-algebras and that the generator of `c` as the class of a corner arc is a
two-sided inverse of its generator as an element.  It is a ring and an `R`-algebra, and a
homomorphism of algebras from the skein algebra under which the classes of the corner arcs
become units factors through it in exactly one way.

See more: karuo-korinman-semi-weight p.33
See more: karuo-korinman-semi-weight p.33
Convention: the marked surface is an oriented surface with boundary, its punctures removed and its whole boundary marked; a boundary puncture is an end with a corner chart; q is the source's A, and no square root is asked; the surface need not be essential; the inverses are added freely, with no Ore condition. -/
def LocalizedMullerSkein : Type _ :=
  RingQuot (LocalizedMullerSkein.Rel o R q)
deriving Ring, Algebra R

namespace LocalizedMullerSkein

/-- The quotient map from the free algebra on the generators onto the localized Müller
algebra. -/
def mkAlgHom :
    FreeAlgebra R (MullerSkein o (I.boundary S) R q ⊕ cornerArcs o R q) →ₐ[R]
      LocalizedMullerSkein o R q :=
  RingQuot.mkAlgHom R (Rel o R q)

/-- The canonical homomorphism of `R`-algebras from the skein algebra of the marked surface to
the localized Müller algebra: it sends an element `x` to the class of its generator. -/
def ofMullerSkein : MullerSkein o (I.boundary S) R q →ₐ[R] LocalizedMullerSkein o R q :=
  AlgHom.ofLinearMap
    { toFun := fun x => mkAlgHom o R q (FreeAlgebra.ι R (Sum.inl x))
      map_add' := fun x y =>
        (RingQuot.mkAlgHom_rel R (s := Rel o R q) (Or.inl ⟨x, y, rfl, rfl⟩)).trans
          (map_add (mkAlgHom o R q) _ _)
      map_smul' := fun r x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        refine (RingQuot.mkAlgHom_rel R (s := Rel o R q)
          (Or.inr (Or.inl ⟨_, x, rfl, rfl⟩))).trans ?_
        refine (map_mul (mkAlgHom o R q) _ _).trans ?_
        exact congrArg (· * _) ((RingQuot.mkAlgHom_rel R (s := Rel o R q)
          (Or.inr (Or.inr (Or.inl ⟨r, rfl, rfl⟩)))).trans (AlgHom.commutes (mkAlgHom o R q) r)) }
    (by
      have h := (RingQuot.mkAlgHom_rel R (s := Rel o R q)
        (Or.inr (Or.inr (Or.inl ⟨1, rfl, rfl⟩)))).trans (AlgHom.commutes (mkAlgHom o R q) 1)
      rw [map_one, map_one] at h
      exact h)
    fun x y => (RingQuot.mkAlgHom_rel R (s := Rel o R q)
      (Or.inr (Or.inl ⟨x, y, rfl, rfl⟩))).trans (map_mul (mkAlgHom o R q) _ _)

/-- The inverse added for the class `c` of a corner arc: the class of the generator of `c` as
the class of a corner arc in the localized Müller algebra. -/
def inv (c : cornerArcs o R q) : LocalizedMullerSkein o R q :=
  mkAlgHom o R q (FreeAlgebra.ι R (Sum.inr c))

end LocalizedMullerSkein

end Skein
