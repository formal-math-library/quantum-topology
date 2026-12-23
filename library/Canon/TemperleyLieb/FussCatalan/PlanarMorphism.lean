/-
Morphisms from the Fuss–Catalan planar algebra to a planar algebra.
-/
import Canon.PlanarAlgebra.Basic
import Canon.Lemmas.PlanarAlgebra.Relabel
import Canon.TemperleyLieb.FussCatalan.TangleValue

/-!
# Morphisms of planar algebras out of the Fuss–Catalan algebras

* `TemperleyLiebB.FussCatalan.IsPlanarMorphism`: linear maps of the Fuss–Catalan algebras into
  the levels of a presented planar algebra that commute with all shaded tangles.
-/

open PlanarAlgebraB

universe u v

namespace TemperleyLiebB.FussCatalan

variable {k : ℕ} [NeZero k] {K : Type u} [CommRing K] (a : Fin k → K)

/-- `Ψ` is a morphism of planar algebras from the Fuss–Catalan planar algebra with loop values
`a`, on which tangles act through `k` parallel copies of each string, to the planar algebra `Φ`
labelled by its own elements: `Ψ 0` is unital, and for every labelled tangle the image of its
value is the value in `Φ` of the same tangle with every label replaced by its image.

See more: standard textbooks
Convention: `Φ` takes elements of its levels as labels and a tangle so labelled is their image under its operation; boxes presenting their labels is the intended use, which the identity for boxes gives on the image of `Ψ`. Tangles are lists of slices, left side unshaded; all lists of a tangle are asked. -/
def IsPlanarMorphism {P : ℕ → Type v} [∀ n, Ring (P n)] [∀ n, Algebra K (P n)]
    {incl : ∀ n, P n →ₐ[K] P (n + 1)} (Φ : Presentation K P P incl)
    (Ψ : ∀ n, FussCatalan K a n →ₗ[K] P n) : Prop :=
  Ψ 0 1 = 1 ∧
    ∀ (n : ℕ) (w : List (Slice fun j => FussCatalan K a j)) (h : Valid false n w n),
      Ψ n (tangleValue a w h) =
        Φ.toFun n (MonoidAlgebra.of K _
          (TangleB.relabel (fun j => Ψ j) (TangleB.ofWord w h)))

end TemperleyLiebB.FussCatalan
