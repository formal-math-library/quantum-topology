import Canon.StatementNotions.WebsterWilliamson.BraidStack
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf

/-!
# Complexes of Weil sheaves that are constructible along the strata of a closed braid

The matrix of a crossing is upper triangular or lies in the open cell. So the crossings with upper
triangular matrices decompose the space of a closed braid into strata, products of orbits of
parabolic groups.

## Main definitions

* `WebsterWilliamson.braidStack.stratum x J`: the points of a scheme in a stratum.
* `WebsterWilliamson.Weil.IsConstructibleAlongStrata K`: the complex `K` of Weil sheaves is
  constructible along the strata.
-/

open CategoryTheory

namespace WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- For a scheme over the stack of a closed braid, the points in the stratum of a set `J` of
crossings: the prime ideals that contain the entries below the diagonal for the crossings in `J`,
and for no others. -/
def braidStack.stratum {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (x : (braidStack w k).Points A) (J : Finset (Fin w.length)) : Set (PrimeSpectrum A) :=
  {P | ∀ a, entry a x ∈ P.asIdeal ↔ a ∈ J}

/-- On a subset `Z` of a scheme, a sheaf is locally constant of finite type: every point of `Z` has
an étale neighbourhood with a finitely generated module `V` of sections, such that near every point
over `Z` every section is equal to exactly one section in `V`. -/
def Weil.IsLocallyConstantOfFiniteType {k : Type} [Field k] {S : QuotientStack k} {F : Type}
    [Field F] [Algebra k F] [Algebra.IsSeparable k F] {R : Type} [CommRing R]
    (K : Sheaf (QuotientStack.lisseEtaleTopology S F) (ModuleCat.{0} R))
    {p : QuotientStack.LisseEtale S F} (Z : Set (PrimeSpectrum p.ring)) : Prop :=
  ∀ P ∈ Z, ∃ (q : QuotientStack.LisseEtale S F) (f : q ⟶ p), QuotientStack.LisseEtale.IsEtale f ∧
    P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
    ∃ V : Submodule R (K.obj.obj (.op q)), V.FG ∧ ∀ (r : QuotientStack.LisseEtale S F) (g : r ⟶ q),
      QuotientStack.LisseEtale.IsEtale g → ∀ (t : K.obj.obj (.op r)) (T : PrimeSpectrum r.ring),
        T.comap (g ≫ f).algHom.toRingHom ∈ Z → ∃! v : V, VanishesAt K (t - K.obj.map g.op v) T

/-- The complex `K` of Weil sheaves is constructible along the strata, the orbits of the parabolic
groups: on every stratum its cohomology sheaves are locally constant of finite type.

See more: bbd-faisceaux-pervers p.62
See more: bbd-faisceaux-pervers p.74
Convention: the space is that of a closed braid, and the strata are the orbits of the parabolic groups, the upper triangular matrices at the crossings. For `ℓ`-adic sheaves the condition is that on each member of the projective system. `F` is any algebraic extension of `k`, not only its algebraic closure. -/
def Weil.IsConstructibleAlongStrata {k : Type} [Field k] [Fintype k] {F : Type} [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] :
    ObjectProperty (DerivedCategory.Plus (WeilSystem (braidStack w k) F R)) := fun K ↦
  ∀ (j : ℤ) (m : ℕᵒᵖ) (p : QuotientStack.LisseEtale (braidStack w k) F) (J : Finset (Fin w.length)),
    IsLocallyConstantOfFiniteType (((DerivedCategory.Plus.homologyFunctor _ j).obj K).obj.a.obj m)
      (braidStack.stratum p.point J)

end WebsterWilliamson
