import Canon.AlgebraicGeometry.Stack.BunG
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Topology.KrullDimension

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory

namespace HopfAlgebra.SplitReductiveGroup

variable {k : Type*} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) (b : G.rootDatum.Base)

/-- The letter `g = dim G` of §13: the dimension of the split reductive group `G`, that is,
`rank X^*(T) + |Φ|` (the dimension of the big cell `U⁻ × T × U`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §13, unnumbered, p. 281 prose.
Catalogue: rt-not-dimension-notation-g-b-x-13. -/
def dim : ℕ := Module.finrank ℤ X + Nat.card G.roots

/-- The letter `b = dim B` of §13: the dimension of the Borel subgroup `B ⊇ T` of the positive
roots of `b`, that is, `rank X^*(T) + |Φ⁺|` (the dimension of `T × U`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §13, unnumbered, p. 281 prose.
Catalogue: rt-not-dimension-notation-g-b-x-13. -/
def dimBorel : ℕ := Module.finrank ℤ X + Nat.card {i // b.IsPos i}

end HopfAlgebra.SplitReductiveGroup

namespace AlgebraicGeometry

/-- The polarized cotangent bundle `M̂ = M ×_{c*} a*` of a Hamiltonian `G`-space `M`: the fibre
product of the invariant moment map `μ : M → c*` with `π : a* → c*`, where `a*` generalises
the dual of a Cartan subalgebra and `c* = 𝔤*//G`.
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (3.30).
Catalogue: rt-con-polarized-cotangent-bundle-m. -/
abbrev polarizedCotangentBundle {M c a : Scheme.{u}} (μ : M ⟶ c) (π : a ⟶ c) : Scheme.{u} :=
  pullback μ π

end AlgebraicGeometry

namespace PoissonAlgebra

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (P : PoissonAlgebra k R)

/-- The Hamiltonian vector field `X_f = {f, -}` of `f`, a `k`-derivation of `R`.
See more: gaitsgory-seminar-notes-2009, Definition 2.3.
Catalogue: rt-def-classically-completely-integrable-system. -/
def hamiltonian (f : R) : Derivation k R R where
  toLinearMap := P.bracket f
  map_one_eq_zero' := by
    have h := P.leibniz f 1 1
    rw [mul_one, one_mul] at h
    simpa only [mul_one, right_eq_add] using h
  leibniz' g h := by
    change P.bracket f (g * h) = g * P.bracket f h + h * P.bracket f g
    rw [P.leibniz]
    ring

/-- The Hamiltonian map `f ↦ X_f = {f, -}`, a `k`-derivation of `R` with values in the
`R`-module of vector fields `Derivation k R R`.
See more: gaitsgory-seminar-notes-2009, Definition 2.3.
Catalogue: rt-def-classically-completely-integrable-system. -/
def hamiltonianDerivation : Derivation k R (Derivation k R R) where
  toFun := P.hamiltonian
  map_add' f g := by ext h; exact congrArg (· h) (map_add P.bracket f g)
  map_smul' c f := by ext h; exact congrArg (· h) (map_smul P.bracket c f)
  map_one_eq_zero' := by
    ext h
    have hs := P.bracket_self (1 + h)
    simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at hs
    have h1 := P.leibniz h 1 1
    rw [mul_one, one_mul] at h1
    change P.bracket 1 h = 0
    linear_combination hs + h1
  leibniz' f g := by
    ext h
    have anti : ∀ a b, P.bracket a b = -P.bracket b a := fun a b => by
      have hs := P.bracket_self (a + b)
      simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at hs
      linear_combination hs
    change P.bracket (f * g) h = f * P.bracket g h + g * P.bracket f h
    rw [anti, P.leibniz, anti h f, anti h g]
    ring

/-- Nondegeneracy of a Poisson bracket (the bracket of a symplectic form): the Hamiltonian map
`Ω[R⁄k] → Derivation k R R`, `df ↦ X_f = {f, -}`, is bijective.
See more: gaitsgory-seminar-notes-2009, Definition 2.3.
Catalogue: rt-def-classically-completely-integrable-system. -/
def Nondegenerate : Prop :=
  Function.Bijective P.hamiltonianDerivation.liftKaehlerDifferential

end PoissonAlgebra

namespace AlgebraicGeometry.Scheme

/-- The sections `Γ(X, U)` of a scheme `X` over `Spec k`, over any open `U`, are a `k`-algebra
through the structure morphism `X ⟶ Spec k`: `k ≅ Γ(Spec k, ⊤) ⟶ Γ(X, U)` (stated for the ring
`k` itself so that instance search finds it at concrete rings such as `ℚ`). Scoped (open
`AlgebraicGeometry.Scheme`): on `Γ(X, ⊤)` of an affine `X` over `Spec R` it is only
propositionally equal to Mathlib's `R`-algebra structure, so it is bound where
`SymplecticBracket` and `CompletelyIntegrableSystem` are declared and is not global.
See more: gaitsgory-seminar-notes-2009, Definition 2.3.
Catalogue: rt-def-classically-completely-integrable-system. -/
scoped instance algebraΓ {k : Type u} [CommRing k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (U : X.Opens) : Algebra k Γ(X, U) :=
  (((X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra

/-- A symplectic structure on the `k`-scheme `Y`, given by its Poisson brackets: a Poisson
bracket on `Γ(Y, U)` for every affine open `U`, nondegenerate (the bracket of a symplectic form
on `U`), such that the restriction `Γ(Y, U) → Γ(Y, V)` to an affine open `V ≤ U` preserves the
bracket.
See more: gaitsgory-seminar-notes-2009, Definition 2.3.
Catalogue: rt-def-classically-completely-integrable-system. -/
structure SymplecticBracket (Y : Scheme.{u}) (k : Type u) [CommRing k]
    [Y.Over (Spec (.of k))] where
  /-- The Poisson bracket on `Γ(Y, U)`, `U` an affine open. -/
  poisson (U : Y.affineOpens) : PoissonAlgebra k Γ(Y, U)
  /-- Each bracket is nondegenerate. -/
  nondegenerate (U : Y.affineOpens) : (poisson U).Nondegenerate
  /-- Restriction to a smaller affine open preserves the bracket. -/
  map_bracket {U V : Y.affineOpens} (h : (V : Y.Opens) ≤ U) (f g : Γ(Y, U)) :
    (Y.presheaf.map (homOfLE h).op).hom ((poisson U).bracket f g) =
      (poisson V).bracket ((Y.presheaf.map (homOfLE h).op).hom f)
        ((Y.presheaf.map (homOfLE h).op).hom g)

/-- A classical completely integrable system on the smooth symplectic `k`-scheme `Y`, `k` a
field of characteristic `0` (with symplectic structure `ω`, the nondegenerate Poisson brackets
on its affine opens): a subalgebra `A_cl ⊆ Γ(Y, 𝒪_Y)` whose functions Poisson-commute on every
affine open, with `2 · dim A_cl = dim Y`. Over a field the Krull dimensions are those relative
to `k`. The source (§1) also takes `k` algebraically closed, which is not imposed.
See more: gaitsgory-seminar-notes-2009, Definition 2.3.
Catalogue: rt-def-classically-completely-integrable-system. -/
structure CompletelyIntegrableSystem {k : Type u} [Field k] [CharZero k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] [Smooth (Y ↘ Spec (.of k))] (ω : Y.SymplecticBracket k) where
  /-- The algebra `A_cl` of conserved quantities. -/
  subalgebra : Subalgebra k Γ(Y, ⊤)
  /-- `A_cl` is Poisson-commutative on every affine open `U`. -/
  bracket_eq_zero : ∀ f ∈ subalgebra, ∀ g ∈ subalgebra, ∀ U : Y.affineOpens,
    (ω.poisson U).bracket ((Y.presheaf.map (homOfLE (le_top : (U : Y.Opens) ≤ ⊤)).op).hom f)
      ((Y.presheaf.map (homOfLE (le_top : (U : Y.Opens) ≤ ⊤)).op).hom g) = 0
  /-- `2 · dim A_cl = dim Y`. -/
  two_mul_dim : 2 * ringKrullDim subalgebra = topologicalKrullDim Y

end AlgebraicGeometry.Scheme

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalLeftAction C D]

/-- The quantum structure sheaf `O_q := Δ_x(𝟙) ∈ QC_q(Loc_{G^∨}(S))`: the image of the trivial
representation `𝟙 ∈ Rep_q(G^∨)` under the point-insertion functor `Δ_x`, a module functor for
the action of `Rep_q(G^∨)` on `QC_q(Loc_{G^∨}(S))`.
See more: ben-zvi-nadler-betti, §3.13, prose.
Catalogue: rt-def-quantum-structure-sheaf. -/
def quantumStructureSheaf (Δ : C ⥤ D) [Δ.LeftLinear C] : D := Δ.obj (𝟙_ C)

end CategoryTheory.Functor
