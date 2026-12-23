import Canon.RingTheory.FormalGroup.Groupoid
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

noncomputable section

universe u

open CategoryTheory Limits

namespace Algebra

variable (A : Type u) [CommRing A] (p : ℕ) [ExpChar A p] (B : Type u) [CommRing B] [Algebra A B]

/-- The Frobenius twist `σ*B` of an `A`-algebra `B`, `A` of exponential characteristic `p`: the
pushout of `σ_A : A → A` and `A → B`, i.e. `B` with its `A`-algebra structure pulled through
the Frobenius. It is the tensor product `A ⊗[A] B` in which the left factor is an `A`-algebra
through `σ_A`, with its coprojections `inl : A → σ*B` (`a ↦ a ⊗ 1`, the `A`-algebra structure
of `σ*B`) and `inr : B → σ*B` (`b ↦ 1 ⊗ b`); `inl (a ^ p) = inr (a • 1)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §21.1, unnumbered.
Catalogue: ht-con-frobenius-twist-relative-frobenius-morphism. -/
def frobeniusTwist :
    PushoutCocone (CommRingCat.ofHom (frobenius A p)) (CommRingCat.ofHom (algebraMap A B)) :=
  @CommRingCat.pushoutCocone A A B _ _ _ (frobenius A p).toAlgebra _

/-- The Frobenius twist `σ*B` is a pushout of `σ_A` and `A → B` in `CommRingCat`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §21.1, unnumbered.
Catalogue: ht-con-frobenius-twist-relative-frobenius-morphism. -/
def frobeniusTwistIsColimit : IsColimit (frobeniusTwist A p B) :=
  @CommRingCat.pushoutCoconeIsColimit A A B _ _ _ (frobenius A p).toAlgebra _

/-- The Frobenius twist `σ*B` is an `A`-algebra through its first (Frobenius-twisted) factor,
`a ↦ a ⊗ 1`; through the factor `B` it would instead be `a ↦ a ^ p ⊗ 1`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §21.1, unnumbered.
Catalogue: ht-con-frobenius-twist-relative-frobenius-morphism. -/
instance frobeniusTwist.instAlgebra : Algebra A (frobeniusTwist A p B).pt :=
  (frobeniusTwist A p B).inl.hom.toAlgebra

variable [ExpChar B p]

/-- The relative Frobenius `φ : σ*B → B`, the map out of the pushout induced by the structure map
`A → B` and the Frobenius `σ_B : B → B`: `φ (a ⊗ b) = a • b ^ p`. It is a map of `A`-algebras
(`φ ∘ inl = algebraMap A B`), although `σ_B` is not. For `B = A[X]`, `σ*B ≃ A[X]` and `φ` sends
each variable `x` to `x ^ p`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §21.1, unnumbered.
Catalogue: ht-con-frobenius-twist-relative-frobenius-morphism. -/
def relativeFrobenius : (frobeniusTwist A p B).pt ⟶ CommRingCat.of B :=
  PushoutCocone.IsColimit.desc (frobeniusTwistIsColimit A p B)
    (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (frobenius B p))
    (CommRingCat.hom_ext ((algebraMap A B).frobenius_comm p))

end Algebra

namespace FormalGroup

variable {R : Type*} [CommRing R]

/-- The `n`-series `[n]_F(x) = x +_F x +_F ⋯ +_F x` (`n` summands) of a formal group law `F`
over `R`, where `x +_F y = F(x, y)`: `[0]_F(x) = 0` and `[n + 1]_F(x) = F([n]_F(x), x)`.
For `n = p` it is the `p`-series `[p]_F(x)`.
See more: Behrens, Topological modular and automorphic forms, §1.5, unnumbered.
Catalogue: ht-def-p-series-of-a-formal-group-law. -/
def nSeries (F : FormalGroup R) : ℕ → PowerSeries R
  | 0 => 0
  | n + 1 => MvPowerSeries.subst ![F.nSeries n, PowerSeries.X] F.toPowerSeries

/-- A formal group law `F` over a ring `R` of characteristic `p` (not necessarily a field) has
height `n` if its `p`-series is `[p]_F(x) = a x ^ (p ^ n) + (higher terms)` with `a` a unit of
`R`: the coefficients of `x ^ k` vanish for `k < p ^ n` and that of `x ^ (p ^ n)` is invertible.
Over a ring that is not a field a formal group law may have no height (leading coefficient
nonzero but not a unit); the additive formal group law (`[p](x) = 0`) has no height.
See more: Rezk, Notes on the Hopkins–Miller theorem, §21.4, unnumbered.
See more: Behrens, Topological modular and automorphic forms, §1.5, unnumbered.
Catalogue: ht-def-height-of-a-formal-group-law. -/
def HasHeight (F : FormalGroup R) (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ) : Prop :=
  (∀ k < p ^ n, PowerSeries.coeff k (F.nSeries p) = 0) ∧
    IsUnit (PowerSeries.coeff (p ^ n) (F.nSeries p))

variable (R) in
/-- The full subgroupoid `fgl_n(Q) ⊆ fgl(Q)` of formal group laws of height `n` over a ring `Q`
of characteristic `p`: objects are the formal group laws of height `n`, morphisms all their
isomorphisms in `fgl(Q)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §21.4, unnumbered.
See more: Behrens, Topological modular and automorphic forms, §1.5, unnumbered.
Catalogue: ht-def-height-of-a-formal-group-law. -/
abbrev FGL.OfHeight (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ) : Type _ :=
  ObjectProperty.FullSubcategory fun F : FGL R ↦ F.toFormalGroup.HasHeight p n

/-- `fgl_n(Q)` is a groupoid, a full subgroupoid of `fgl(Q)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §21.4, unnumbered.
See more: Behrens, Topological modular and automorphic forms, §1.5, unnumbered.
Catalogue: ht-def-height-of-a-formal-group-law. -/
instance FGL.OfHeight.instGroupoid (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ) :
    Groupoid (FGL.OfHeight R p n) :=
  InducedCategory.groupoid (FGL R) ObjectProperty.FullSubcategory.obj

end FormalGroup
