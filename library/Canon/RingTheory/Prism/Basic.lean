import Canon.RingTheory.DeltaRing.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RingHom.FaithfullyFlat

open CategoryTheory

universe u

/-- A δ-pair `(A, I)`: a commutative ring `A` with a δ-structure for `p` and an ideal `I ⊆ A`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2, preamble.
Catalogue: nt-def-pair. -/
structure DeltaPair (p : ℕ) where
  /-- The underlying ring `A`. -/
  carrier : Type u
  [commRing : CommRing carrier]
  /-- The δ-structure on `A`. -/
  delta : DeltaStructure p carrier
  /-- The ideal `I`. -/
  ideal : Ideal carrier

attribute [instance] DeltaPair.commRing

namespace DeltaPair

variable {p : ℕ}

/-- A map of δ-pairs `(A, I) → (B, J)`: a δ-map `g : A → B` with `g(I) ⊆ J`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2, preamble.
Catalogue: nt-def-pair. -/
structure Hom (P Q : DeltaPair.{u} p) extends P.delta.Hom Q.delta where
  map_ideal : P.ideal.map toRingHom ≤ Q.ideal

/-- The identity map of a δ-pair.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2, preamble.
Catalogue: nt-def-pair. -/
def Hom.id (P : DeltaPair.{u} p) : P.Hom P where
  toRingHom := RingHom.id P.carrier
  map_delta' _ := rfl
  map_ideal := by rw [Ideal.map_id]

/-- The composite `g ∘ f` of maps of δ-pairs.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2, preamble.
Catalogue: nt-def-pair. -/
def Hom.comp {P Q R : DeltaPair.{u} p} (g : Q.Hom R) (f : P.Hom Q) : P.Hom R where
  toRingHom := g.toRingHom.comp f.toRingHom
  map_delta' x := (congrArg g.toRingHom (f.map_delta' x)).trans (g.map_delta' _)
  map_ideal := by
    rw [← Ideal.map_map]; exact (Ideal.map_mono f.map_ideal).trans g.map_ideal

/-- The category of δ-pairs, with maps `DeltaPair.Hom`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2, preamble.
Catalogue: nt-def-pair. -/
instance : Category (DeltaPair.{u} p) where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The ideal `(p, I) = (p) + I` of a δ-pair, with respect to which prisms are complete.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(1).
Catalogue: nt-def-prism. -/
def adicIdeal (P : DeltaPair.{u} p) : Ideal P.carrier :=
  Ideal.span {(p : P.carrier)} ⊔ P.ideal

/-- A δ-pair `(A, I)` is a prism if `I` defines a Cartier divisor on `Spec A` (it is an invertible
`A`-module), `A` is derived `(p, I)`-complete (for each `f ∈ (p, I)` the map
`(x_n) ↦ (x_n - f x_{n+1})` on `∏_ℕ A` is bijective), and `p ∈ I + φ(I)A`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(1).
Catalogue: nt-def-prism. -/
structure IsPrism (P : DeltaPair.{u} p) : Prop where
  invertible : Module.Invertible P.carrier P.ideal
  derivedComplete : ∀ f ∈ P.adicIdeal,
    Function.Bijective fun x : ℕ → P.carrier => fun n => x n - f * x (n + 1)
  mem_sup_frobenius : (p : P.carrier) ∈ P.ideal ⊔ Ideal.span (P.delta.frobenius '' P.ideal)

end DeltaPair

/-- A prism: a δ-pair `(A, I)` satisfying `DeltaPair.IsPrism`. Prisms form a full
subcategory of δ-pairs, with maps `Prism.Hom`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(1).
Catalogue: nt-def-prism. -/
structure Prism (p : ℕ) extends DeltaPair.{u} p where
  isPrism : toDeltaPair.IsPrism

namespace Prism

variable {p : ℕ}

/-- A map of prisms: a map of the underlying δ-pairs.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(1).
Catalogue: nt-def-prism. -/
abbrev Hom (P Q : Prism.{u} p) : Type u :=
  P.toDeltaPair.Hom Q.toDeltaPair

/-- The category of prisms: the full subcategory of δ-pairs on the prisms.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(1).
Catalogue: nt-def-prism. -/
instance : Category (Prism.{u} p) where
  Hom := Hom
  id P := DeltaPair.Hom.id P.toDeltaPair
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable (p) in
/-- The forgetful functor from prisms to δ-pairs, `(A, I) ↦ (A, I)` on objects and the identity on
maps; it is full and faithful (`Prism.fullyFaithfulForgetToDeltaPair`).
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(1).
Catalogue: nt-def-prism. -/
def forgetToDeltaPair : Prism.{u} p ⥤ DeltaPair.{u} p where
  obj P := P.toDeltaPair
  map f := f

/-- The forgetful functor from prisms to δ-pairs is fully faithful: prisms form a full subcategory.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(1).
Catalogue: nt-def-prism. -/
def fullyFaithfulForgetToDeltaPair : (forgetToDeltaPair.{u} p).FullyFaithful where
  preimage f := f

/-- The forgetful functor from prisms to δ-pairs is full.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(1).
Catalogue: nt-def-prism. -/
instance : (forgetToDeltaPair.{u} p).Full :=
  fullyFaithfulForgetToDeltaPair.full

/-- The forgetful functor from prisms to δ-pairs is faithful.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(1).
Catalogue: nt-def-prism. -/
instance : (forgetToDeltaPair.{u} p).Faithful :=
  fullyFaithfulForgetToDeltaPair.faithful

/-- A prism `(A, I)` is bounded if `A/I` has bounded `p^∞`-torsion: some `p^n` kills every element
of `A/I` that is killed by a power of `p`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(2).
Catalogue: nt-def-bounded-prism. -/
def IsBounded (P : Prism.{u} p) : Prop :=
  ∃ n : ℕ, ∀ x : P.carrier ⧸ P.ideal,
    (∃ k : ℕ, (p : P.carrier ⧸ P.ideal) ^ k * x = 0) → (p : P.carrier ⧸ P.ideal) ^ n * x = 0

/-- A prism `(A, I)` is crystalline if `I = (p)`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(2).
Catalogue: nt-def-crystalline-prism. -/
def IsCrystalline (P : Prism.{u} p) : Prop :=
  P.ideal = Ideal.span {(p : P.carrier)}

/-- An orientation of a prism `(A, I)`: a generator `d` of `I`, i.e. `I = (d)`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(2).
Catalogue: nt-def-orientable-prism. -/
def Orientation (P : Prism.{u} p) : Type u :=
  {d : P.carrier // P.ideal = Ideal.span {d}}

/-- A prism `(A, I)` is orientable if `I` is principal (Mathlib's `Submodule.IsPrincipal`), i.e.
it admits an orientation.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(2).
Catalogue: nt-def-orientable-prism. -/
def IsOrientable (P : Prism.{u} p) : Prop :=
  Submodule.IsPrincipal P.ideal

/-- A map `f : (A, I) → (B, J)` of prisms is flat if `B` is `(p, I)`-completely flat over `A`: for
every `A`-module `N` on which each element is killed by a power of `(p, I)`, `B ⊗^L_A N` is
concentrated in degree `0`, i.e. `Tor^A_{n+1}(B, N) = 0` for all `n`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(3).
Catalogue: nt-def-faithfully-flat-map-of-prisms. -/
def Hom.IsFlat {P Q : Prism.{u} p} (f : P.Hom Q) : Prop :=
  letI : Algebra P.carrier Q.carrier := f.toRingHom.toAlgebra
  ∀ N : ModuleCat.{u} P.carrier,
    (∀ x : N, ∃ k : ℕ, ∀ a ∈ P.adicIdeal ^ k, a • x = 0) → ∀ n : ℕ,
      Limits.IsZero (((Tor' (ModuleCat.{u} P.carrier) (n + 1)).obj
        (ModuleCat.of P.carrier Q.carrier)).obj N)

/-- A map `f : (A, I) → (B, J)` of prisms is faithfully flat if `B` is `(p, I)`-completely
faithfully flat over `A`: it is flat, and `B ⊗^L_A A/(p, I) = B/(p, I)B` is faithfully flat over
`A/(p, I)`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 3.2(3).
Catalogue: nt-def-faithfully-flat-map-of-prisms. -/
def Hom.IsFaithfullyFlat {P Q : Prism.{u} p} (f : P.Hom Q) : Prop :=
  f.IsFlat ∧ (Ideal.quotientMap (P.adicIdeal.map f.toRingHom) f.toRingHom
    Ideal.le_comap_map).FaithfullyFlat

end Prism
