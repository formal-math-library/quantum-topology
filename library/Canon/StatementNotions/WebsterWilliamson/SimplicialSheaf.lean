import Canon.StatementNotions.WebsterWilliamson.SimplicialScheme
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Constructible `ℓ`-adic sheaves on a simplicial scheme

Constructible `ℓ`-adic sheaves make sense on every site of schemes with étale coverings. Such a
sheaf is a projective system of constructible sheaves with finite stalks that are compatible with
inverse images, where the `m`-th sheaf is the quotient by `ℓ ^ m` of the next one. On the étale site
of the simplicial scheme of a quotient stack these are the equivariant sheaves.

## Main definitions

* `WebsterWilliamson.SchemeSite.IsConstructibleSheaf`: the constructible sheaves on a site of
  schemes.
* `WebsterWilliamson.SchemeSite.IsConstructible`: the constructible `ℓ`-adic sheaves.
* `WebsterWilliamson.SimplicialEtale.IsConstructible`: those on a simplicial scheme.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

namespace SchemeSite

variable {C : Type 1} [Category.{0} C] (Sp : C ⥤ TopCat.{0}) (W : MorphismProperty C) {R : Type}
  [CommRing R]

section Sheaf

variable (K : Cᵒᵖ ⥤ ModuleCat.{0} R) {p q : C}

/-- A section of a sheaf vanishes near a point, if it vanishes on an étale neighbourhood of the
point. -/
def VanishesAt (s : K.obj (op p)) (P : Sp.obj p) : Prop :=
  ∃ (q : C) (f : q ⟶ p), W f ∧ P ∈ Set.range (Sp.map f) ∧ K.map f.op s = 0

/-- On a subset `Z` of a scheme, a sheaf is locally constant with finite stalks: every point of `Z`
has an étale neighbourhood with a finite module `V` of sections, such that near every point over `Z`
every section is equal to exactly one section in `V`. -/
def IsLocallyConstantOn (Z : Set (Sp.obj p)) : Prop :=
  ∀ P ∈ Z, ∃ (q : C) (f : q ⟶ p), W f ∧ P ∈ Set.range (Sp.map f) ∧
    ∃ V : Submodule R (K.obj (op q)), Finite V ∧ ∀ (r : C) (g : r ⟶ q), W g →
      ∀ (t : K.obj (op r)) (T : Sp.obj r), Sp.map (g ≫ f) T ∈ Z →
        ∃! v : V, VanishesAt Sp W K (t - K.map g.op v) T

/-- For a map `f` from `p` to `q`, the sheaf on the étale site of `p` is the inverse image of the
sheaf on the étale site of `q`. This is a condition on all maps `h` over `f` from an étale scheme
`p₀` over `p` to an étale scheme `q₀` over `q`: near every point, a section on `p₀` is the inverse
image of a section on an étale neighbourhood in `q₀`, and the inverse image of a section on `q₀`
vanishes only where the section vanishes. -/
def IsInverseImage (f : p ⟶ q) : Prop :=
  ∀ ⦃p₀ q₀ : C⦄ (c : p₀ ⟶ p) (d : q₀ ⟶ q) (h : p₀ ⟶ q₀), W c → W d → c ≫ f = h ≫ d →
    ∀ T : Sp.obj p₀,
      (∀ t : K.obj (op p₀), ∃ (p' q' : C) (a : p' ⟶ p₀) (b : q' ⟶ q₀) (g : p' ⟶ q')
        (s : K.obj (op q')), W a ∧ W b ∧ T ∈ Set.range (Sp.map a) ∧ a ≫ h = g ≫ b ∧
          K.map a.op t = K.map g.op s) ∧
      ∀ s : K.obj (op q₀), VanishesAt Sp W K (K.map h.op s) T →
        VanishesAt Sp W K s (Sp.map h T)

end Sheaf

variable {J : GrothendieckTopology C}

/-- Let `C` be a site of schemes with étale coverings. The functor `Sp` takes a scheme to its space,
and `W` is the class of the étale morphisms. A sheaf `K` on `C` is constructible, if it satisfies
two conditions. Every irreducible closed subset of a scheme has a nonempty open subset on which `K`
is locally constant with finite stalks. For every morphism of schemes, the sheaf `K` on the first
scheme is the inverse image of `K` on the second.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.115.
See more: Stacks Project, Tag 03RW; Kindler and Rülling, Introductory course on ℓ-adic sheaves,
arXiv:1409.6899, 7.1.6; Anschütz, Lecture notes on étale cohomology -/
def IsConstructibleSheaf : ObjectProperty (Sheaf J (ModuleCat.{0} R)) := fun K ↦
  (∀ (p : C) (Z : Set (Sp.obj p)), IsClosed Z → IsIrreducible Z →
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ IsLocallyConstantOn Sp W K.obj (Z ∩ U)) ∧
  ∀ {p q : C} (f : p ⟶ q), IsInverseImage Sp W K.obj f

/-- A projective system of sheaves on a site of schemes is a constructible `ℓ`-adic sheaf, if its
members are constructible and the `m`-th member is the quotient by `ℓ ^ m` of the next one.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.124.
See more: Stacks Project, Tag 03UM; Kindler and Rülling, Introductory course on ℓ-adic sheaves,
arXiv:1409.6899, Definition 8.1 -/
def IsConstructible (ℓ : ℕ) : ObjectProperty (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{0} R)) := fun K ↦
  ∀ m : ℕ, IsConstructibleSheaf Sp W (K.obj (op m)) ∧
    ∃ h : (ℓ ^ m • 𝟙 (K.obj (op (m + 1)))) ≫ K.map (homOfLE m.le_succ).op = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ _ h))

end SchemeSite

namespace SimplicialEtale

variable {k : Type} [Field k] (X : CommAlgCat.{0} k ⥤ SSet.{0})

/-- The functor that takes a scheme over a simplicial scheme to its space. -/
def spectrum : SimplicialEtale X ⥤ TopCat.{0} where
  obj p := .of (PrimeSpectrum p.ring)
  map f := TopCat.ofHom ⟨_, PrimeSpectrum.continuous_comap f.algHom.toRingHom⟩

/-- The constructible `ℓ`-adic sheaves on a simplicial scheme `X`, as sheaves on the site of the
schemes that are étale over `X`.

See more: ginzburg-perverse-loop-group p.82 -/
abbrev IsConstructible {R : Type} [CommRing R] (ℓ : ℕ) :
    ObjectProperty (ℕᵒᵖ ⥤ Sheaf (topology X) (ModuleCat.{0} R)) :=
  SchemeSite.IsConstructible (spectrum X) (fun _ _ f ↦ IsEtale f) ℓ

end SimplicialEtale

end WebsterWilliamson
