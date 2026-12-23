import Canon.Topology.Sheaves.LocalSystem
import Mathlib.GroupTheory.SemidirectProduct

universe u v

open CategoryTheory TopologicalSpace Opposite Topology

noncomputable section

namespace SemidirectProduct

variable {G A : Type u} [Group G] [Group A] (φ : A →* MulAut G)

/-- The `G`-conjugacy class of `x` in `G̃ = G ⋊[φ] A`: the elements `g x g⁻¹` for `g ∈ G`,
embedded in `G̃` by `inl`. For `x = (n, a)` it is `{(g n φ_a(g)⁻¹, a)}`, a twisted class in the
component `G a` of `G̃`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered (p. 123).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
def leftConjClass (x : G ⋊[φ] A) : Set (G ⋊[φ] A) :=
  Set.range fun g : G => inl g * x * (inl g)⁻¹

/-- A `G`-conjugacy class in `G̃ = G ⋊[φ] A`: a subset of `G̃` equal to `leftConjClass φ x` for
some `x`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered (p. 123).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
@[ext]
structure LeftConjClass where
  /-- The underlying subset of `G̃`. -/
  carrier : Set (G ⋊[φ] A)
  /-- It is the `G`-conjugacy class of one of its elements. -/
  exists_eq : ∃ x, carrier = leftConjClass φ x

namespace LeftConjClass

variable {φ} [TopologicalSpace G]

/-- The class `C` as a topological space: the subspace topology of `G̃`, topologised as `G × A`
with `A` discrete.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered (p. 123).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
abbrev space (C : LeftConjClass φ) : TopCat.{u} :=
  @TopCat.of C.carrier (TopologicalSpace.induced
    (fun c : C.carrier => ((c : G ⋊[φ] A).left, (c : G ⋊[φ] A).right))
    (@instTopologicalSpaceProd G A _ ⊥))

/-- `G` acts on its conjugacy class `C` by conjugation, `g • c = g c g⁻¹`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered (p. 123).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
instance (C : LeftConjClass φ) : MulAction G C.space where
  smul g c := ⟨inl g * (c : C.carrier).1 * (inl g)⁻¹, by
    have key : ∀ y ∈ C.carrier, inl g * y * (inl g)⁻¹ ∈ C.carrier := by
      obtain ⟨x, hx⟩ := C.exists_eq
      rw [hx]
      rintro _ ⟨h, rfl⟩
      exact ⟨g * h, by simp only [map_mul, mul_inv_rev, mul_assoc]⟩
    exact key _ (c : C.carrier).2⟩
  one_smul c := Subtype.ext
    (show inl (1 : G) * (c : C.carrier).1 * (inl (1 : G))⁻¹ = (c : C.carrier).1 by simp)
  mul_smul g h c := Subtype.ext
    (show inl (g * h) * (c : C.carrier).1 * (inl (g * h))⁻¹ =
      inl g * (inl h * (c : C.carrier).1 * (inl h)⁻¹) * (inl g)⁻¹ by
      simp only [map_mul, mul_inv_rev, mul_assoc])

end LeftConjClass

end SemidirectProduct

namespace TopCat

variable (k : Type u) [Field k] (G : Type v) [Group G] [TopologicalSpace G] (X : TopCat.{u})
  [MulAction G X]

/-- A `G`-equivariant local system on a `G`-space `X`: a local system `E` of `k`-vector spaces
with linear maps `E_x → E_{g x}` forming an action of `G` on `Σ x, E_x` over the action on `X`,
and locally induced by sections jointly in `(g, x)`: near `(g₀, x₀)` the germs of a section at
`x` go to the germs of one section at `g x` (the action `G × Σ x, E_x → Σ x, E_x` is
continuous for the étale topology, i.e. an isomorphism `a*E ≅ pr₂*E` on `G × X` with the cocycle
condition).
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered (p. 123).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
structure EquivariantLocalSystem extends LocalSystem k X where
  /-- The action on stalks, `E_x → E_{g x}`. -/
  stalkMap (g : G) (x : X) : sheaf.presheaf.stalk x →ₗ[k] sheaf.presheaf.stalk (g • x)
  /-- The identity acts trivially. -/
  stalkMap_one (x : X) (v : sheaf.presheaf.stalk x) :
    (⟨(1 : G) • x, stalkMap 1 x v⟩ : Σ y : X, sheaf.presheaf.stalk y) = ⟨x, v⟩
  /-- `g h` acts as `h` followed by `g`. -/
  stalkMap_mul (g h : G) (x : X) (v : sheaf.presheaf.stalk x) :
    (⟨(g * h) • x, stalkMap (g * h) x v⟩ : Σ y : X, sheaf.presheaf.stalk y) =
      ⟨g • h • x, stalkMap g (h • x) (stalkMap h x v)⟩
  /-- Near every `(g₀, x₀)`, the images of the germs of a section are the germs of a section. -/
  locallyInduced (U : Opens X) (s : sheaf.presheaf.obj (op U)) (g₀ : G) (x₀ : X) (hx₀ : x₀ ∈ U) :
    ∃ (V : Opens X) (t : sheaf.presheaf.obj (op V)), ∃ W ∈ 𝓝 (g₀, x₀),
      ∀ p ∈ W, ∃ (hU : p.2 ∈ U) (hV : p.1 • p.2 ∈ V),
        stalkMap p.1 p.2 ((sheaf.presheaf.germ U p.2 hU).hom s) =
          (sheaf.presheaf.germ V (p.1 • p.2) hV).hom t

namespace EquivariantLocalSystem

variable {k G X} (E : EquivariantLocalSystem k G X)

/-- A family of subspaces `W_x ⊆ E_x` is an equivariant sub-local-system of `E`: it is stable
under the action, locally spanned by sections of `E` whose germs lie in `W`, and of locally
constant rank (so that it is a locally constant subsheaf of `E`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered (p. 123).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
structure IsSubLocalSystem (W : ∀ x : X, Submodule k (E.sheaf.presheaf.stalk x)) : Prop where
  smul_mem (g : G) (x : X) (v : E.sheaf.presheaf.stalk x) : v ∈ W x → E.stalkMap g x v ∈ W (g • x)
  exists_section (x : X) (v : E.sheaf.presheaf.stalk x) : v ∈ W x →
    ∃ (U : Opens X) (hx : x ∈ U) (s : E.sheaf.presheaf.obj (op U)),
      (E.sheaf.presheaf.germ U x hx).hom s = v ∧
        ∀ (y : X) (hy : y ∈ U), (E.sheaf.presheaf.germ U y hy).hom s ∈ W y
  finrank_eventually (x : X) : ∀ᶠ y in 𝓝 x, Module.finrank k (W y) = Module.finrank k (W x)

/-- `E` is irreducible: it is nonzero (some stalk is nonzero) and its only equivariant
sub-local-systems are `0` and `E`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered (p. 123).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
def IsIrreducible : Prop :=
  (∃ x : X, Nontrivial (E.sheaf.presheaf.stalk x)) ∧
    ∀ W, E.IsSubLocalSystem W → (∀ x, W x = ⊥) ∨ ∀ x, W x = ⊤

/-- An isomorphism of `G`-equivariant local systems: an isomorphism of sheaves whose stalk maps
intertwine the actions of `G`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered (p. 123).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
structure Iso (E E' : EquivariantLocalSystem k G X) where
  /-- The isomorphism of underlying sheaves. -/
  iso : E.sheaf ≅ E'.sheaf
  /-- Its stalk maps commute with the actions. -/
  stalkMap_comm (g : G) (x : X) (v : E.sheaf.presheaf.stalk x) :
    ((Presheaf.stalkFunctor _ (g • x)).map ((sheafToPresheaf _ _).map iso.hom)).hom
        (E.stalkMap g x v) =
      E'.stalkMap g x (((Presheaf.stalkFunctor _ x).map ((sheafToPresheaf _ _).map iso.hom)).hom v)

end EquivariantLocalSystem

end TopCat

namespace SemidirectProduct

variable (k : Type u) [Field k] {G A : Type u} [Group G] [TopologicalSpace G] [Group A]
  (φ : A →* MulAut G)

/-- Lusztig's set `𝒥`: the pairs `(C, E)` with `C` a `G`-conjugacy class (`LeftConjClass φ`)
and `E` an irreducible `G`-equivariant local system on `C`, `E` taken up to isomorphism.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered (p. 123).
Catalogue: rt-con-dual-group-g-set-equivariant-local-systems-conjugacy-classes. -/
abbrev LusztigSet : Type _ :=
  Σ C : LeftConjClass φ,
    Quot fun E E' : {E : TopCat.EquivariantLocalSystem k G C.space // E.IsIrreducible} =>
      Nonempty (E.1.Iso E'.1)

end SemidirectProduct
