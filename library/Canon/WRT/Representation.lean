/-
The Witten–Reshetikhin–Turaev representation of the skein algebra of a surface on the space of
a Heegaard splitting.
-/
import Canon.WRT.BHMVSpace

/-!
# The Witten–Reshetikhin–Turaev representation

Let `s` be a Heegaard splitting of the 3-sphere along a closed oriented surface `F`.  The skein
module of the first handlebody is a left module over the skein algebra of `F`: a skein of a
collar of the boundary is pushed into the handlebody and stacked onto a skein of the handlebody.
The kernel of the Hopf pairing is a submodule, so the action passes to the quotient
`WRT.BHMVSpace s R A`, the space of the surface.  The resulting homomorphism of algebras from
the skein algebra of `F` to the endomorphisms of the space is the Witten–Reshetikhin–Turaev
representation.

## Main definitions

* `WRT.IsRepresentation s R A ρ`: the homomorphism of algebras `ρ` is the
  Witten–Reshetikhin–Turaev representation of the skein algebra of `F` on the space of `s`.
-/

open scoped Manifold ContDiff

namespace WRT

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The homomorphism of algebras `ρ`, from the skein algebra of the surface `F` to the
endomorphisms of the space `V = WRT.BHMVSpace s R A` of a Heegaard splitting `s` of genus `g` of
the 3-sphere along `F`, is the Witten–Reshetikhin–Turaev representation: it is the action of the
skein algebra of `F` on the skein module of the first handlebody, passed to the quotient.  The
action is a bilinear map `act`, written `α · x`, which makes the skein module of the first
handlebody a left module over the skein algebra: the unit acts as the identity and a product
`α β` acts as `β` followed by `α`.  On framed links it pushes a link of the collar into the
handlebody and stacks it onto a link of the handlebody: the class of a framed link `L` of the
thickened surface times the class of a framed link `L'` of the handlebody which does not meet
the collar is the class of `i(L) ∪ L'`, where `i` embeds the thickened surface onto the collar.
The representation is then given by `ρ(α)[x] = [α · x]` for every skein `α` of the surface and
every skein `x` of the first handlebody, where `[x]` is the class of `x` in `V`, the skein module
of the first handlebody divided by the kernel of the Hopf pairing with the second handlebody.
There is exactly one such action (`WRT.HeegaardSplitting.existsUnique_collarAction`), and
exactly one homomorphism of algebras has this property
(`WRT.HeegaardSplitting.existsUnique_isRepresentation`); its values are the operators
`WRT.skeinOperator s R A α`.

See more: korinman-stated-skein-survey p.39
See more: korinman-stated-skein-survey p.38
Convention: the handlebody, its collar and the Heegaard splitting of the 3-sphere are those of `s`, any splitting of genus `g` along `F`; the module product is given by its values on framed links off the collar; any commutative ring and unit `A`, the source having `ℂ` and a root of unity of odd order. -/
def IsRepresentation [T2Space F] (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ)
    (ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (BHMVSpace s R A)) : Prop :=
  ∃ act : SkeinAlgebra oF R A →ₗ[R] SkeinModule s.lowerOrientation R A →ₗ[R]
      SkeinModule s.lowerOrientation R A,
    (∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L' K : FramedLink (𝓡 3) s.lower),
      Disjoint (Set.range s.collar) (L' : Set s.lower) →
      (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L' : Set s.lower) →
        act (SkeinModule.mk (thickenedOrientation oF) R A L)
          (SkeinModule.mk s.lowerOrientation R A L') = SkeinModule.mk s.lowerOrientation R A K) ∧
    (∀ x : SkeinModule s.lowerOrientation R A, act 1 x = x) ∧
    (∀ (α β : SkeinAlgebra oF R A) (x : SkeinModule s.lowerOrientation R A),
      act (α * β) x = act α (act β x)) ∧
    ∀ (α : SkeinAlgebra oF R A) (x : SkeinModule s.lowerOrientation R A),
      ρ α (BHMVSpace.mk s R A x) = BHMVSpace.mk s R A (act α x)

end WRT
