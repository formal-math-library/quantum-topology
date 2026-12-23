/-
The projective representation of the mapping class group on the vector spaces of the theory of
Blanchet, Habegger, Masbaum and Vogel.
-/
import Canon.Lemmas.FurtherNotions.QuantumAction.Squeeze
import Canon.WRT.QuantumRepresentation.MappingCylinder

/-!
# The mapping class group on the vector spaces of the theory

The theory of Blanchet, Habegger, Masbaum and Vogel of index `p` at a primitive `2p`-th root of
unity `A` attaches a vector space `V_p(S)` to every closed oriented surface `S`.  The index
`p = 2k` with `k ≥ 2` is the theory of `SU(2)` at level `k - 2`, and an odd index `p ≥ 3` is that of
`SO(3)`.  The mapping class group of `S` acts on `V_p(S)` up to nonzero scalars: a mapping class
goes to the class of the automorphism that the theory attaches to its mapping cylinder.

A framed link in the thickened surface `S × ℝ` acts on `V_p(S)` as well, by the linear map that the
theory attaches to the cylinder over `S` with this link, and this is an action of the skein algebra
of `S`.  If `S` is the surface of a Heegaard splitting of the 3-sphere, the links in the first
handlebody give vectors of `V_p(S)`, those of the closed handlebody with a link in it.

Nothing here refers to the description of the representation by operators of links, which is
`WRT.IsQuantumRepresentation`.

## Main definitions

* `ComparisonTheorems.QuantumRepresentation.IsTheoryRepresentation p A S ρ`: the homomorphism `ρ` is the
  projective representation of the mapping class group of `S` on `V_p(S)`.
* `ComparisonTheorems.QuantumRepresentation.IsCurveOperator p A S f U`: the endomorphism `U` of `V_p(S)`
  is the operator of the element `f` of the skein algebra of `S`.
* `ComparisonTheorems.QuantumRepresentation.IsHandlebodyVector p A s L x`: the element `x` of `V_p(S)` is
  the vector of the first handlebody of the splitting `s` with the framed link `L` in it.
-/

open scoped Manifold ContDiff
open BordismB Skein WRT

noncomputable section

namespace ComparisonTheorems.QuantumRepresentation

section Theory

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (v : ∀ {S E : ExtendedSurface} [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S),
    FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → V S)

/-- Let a theory have a space `V S` for every extended surface `S` and a vector `v M L` in it for
every 3-manifold `M` with boundary `S` and framed link `L` in `M`.  The homomorphism `ρ` from the
mapping class group of the surface of `S` to the automorphisms of `V S` modulo their centre is **the
action by mapping cylinders**: it sends the class of every orientation-preserving diffeomorphism `f`
to the class of an automorphism which is the operator of the mapping cylinder of `f`. -/
def IsMappingClassAction (S : ExtendedSurface)
    (ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (V S ≃ₗ[ℂ] V S) ⧸ Subgroup.center (V S ≃ₗ[ℂ] V S)) : Prop :=
  ∀ (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
    (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf' : S.surface.orientation.Preserves S.surface.orientation f'),
    (∀ x, f' x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) →
      ∃ T : V S ≃ₗ[ℂ] V S, ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
        FurtherNotions.IsBordismOperator v (ExtendedBordismB.mappingCylinder f' hf') T.toLinearMap

/-- Let a theory have a space `V S` for every extended surface `S` and a vector `v M K` in it for
every 3-manifold `M` with boundary `S` and framed link `K` in `M`.  The linear map `U` is **the
operator that the theory assigns to the bordism** `C` from `S` to `S'` **with a framed link**, whose
set of points is `N`: it carries the vector of every `M` with a link `K` to the vector of every
gluing of `M` and `C` with the union of the two links.  Without a link this is
`FurtherNotions.IsBordismOperator`. -/
def IsLinkedOperator {S S' : ExtendedSurface} (C : ExtendedBordismB S S')
    (N : Set C.toBordismB.carrier) (U : V S →ₗ[ℂ] V S') : Prop :=
  ∀ ⦃E : ExtendedSurface⦄ [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
    (X : ExtendedBordismB E S') (K : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (J : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : C.toBordismB.carrier → X.toBordismB.carrier), M.IsGluing C X j₁ j₂ →
      (J : Set X.toBordismB.carrier) = j₁ '' (K : Set M.toBordismB.carrier) ∪ j₂ '' N →
        U (v M K) = v X J

/-- Let a theory have a space `V S` for every extended surface `S` and a vector `v M K` in it for
every 3-manifold `M` with boundary `S` and framed link `K` in `M`.  The endomorphism `U` of `V S` is
**the operator of the element** `f` **of the skein algebra** of the thickened surface `S × ℝ`: the
image of `f` under a representation of this algebra on `V S` in which every framed link `L` acts by
the operator that the theory assigns to the cylinder `[0, 1] × S` with the link `L` in it.  The
thickened surface is the interior of the cylinder by `(x, t) ↦ (σ(t), x)` for the logistic function
`σ`, an increasing diffeomorphism from the line to the open segment. -/
def IsSkeinOperator {A : ℂˣ} (S : ExtendedSurface)
    (f : SkeinModule (thickenedOrientation S.surface.orientation) ℂ A) (U : Module.End ℂ (V S)) :
    Prop :=
  ∃ R : SkeinModule (thickenedOrientation S.surface.orientation) ℂ A →ₐ[ℂ] Module.End ℂ (V S),
    (∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ),
      IsLinkedOperator v (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
        (FurtherNotions.QuantumAction.squeeze S.surface '' (L : Set (S.surface.carrier × ℝ)))
        (R (SkeinModule.mk _ ℂ A L))) ∧
      U = R f

/-- Let a theory have a space `V S` for every extended surface `S` and a vector `v M K` in it for
every 3-manifold `M` with boundary `S` and framed link `K` in `M`, and let the surface of `S` split
the 3-sphere into two handlebodies.  The element `x` of `V S` is **the vector of the first
handlebody** with the framed link `L` in it: the vector of the closed handlebody, of weight zero,
with this link. -/
def IsFirstHandlebodyVector {S : ExtendedSurface} {g : ℕ}
    (s : HeegaardSplitting S.surface.orientation g) (L : FramedLink (𝓡 3) s.lower) (x : V S) :
    Prop :=
  ∃ (H : BordismB (ClosedOrientedManifold.empty 2) S.surface)
    (j : H.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (K : FramedLink (𝓡∂ (2 + 1)) H.carrier),
    FurtherNotions.IsFirstHandlebody s (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) H j ∧
      j '' (K : Set H.carrier) = Subtype.val '' (L : Set s.lower) ∧
      x = v (E := ExtendedSurface.empty) ⟨H, 0⟩ K

end Theory

variable (p : ℕ) (A : ℂˣ)

/-- Let `p ≥ 3` and let `A` be a primitive `2p`-th root of unity.  The homomorphism `ρ` from the
mapping class group of the closed oriented surface `S` to the linear automorphisms of the space
`V_p(S)` of the theory of Blanchet, Habegger, Masbaum and Vogel, modulo their centre, the nonzero
scalars, is **the projective representation of the theory**: it sends the class of every
orientation-preserving diffeomorphism `f` to the class of the automorphism that the theory attaches
to the mapping cylinder of `f`.  For `p = 2k` with `k ≥ 2` this is the representation `ρ_k` of the
theory of `SU(2)` at level `k - 2`, and for odd `p` it is that of the theory of `SO(3)`.

See more: standard textbooks
See more: detcherry-kalfagianni-gromov-norm p.10
See more: detcherry-kalfagianni-gromov-norm p.9
Convention: p is the index of the theory, p = 2k for SU(2) and p = r odd for SO(3); as for `StateSpace`, S carries a Lagrangian subspace of its cohomology and a mapping cylinder has weight zero: other choices change the operators by nonzero scalars alone. -/
def IsTheoryRepresentation (S : ExtendedSurface)
    (ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸
        Subgroup.center (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S)) : Prop :=
  3 ≤ p ∧ IsPrimitiveRoot A (2 * p) ∧ IsMappingClassAction (StateSpace.mk p A) S ρ

/-- Let `p ≥ 3` and let `A` be a primitive `2p`-th root of unity.  The endomorphism `U` of the space
`V_p(S)` is **the curve operator** of the element `f` of the skein algebra of the thickened surface
`S × ℝ` at `A`.  The theory of Blanchet, Habegger, Masbaum and Vogel makes `V_p(S)` a representation
of this algebra, in which a framed link `L` acts by the linear map that the theory attaches to the
cylinder `[0, 1] × S` with the link `L` in it, and `U` is the image of `f`.  For `p = 2k` with
`k ≥ 2` this is the operator `Op_k(f)` of the theory of `SU(2)` at level `k - 2`.

See more: charles-marche-multicurves p.7
See more: charles-marche-multicurves p.7
See more: freedman-walker-wang p.10
Convention: S × ℝ is the thickened surface S × [0, 1], the line running from the incoming end of the cylinder to its outgoing end; f is a skein at the number A, such as the class at A of one over ℂ[A, A⁻¹]; A is any primitive 2p-th root of unity, such as ζ_k for p = 2k; odd p is the SO(3) theory. -/
def IsCurveOperator (S : ExtendedSurface)
    (f : SkeinModule (thickenedOrientation S.surface.orientation) ℂ A)
    (U : Module.End ℂ (StateSpace p A S)) : Prop :=
  3 ≤ p ∧ IsPrimitiveRoot A (2 * p) ∧ IsSkeinOperator (StateSpace.mk p A) S f U

/-- Let the surface `S` split the 3-sphere into two handlebodies.  The element `x` of the space
`V_p(S)` of the theory of Blanchet, Habegger, Masbaum and Vogel is **the vector of the first
handlebody** `H` with the framed link `L` in it.

See more: detcherry-kalfagianni-yang-tv-volume p.7
See more: freedman-walker-wang p.9
Convention: the link lies in the open handlebody and the vector is that of the closed handlebody, whose boundary is S itself, with weight zero. -/
def IsHandlebodyVector {S : ExtendedSurface} {g : ℕ} (s : HeegaardSplitting S.surface.orientation g)
    (L : FramedLink (𝓡 3) s.lower) (x : StateSpace p A S) : Prop :=
  IsFirstHandlebodyVector (StateSpace.mk p A) s L x

end ComparisonTheorems.QuantumRepresentation
