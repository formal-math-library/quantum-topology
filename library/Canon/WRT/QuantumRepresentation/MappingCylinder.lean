/-
The projective representation of the mapping class group in the theory of Blanchet, Habegger,
Masbaum and Vogel, by mapping cylinders.
-/
import Canon.WRT.BHMVSpace
import Canon.WRT.TQFT
import Canon.Surface.MappingClassGroup
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Mapping classes act by their mapping cylinders

Let `r` be an odd integer and `A` a primitive `2r`-th root of unity.  The theory of Blanchet,
Habegger, Masbaum and Vogel of index `r` at `A`, the theory of `SO(3)`, carries a projective
representation of the mapping class group of a closed oriented surface `F` on the space of `F`: a
mapping class acts by the operator of its mapping cylinder.

Here `F` is the surface of a Heegaard splitting of the 3-sphere, and its space is the skein module
of the first handlebody divided by the kernel of the Hopf pairing.  A framed link of the handlebody
stands for the vector of the theory given by the closed handlebody with this link.  This identifies
the space with that of the theory, and so the operators of mapping cylinders act on it.

For every splitting and every odd `r ≥ 3` there is exactly one such representation, by
`FurtherNotions.QuantumAction.existsUnique_isBHMVRepresentation`, and it is the one whose lifts carry
the operator of every framed link of `F × ℝ` to the operator of its image, by
`FurtherNotions.QuantumAction.isBHMVRepresentation_iff`.

## Main definitions

* `FurtherNotions.IsBordismOperator v C U`: the operator that a theory assigns to a bordism.
* `FurtherNotions.IsFirstHandlebody s e H j`: the closed first handlebody `H` of a splitting as a
  bordism.
* `FurtherNotions.IsSplittingRepresentation s w v ρ`: the mapping class group acts on the space of a
  splitting by the operators of a theory.
* `FurtherNotions.IsBHMVRepresentation s r A ρ`: the homomorphism `ρ` is the quantum representation on
  `WRT.BHMVSpace s ℂ A`.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace FurtherNotions

open Skein WRT

/-- Let a theory have a space `V S` for every extended surface `S` and a vector `v M L` in it for
every 3-manifold `M` with boundary `S` and framed link `L` in `M`.  The linear map `U` is **the
operator that the theory assigns to the bordism** `C` from `S` to `S'`: it carries the vector of
every `M` with a link to the vector of every gluing of `M` and `C` with the same link. -/
def IsBordismOperator {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)]
    [∀ S, Module ℂ (V S)]
    (v : ∀ {S E : ExtendedSurface} [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S),
      FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → V S)
    {S S' : ExtendedSurface} (C : ExtendedBordismB S S') (U : V S →ₗ[ℂ] V S') : Prop :=
  ∀ {E : ExtendedSurface} [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
    (X : ExtendedBordismB E S') (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (K : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : C.toBordismB.carrier → X.toBordismB.carrier), M.IsGluing C X j₁ j₂ →
      (K : Set X.toBordismB.carrier) = j₁ '' (L : Set M.toBordismB.carrier) → U (v M L) = v X K

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The bordism `H` from the empty surface to `S` is the closed **first handlebody** of the Heegaard
splitting `s`: the map `j` embeds it in the sphere, smoothly and with its orientation, as the
complement of the interior of the second handlebody, and on the boundary this is the inverse of the
orientation-preserving diffeomorphism `e` from the splitting surface to `S`. -/
def IsFirstHandlebody (s : HeegaardSplitting oF g) {S : ClosedOrientedManifold 2}
    (e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier) (H : BordismB (ClosedOrientedManifold.empty 2) S)
    (j : H.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  oF.Preserves S.orientation e ∧ ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ j ∧ Function.Injective j ∧
    H.orientation.Preserves s.orientation j ∧
    Set.range j = (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∧
    ∀ x, j (H.outEnd (e x)) = s.bicollar (x, 0)

/-- Let `v M L` be vectors of spaces `V S` for the 3-manifolds `M` with boundary an extended surface
`S` and framed links `L` in `M`, as in a topological quantum field theory, and let `w L` be vectors
of a space `W` for the framed links `L` of the first handlebody of the splitting `s`.  The
homomorphism `ρ` is **the action of the theory on `W`**: whenever `e` identifies the splitting
surface `F` with `S` and `H` is the closed first handlebody, some isomorphism `Θ` of `W` with `V S`
carries the vector `w L` of every link to the vector of `H` with this link, and for every
orientation-preserving diffeomorphism `f` of `F`, which is `f'` on `S`, it carries an automorphism
`T` of the class `ρ [f]` to the operator of the mapping cylinder of `f'`. -/
def IsSplittingRepresentation (s : HeegaardSplitting oF g) {W : Type*} [AddCommGroup W]
    [Module ℂ W] (w : FramedLink (𝓡 3) s.lower → W) {V : ExtendedSurface → Type*}
    [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
    (v : ∀ {S E : ExtendedSurface} [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S),
      FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → V S)
    (ρ : Surface.Mod oF (∅ : Set F) →* (W ≃ₗ[ℂ] W) ⧸ Subgroup.center (W ≃ₗ[ℂ] W)) : Prop :=
  ∀ (S : ExtendedSurface) (e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier)
    (H : ExtendedBordismB ExtendedSurface.empty S)
    (j : H.toBordismB.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    IsFirstHandlebody s e H.toBordismB j →
      ∃ Θ : W ≃ₗ[ℂ] V S,
        (∀ (L : FramedLink (𝓡 3) s.lower) (K : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
          j '' (K : Set H.toBordismB.carrier) = Subtype.val '' (L : Set s.lower) →
            Θ (w L) = v H K) ∧
        ∀ (f : Surface.diffeoGroup oF (∅ : Set F))
          (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
          (hf' : S.surface.orientation.Preserves S.surface.orientation f'),
          (∀ x, f' (e x) = e ((f : F ≃ₜ F) x)) →
            ∃ T : W ≃ₗ[ℂ] W, ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
              IsBordismOperator v (ExtendedBordismB.mappingCylinder f' hf') (Θ.conj T.toLinearMap)

/-- Let `r` be odd and `A` a primitive `2r`-th root of unity.  The homomorphism `ρ` from the mapping
class group of `F` to the linear automorphisms of the space of the Heegaard splitting `s` modulo
their centre, the nonzero scalars, is the **quantum representation** of the theory of `SO(3)` of
index `r` at `A`: it sends the class of every orientation-preserving diffeomorphism `f` of `F` to
the class of the operator that the theory assigns to the mapping cylinder of `f`.  A framed link `L`
of the first handlebody `H` stands for the vector `Z_r(H, L)` of the space `V_r` of its boundary.
For `r = 1`, where the spaces `V_r` vanish, there is no such `ρ`.

See more: detcherry-kalfagianni-gromov-norm p.10
Convention: V_r(F) is the skein form `BHMVSpace`, on which the vector of the mapping cylinder acts by gluing; surfaces are connected, as usual for mapping class groups. -/
def IsBHMVRepresentation (s : HeegaardSplitting oF g) (r : ℕ) (A : ℂˣ)
    (ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)) : Prop :=
  Odd r ∧ IsPrimitiveRoot A (2 * r) ∧
    IsSplittingRepresentation s (BHMVSpace.ofLink s ℂ A) (StateSpace.mk r A) ρ

end FurtherNotions
