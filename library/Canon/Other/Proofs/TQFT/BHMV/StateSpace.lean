import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.TQFT.BHMV.Collar
import Canon.Other.Proofs.TQFT.BHMV.Handlebody
import Canon.Other.Proofs.TQFT.BHMV.PairingRadical

/-!
# The state spaces of the Kauffman bracket TQFT

For a closed surface that bounds standard handlebodies in space, the Blanchet–Habegger–Masbaum–Vogel
space is the skein module of the handlebodies modulo the skeins that pair to zero with every link
outside them. A skein of the thickened surface acts on it by being added near the boundary, seen
through a collar.

## Main definitions

* `Canon.bhmvStateSpace R A genera`: the space of the surface bounding standard handlebodies of
  the listed genera;
* `Canon.IsTQFTOperator c L T`: `T` is the operator of the framed link `L` of the thickened
  surface, seen through the collar `c`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable (R : Type*) [CommRing R] (A : Rˣ) (genera : List ℕ)

/-- The orientation of the standard handlebodies as open subsets of oriented space.

-/
def standardHandlebodyOrientation :
    ManifoldOrientation (𝓡 3) (standardHandlebodyUnion genera) :=
  (standardOrientation 3).restrict _

/-- The inclusion of the standard handlebodies in space preserves orientation. -/
lemma isOrientationPreserving_standardHandlebodyOrientation :
    IsOrientationPreserving (standardHandlebodyOrientation genera) (standardOrientation 3)
      (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)) :=
  (standardOrientation 3).isOrientationPreserving_restrict _

/-- The Blanchet–Habegger–Masbaum–Vogel space of the surface bounding standard handlebodies of
the listed genera, at the value `A`: the skein module of the open handlebodies modulo the
classes whose union with every framed link in their complement in space is zero.

-/
abbrev bhmvStateSpace : Type _ :=
  SkeinModule (standardHandlebodyOrientation genera) R A ⧸
    pairingRadical R A (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera)

variable {genera} in
/-- The vector of the state space given by a framed link in the handlebodies.
-/
def bhmvStateSpace.vector (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    bhmvStateSpace R A genera :=
  Submodule.Quotient.mk (SkeinModule.mk (standardHandlebodyOrientation genera) R A L)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {genera} {R A} {c : F × openUnitInterval → standardHandlebodyUnion genera}

/-- The operator that a framed link `L` of the thickened surface induces on the state space
through a boundary collar `c`: whenever `L` lies above a height and a link `K` of the handlebodies
misses the collar from that height upwards, the vector of `K` goes to the vector of the union of
`K` and the image of `L`.

-/
def IsTQFTOperator (hc : IsBoundaryCollar oP (standardHandlebodyOrientation genera) c)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (T : Module.End R (bhmvStateSpace R A genera)) : Prop :=
  ∀ (a : openUnitInterval) (K : FramedLink (𝓡 3) (standardHandlebodyUnion genera)),
    L.image ⊆ univ ×ˢ Ioi a → Disjoint K.image (c '' (univ ×ˢ Ici a)) →
    ∀ h : Disjoint (L.map hc.contMDiff hc.injective hc.injective_mfderiv).image K.image,
      T (bhmvStateSpace.vector R A K) =
        bhmvStateSpace.vector R A ((L.map hc.contMDiff hc.injective hc.injective_mfderiv).union K h)

end Canon
