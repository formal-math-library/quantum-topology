import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass
import Canon.Other.Proofs.Manifold.Surface
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure
import Canon.Other.Proofs.Skein.Torus.Orientation

/-!
# Bounding pair maps

A bounding pair of genus `h` on a surface with marked points is a pair of disjoint non-separating
simple closed curves, homologous away from the marked points, which together bound a subsurface
of genus `h`. The curves are given with positively oriented annular neighbourhoods, and the
bounding pair map twists in opposite senses along the two. Those of genus one are Johnson's
generators of the Torelli group.

## Main definitions

* `Canon.AreHomologousLoops`: loops at possibly different points with the same homology class;
* `Canon.IsBoundingPair`: a bounding pair of a given genus;
* `Canon.IsBoundingPair.map`: the bounding pair map, as a diffeomorphism fixing the marked points.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- Two loops, at possibly different base points, are homologous when the Hurewicz maps at their
base points send them to one class in `H₁(X; ℤ)`.


-/
def AreHomologousLoops {X : Type} [TopologicalSpace X] {x y : X} (p : Path x x)
    (q : Path y y) : Prop :=
  hurewiczHom x (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
    hurewiczHom y (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

namespace Band

/-- The core of a band: the image of the axis. -/
def core (e : ℝ × ℝ → M) : Set M :=
  range fun x : ℝ => e (x, 0)

/-- The loop running once along the core of a band that avoids `P`, in the complement of `P`. -/
def coreLoop {e : ℝ × ℝ → M} (he : IsAnnularBand I e) {P : Set M} (hP : Disjoint (range e) P) :
    Path (⟨e (0, 0), disjoint_left.1 hP (mem_range_self _)⟩ : ↥Pᶜ)
      ⟨e (0, 0), disjoint_left.1 hP (mem_range_self _)⟩ where
  toFun t := ⟨e (t, 0), disjoint_left.1 hP (mem_range_self _)⟩
  continuous_toFun := (he.contMDiff.continuous.comp (by fun_prop)).subtype_mk _
  source' := rfl
  target' := Subtype.ext (by simpa using he.periodic 0 0)

end Band

variable [IsManifold I ∞ M] {o : ManifoldOrientation I M} {P : Set M} {h : ℕ} {a b : ℝ × ℝ → M}

/-- A bounding pair of genus `h` on the surface `M` with marked points `P`: two disjoint,
positively oriented bands away from `P`, whose cores are non-separating, are homologous in the
complement of `P`, and together make up the boundary of a compact subsurface of genus `h`, which
lies on the left of the first core and on the right of the second.
A band is turned half round where its direction has to change; on a punctured surface being
homologous in the closed surface alone is not enough.


-/
structure IsBoundingPair (o : ManifoldOrientation I M) (P : Set M) (h : ℕ)
    (a b : ℝ × ℝ → M) : Prop where
  isBand_left : IsAnnularBand I a
  isBand_right : IsAnnularBand I b
  isPositive_left : IsOrientationPreserving Skein.Torus.planeManifoldOrientation o a
  isPositive_right : IsOrientationPreserving Skein.Torus.planeManifoldOrientation o b
  disjoint : Disjoint (range a) (range b)
  disjoint_left_marked : Disjoint (range a) P
  disjoint_right_marked : Disjoint (range b) P
  nonseparating_left : IsPreconnected (Band.core a)ᶜ
  nonseparating_right : IsPreconnected (Band.core b)ᶜ
  homologous : AreHomologousLoops (Band.coreLoop isBand_left disjoint_left_marked)
    (Band.coreLoop isBand_right disjoint_right_marked)
  bounds : ∃ S : Set M, IsSurfaceOfType h 2 S ∧
    Subtype.val '' manifoldBoundary 2 S = Band.core a ∪ Band.core b ∧
    (∀ q, a q ∈ S ↔ 0 ≤ q.2) ∧ ∀ q, b q ∈ S ↔ q.2 ≤ 0

variable [I.Boundaryless] [T2Space M]

/-- The twist along a band away from `P` fixes every point of `P`. -/
lemma Band.twistHomeomorph_mem_markedDiffeomorphismGroup (o : ManifoldOrientation I M)
    {e : ℝ × ℝ → M} (he : IsAnnularBand I e) (hP : Disjoint (range e) P) (n : ℤ) :
    Band.twistHomeomorph he n ∈ markedDiffeomorphismGroup o P := by
  refine ⟨⟨Band.contMDiff_twist he n, Band.contMDiff_twist he (-n)⟩,
    Band.isOrientationPreserving_twist o he n, ?_⟩
  have hfix : ∀ x ∈ P, Band.twistHomeomorph he n x = x := fun x hx =>
    Band.twist_of_notMem (disjoint_right.1 hP hx) n
  exact subset_antisymm (image_subset_iff.2 fun x hx => by rwa [mem_preimage, hfix x hx])
    fun x hx => ⟨x, hx, hfix x hx⟩

/-- The bounding pair map: the twist along the first band composed with the inverse of the twist
along the second.


-/
def IsBoundingPair.map (hab : IsBoundingPair o P h a b) : markedDiffeomorphismGroup o P :=
  ⟨_, Band.twistHomeomorph_mem_markedDiffeomorphismGroup o hab.isBand_left
      hab.disjoint_left_marked 1⟩ *
    ⟨_, Band.twistHomeomorph_mem_markedDiffeomorphismGroup o hab.isBand_right
      hab.disjoint_right_marked (-1)⟩

end Canon

end
