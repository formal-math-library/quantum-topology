/-
Floer's excision surgery along a pair of tori for links with an arc system in 3-manifolds.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Canon.Manifold.ChartFrame

/-!
# Excision along tori: the geometry

A twisted link is a closed oriented 3-manifold, connected or not, with a link and a compact
1-manifold `ω` with boundary on the link.  An excision along tori relates two twisted links: each
has a pair of disjoint oriented tori with collars, parametrised by one torus, and cutting the first
along its tori and regluing crosswise gives the second.  The common parametrisation is the gluing
map `h` between the two tori.

## Main definitions

* `FarTopology.Excision.TwistedLink`: the triples `(Y, K, ω)`.
* `FarTopology.Excision.TorusExcision`: the passage from `(Y, K, ω)` to `(Y', K', ω')`, with
  `FarTopology.Excision.TorusExcision.symm` for the passage back.
* `FarTopology.Excision.TorusExcision.IsNonIntegralAway`: the hypothesis on the components that
  miss the tori.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace FarTopology.Excision

/-- A triple `(Y, K, ω)`: a closed oriented smooth 3-manifold, which may be disconnected or empty,
a link `K` in it and a compact 1-manifold `ω` with boundary on `K`, meeting `K` only at its ends
and not tangent to it there.  It fixes the singular bundle data whose second Stiefel-Whitney
class is dual to `ω`.

See more: kronheimer-mrowka-unknot-detector p.66 ; kronheimer-mrowka-unknot-detector p.70
Convention: components of `K` are unoriented and `K`, `ω` may be empty; no non-integral condition is part of the triple, it is a hypothesis where needed. -/
structure TwistedLink where
  /-- The 3-manifold. -/
  Y : Type
  [topologicalSpace : TopologicalSpace Y]
  [t2Space : T2Space Y]
  [compactSpace : CompactSpace Y]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [isManifold : IsManifold (𝓡 3) ∞ Y]
  /-- Its orientation. -/
  orientation : Manifold.Orientation (𝓡 3) Y
  /-- The link. -/
  link : Set Y
  /-- The 1-manifold `ω`. -/
  curve : Set Y
  /-- `K` is a smooth link. -/
  isSmoothLink : InstantonFloer.IsSmoothLink link
  /-- `ω` is a compact 1-manifold with boundary on `K`. -/
  isLinkLocus : InstantonFloer.IsLinkLocus link curve

instance (X : TwistedLink) : TopologicalSpace X.Y := X.topologicalSpace

instance (X : TwistedLink) : T2Space X.Y := X.t2Space

instance (X : TwistedLink) : CompactSpace X.Y := X.compactSpace

instance (X : TwistedLink) : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X.Y := X.chartedSpace

instance (X : TwistedLink) : IsManifold (𝓡 3) ∞ X.Y := X.isManifold

/-- The standard torus times the line, the domain of the collars of the tori. -/
abbrev TorusLine : Type := (Circle × Circle) × ℝ

/-- The angles and the height as coordinates on the standard torus times the line. -/
def torusCoord (q : EuclideanSpace ℝ (Fin 3)) : TorusLine :=
  ((Circle.exp (q 0), Circle.exp (q 1)), q 2)

/-- The map `c` carries the orientation of the torus followed by the line to that of `X`: at every
point the derivatives along the two angles and the height form a positive basis. -/
def IsPositiveCollar (X : TwistedLink) (c : TorusLine → X.Y) : Prop :=
  ∀ q, Manifold.frameSign (X.orientation.toFun (c (torusCoord q))) (fun k =>
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (c ∘ torusCoord) q
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1

/-- The two tori at height zero of a pair of collars. -/
def coreTori {Y : Type} (c : Fin 2 → TorusLine → Y) : Set Y :=
  ⋃ i, range fun p => c i (p, 0)

/-- The maps `c 0`, `c 1` are disjoint smooth positive collars of two tori in `X` which miss the
link and in which `ω` consists of the lines through the points of `F`. -/
def IsCollarPair (X : TwistedLink) (F : Finset (Circle × Circle))
    (c : Fin 2 → TorusLine → X.Y) : Prop :=
  (∀ i, IsOpenEmbedding (c i) ∧
      ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (c i) ∧ IsPositiveCollar X (c i) ∧
      Disjoint (range (c i)) X.link ∧ c i ⁻¹' X.curve = (F : Set (Circle × Circle)) ×ˢ univ) ∧
    Disjoint (range (c 0)) (range (c 1))

/-- An excision along tori from `(Y, K, ω)` to `(Y', K', ω')`.  The collars give oriented tori
`T₁`, `T₂` in `Y` and `T'₁`, `T'₂` in `Y'`, all parametrised by the standard torus, so that
`h : T₁ → T₂` is the identity of the parameters; `ω` crosses each torus in the points `feet`,
an odd number, and `h` matches them.  The map `cut` is an orientation preserving diffeomorphism of
the complements of the tori.  It carries the negative side of `Tᵢ` to that of `T'ᵢ` and the
positive side of `Tᵢ` to the positive side of the other torus `T'` of the pair, so that `Y'` is
`Y` cut along the tori and reglued by `h` respecting boundary orientations; and it carries `K` to
`K'` and `ω` to `ω'` off the tori.

See more: kronheimer-mrowka-unknot-detector p.69 ; kronheimer-mrowka-unknot-detector p.70
Convention: collars, and the inverse `uncut` of `cut`, are part of the data, with `ω` straight in the collars; every pair of tori with `ω` transverse and matched by an orientation preserving `h` has such collars up to isotopy of `ω`. -/
structure TorusExcision (X X' : TwistedLink) where
  /-- The points of the standard torus where `ω` crosses. -/
  feet : Finset (Circle × Circle)
  /-- The collars of `T₁`, `T₂`. -/
  collar : Fin 2 → TorusLine → X.Y
  /-- The collars of `T'₁`, `T'₂`. -/
  collar' : Fin 2 → TorusLine → X'.Y
  /-- The identification of the complements of the tori. -/
  cut : X.Y → X'.Y
  /-- Its inverse. -/
  uncut : X'.Y → X.Y
  /-- `ω` crosses each torus an odd number of times. -/
  odd_feet : Odd feet.card
  /-- The collars in `Y`. -/
  isCollarPair : IsCollarPair X feet collar
  /-- The collars in `Y'`. -/
  isCollarPair' : IsCollarPair X' feet collar'
  /-- The identification is smooth. -/
  contMDiffOn_cut : ContMDiffOn (𝓡 3) (𝓡 3) ∞ cut (coreTori collar)ᶜ
  /-- So is its inverse. -/
  contMDiffOn_uncut : ContMDiffOn (𝓡 3) (𝓡 3) ∞ uncut (coreTori collar')ᶜ
  /-- It avoids the new tori. -/
  mapsTo_cut : MapsTo cut (coreTori collar)ᶜ (coreTori collar')ᶜ
  /-- The inverse avoids the old tori. -/
  mapsTo_uncut : MapsTo uncut (coreTori collar')ᶜ (coreTori collar)ᶜ
  /-- The two maps are inverse on one side. -/
  uncut_cut : ∀ y ∉ coreTori collar, uncut (cut y) = y
  /-- And on the other. -/
  cut_uncut : ∀ y ∉ coreTori collar', cut (uncut y) = y
  /-- The identification preserves orientation. -/
  preserves_cut : ∀ y ∉ coreTori collar,
    X.orientation.PreservesAt X'.orientation cut y
  /-- So does its inverse. -/
  preserves_uncut : ∀ y ∉ coreTori collar',
    X'.orientation.PreservesAt X.orientation uncut y
  /-- Negative sides keep their torus. -/
  cut_neg : ∀ i p s, s < 0 → cut (collar i (p, s)) = collar' i (p, s)
  /-- Positive sides change to the other torus. -/
  cut_pos : ∀ i p s, 0 < s → cut (collar i (p, s)) = collar' i.rev (p, s)
  /-- The link is carried to the new link. -/
  image_link : cut '' X.link = X'.link
  /-- The 1-manifold is carried to the new one. -/
  cut_mem_curve_iff : ∀ y ∉ coreTori collar, cut y ∈ X'.curve ↔ y ∈ X.curve

/-- The two tori of a pair of collars miss the link. -/
theorem IsCollarPair.notMem_coreTori_of_mem_link {X : TwistedLink}
    {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y} (h : IsCollarPair X F c)
    {y : X.Y} (hy : y ∈ X.link) : y ∉ coreTori c := by
  rintro hT
  obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hT
  exact disjoint_left.1 (h.1 i).2.2.2.1 ⟨(p, 0), rfl⟩ hy

/-- A point of a collar at nonzero height is off the two tori. -/
theorem IsCollarPair.notMem_coreTori {X : TwistedLink} {F : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → X.Y} (h : IsCollarPair X F c) (i : Fin 2) (p : Circle × Circle)
    {s : ℝ} (hs : s ≠ 0) : c i (p, s) ∉ coreTori c := by
  rintro hT
  obtain ⟨j, q, hq⟩ := mem_iUnion.1 hT
  by_cases hij : j = i
  · subst hij
    exact hs (congrArg Prod.snd ((h.1 j).1.injective hq)).symm
  · have key : Disjoint (range (c j)) (range (c i)) := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h.2.symm
      · exact h.2
      · exact absurd rfl hij
    exact disjoint_left.1 key ⟨_, rfl⟩ ⟨(p, s), hq.symm⟩

namespace TorusExcision

variable {X X' : TwistedLink} (D : TorusExcision X X')

/-- The union of the tori `T₁` and `T₂`, whose dual classes span the group `φ`.

See more: kronheimer-mrowka-unknot-detector p.70 -/
def tori : Set X.Y := coreTori D.collar

/-- The excision back, from `(Y', K', ω')` to `(Y, K, ω)`.

See more: kronheimer-mrowka-unknot-detector p.71
Convention: the same parameters and collars, with the two identifications exchanged. -/
def symm : TorusExcision X' X where
  feet := D.feet
  collar := D.collar'
  collar' := D.collar
  cut := D.uncut
  uncut := D.cut
  odd_feet := D.odd_feet
  isCollarPair := D.isCollarPair'
  isCollarPair' := D.isCollarPair
  contMDiffOn_cut := D.contMDiffOn_uncut
  contMDiffOn_uncut := D.contMDiffOn_cut
  mapsTo_cut := D.mapsTo_uncut
  mapsTo_uncut := D.mapsTo_cut
  uncut_cut := D.cut_uncut
  cut_uncut := D.uncut_cut
  preserves_cut := D.preserves_uncut
  preserves_uncut := D.preserves_cut
  cut_neg i p s hs := by
    rw [← D.cut_neg i p s hs, D.uncut_cut _ (D.isCollarPair.notMem_coreTori i p hs.ne)]
  cut_pos i p s hs := by
    have h := D.cut_pos i.rev p s hs
    rw [Fin.rev_rev] at h
    rw [← h, D.uncut_cut _ (D.isCollarPair.notMem_coreTori i.rev p hs.ne')]
  image_link := by
    rw [← D.image_link, image_image]
    refine (image_congr fun y hy => ?_).trans (image_id X.link)
    exact D.uncut_cut y (D.isCollarPair.notMem_coreTori_of_mem_link hy)
  cut_mem_curve_iff y hy := by
    rw [← D.cut_mem_curve_iff _ (D.mapsTo_uncut hy), D.cut_uncut y hy]

/-- Each component of `Y` that misses both tori satisfies the non-integral condition: it contains
a closed oriented surface that meets `K` transversely in an odd number of points, or misses `K`
and meets `ω` transversely in an odd number of points.

See more: kronheimer-mrowka-unknot-detector p.70 ; kronheimer-mrowka-unknot-detector p.29
Convention: the surface may be disconnected, and an orientation of it is only asked to exist, as only intersection numbers modulo two enter. -/
def IsNonIntegralAway : Prop :=
  ∀ y, Disjoint (connectedComponent y) D.tori → ∃ S ⊆ connectedComponent y,
    (∃ F, InstantonFloer.IsTransverseSurface X.link S F ∧ Odd F.card) ∨
      Disjoint S X.link ∧ ∃ G, InstantonFloer.IsTransverseSurface X.curve S G ∧ Odd G.card

end TorusExcision

end FarTopology.Excision
