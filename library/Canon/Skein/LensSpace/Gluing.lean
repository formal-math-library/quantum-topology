/-
Lens spaces glued from two solid tori.
-/
import Canon.Lemmas.FurtherNotions.LensSkein.LensQuotient

/-!
# Lens spaces glued from two solid tori

The lens space `L(p, q)` is the union of two solid tori glued along their boundary tori by an
integer matrix `(a p; b q)`, which has determinant `-1` because the gluing map reverses orientation.

The solid tori are taken without boundary, as copies of the thickened annulus `(Circle × ℝ) × ℝ`,
and the torus between them is thickened: it is the complement of the core in either solid torus
(`Skein.Lens.shell`).

## Main definitions

* `FurtherNotions.GluedLensSpace h`: the lens space glued by the matrix `(a p; b q)`, where `h` says
  that the determinant is `-1`, with the inclusions `GluedLensSpace.first h` and
  `GluedLensSpace.second h` of the two solid tori and the orientation
  `GluedLensSpace.orientation h`.
-/

open Function Skein Skein.Lens
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {a b p q : ℤ}

/-- The **lens space** `L(p, q)`, glued from two solid tori by the matrix `(a p; b q)` of
determinant `-1`: the union of two copies of the open solid torus `(Circle × ℝ) × ℝ`, in which the
point `((l, m), t)` of the thickened torus around the core of the first copy is the point
`((l ^ a m ^ p, l ^ b m ^ q), -t)` of the thickened torus around the core of the second.

See more: frohman-gelca-torus p.9
Convention: the solid tori have no boundary and overlap in a thickened torus, which stands for the boundary torus of both; `p = 0` and `q = 0`, which the source leaves out, are allowed. -/
def GluedLensSpace (h : a * q - b * p = -1) : Type :=
  Quot fun x y : (Circle × ℝ) × ℝ ⊕ (Circle × ℝ) × ℝ =>
    ∃ w, x = Sum.inl (shell w) ∧ y = Sum.inr (shell (torusFlipDiffeomorph h w))
deriving TopologicalSpace

namespace GluedLensSpace

variable (h : a * q - b * p = -1)

/-- The map from the disjoint union of the two solid tori onto the lens space. -/
def proj (x : (Circle × ℝ) × ℝ ⊕ (Circle × ℝ) × ℝ) : GluedLensSpace h := Quot.mk _ x

/-- The inclusion of the first solid torus. -/
def first (x : (Circle × ℝ) × ℝ) : GluedLensSpace h := proj h (Sum.inl x)

/-- The inclusion of the second solid torus. -/
def second (x : (Circle × ℝ) × ℝ) : GluedLensSpace h := proj h (Sum.inr x)

/-- The two solid tori cover the lens space. -/
theorem surjective_proj : Surjective (proj h) := Quot.mk_surjective

/-- The map of the two solid tori onto the lens space is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj h) :=
  isLocalHomeomorph_torusQuot h fun _ _ => Iff.rfl

/-- The charts of the lens space are the charts of the two solid tori. -/
instance : ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ) ℝ) (GluedLensSpace h) :=
  (isLocalHomeomorph_proj h).chartedSpace (surjective_proj h)

/-- The gluing of the two solid tori is smooth. -/
theorem hasContMDiffTransitions_proj :
    Manifold.HasContMDiffTransitions (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (proj h) :=
  hasContMDiffTransitions_torusQuot h fun _ _ => Iff.rfl

/-- The lens space is a smooth manifold. -/
instance : IsManifold (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (GluedLensSpace h) :=
  Manifold.isManifold_chartedSpace (isLocalHomeomorph_proj h) (surjective_proj h)
    (hasContMDiffTransitions_proj h)

/-- The lens space is Hausdorff. -/
theorem t2Space : T2Space (GluedLensSpace h) := t2Space_torusQuot h fun _ _ => Iff.rfl

/-- The lens space is compact. -/
theorem compactSpace : CompactSpace (GluedLensSpace h) :=
  compactSpace_torusQuot h fun _ _ => Iff.rfl

instance : T2Space (GluedLensSpace h) := t2Space h

instance : CompactSpace (GluedLensSpace h) := compactSpace h

/-- The lens space has exactly one orientation for which it is the union of the two solid tori. -/
theorem existsUnique_isTorusGluing :
    ∃! o : Manifold.Orientation (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (GluedLensSpace h),
      IsTorusGluing o (first h) (second h) a b p q :=
  existsUnique_isTorusGluing_of_fibres h
    (Manifold.isLocalDiffeomorph_chartedSpace (isLocalHomeomorph_proj h) (surjective_proj h)
      (hasContMDiffTransitions_proj h))
    (surjective_proj h) fun _ _ => quot_mk_eq_iff _ (rel_iff_torusGluing h fun _ _ => Iff.rfl)

/-- The lens space has exactly one orientation for which the inclusions of the two solid tori
preserve orientation. -/
theorem existsUnique_orientation :
    ∃! o : Manifold.Orientation (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (GluedLensSpace h),
      (thickenedOrientation annulusOrientation).Preserves o (first h) ∧
        (thickenedOrientation annulusOrientation).Preserves o (second h) := by
  obtain ⟨o, ho, huniq⟩ := existsUnique_isTorusGluing h
  exact ⟨o, ⟨ho.preserves₁, ho.preserves₂⟩, fun o' ho' =>
    huniq o' { ho with preserves₁ := ho'.1, preserves₂ := ho'.2 }⟩

/-- The orientation of the lens space: the one for which the inclusions of the two solid tori
preserve orientation. -/
def orientation : Manifold.Orientation (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (GluedLensSpace h) :=
  Classical.choose
    (p := fun o => (thickenedOrientation annulusOrientation).Preserves o (first h) ∧
      (thickenedOrientation annulusOrientation).Preserves o (second h))
    (existsUnique_orientation h).exists

/-- The oriented lens space is the union of the two solid tori. -/
theorem isTorusGluing : IsTorusGluing (orientation h) (first h) (second h) a b p q :=
  { (existsUnique_isTorusGluing h).exists.choose_spec with
    preserves₁ := (Classical.choose_spec (existsUnique_orientation h).exists).1
    preserves₂ := (Classical.choose_spec (existsUnique_orientation h).exists).2 }

end GluedLensSpace

end FurtherNotions
