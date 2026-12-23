import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic

/-!
# A cylinder is two cylinders

The identity cylinder of a closed manifold glued to itself, with its diffeomorphism from the
cylinder that absorbs the second copy fibrewise, identical to the inclusions near the two ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Canon.ClosedOrientedManifold

open Canon.Manifold

variable {d : ℕ} (X : ClosedOrientedManifold d)

/-- The identity cylinder. -/
abbrev idCylinder : Bordism X X :=
  Bordism.cylinder (Diffeomorph.refl (𝓡 d) X.carrier ∞) (isOrientationPreserving_id X.orientation)

/-- The two copies of the identity cylinder, glued. -/
abbrev doubleGluing : CollarGluing (𝓡 d) X.carrier (X.carrier × Icc (0 : ℝ) 1)
    (X.carrier × Icc (0 : ℝ) 1) :=
  X.idCylinder.gluing X.idCylinder

theorem isOrientationPreserving_doubleGluing₁ :
    IsOrientationPreserving (-X.collarOrientation) X.cylinderOrientation X.doubleGluing.collar₁ :=
  X.idCylinder.isOrientationPreserving_gluing₁ X.idCylinder

theorem isOrientationReversing_doubleGluing₂ :
    IsOrientationReversing (-X.collarOrientation) X.cylinderOrientation X.doubleGluing.collar₂ :=
  X.idCylinder.isOrientationReversing_gluing₂ X.idCylinder

/-- The orientation of two glued cylinders. -/
abbrev doubleOrientation : ManifoldOrientation (collarModel d) X.doubleGluing.Space :=
  X.doubleGluing.orientation X.isOrientationPreserving_doubleGluing₁
    X.isOrientationReversing_doubleGluing₂

/-- The map from the cylinder to two cylinders that absorbs the second one into the top collar
of the first. -/
def cylinderDoubleMap : X.carrier × Icc (0 : ℝ) 1 → X.doubleGluing.Space :=
  absorbMap X.doubleGluing.collar₁ X.doubleGluing.inl X.doubleGluing.seam X.doubleGluing.inr

theorem isLocalDiffeomorph_cylinderDoubleMap :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ X.cylinderDoubleMap :=
  (X.doubleGluing.isCylinderGluing_inl rfl).isLocalDiffeomorph_absorbMap

theorem bijective_cylinderDoubleMap : Function.Bijective X.cylinderDoubleMap :=
  ⟨(X.doubleGluing.isCylinderGluing_inl rfl).absorbMap_injective,
    (X.doubleGluing.isCylinderGluing_inl rfl).absorbMap_surjective⟩

/-- The chosen identification of the interval with two intervals one after the other, crossed
with `X`: a diffeomorphism from `X × [0, 1]` to two such cylinders glued, top to bottom.

-/
def cylinderDouble :
    (X.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮collarModel d, collarModel d⟯ X.doubleGluing.Space :=
  diffeomorphOfBijectiveLocal X.cylinderDoubleMap X.isLocalDiffeomorph_cylinderDoubleMap
    X.bijective_cylinderDoubleMap

theorem isOrientationPreserving_cylinderDouble :
    IsOrientationPreserving X.cylinderOrientation X.doubleOrientation X.cylinderDouble :=
  X.doubleGluing.isOrientationPreserving_absorbMap_inl rfl
    (hc₁ := X.isOrientationPreserving_doubleGluing₁)
    (hc₂ := X.isOrientationReversing_doubleGluing₂)

/-- Near the bottom the double is the bottom of the first cylinder. -/
theorem eventually_cylinderDouble_bot (x : X.carrier) :
    ∀ᶠ p : X.Collar in 𝓝 (x, 0), X.cylinderDouble (cylinderCollarBot X.carrier p) =
      X.doubleGluing.inl (cylinderCollarBot X.carrier p) := by
  obtain ⟨ε, hε, h⟩ := (X.doubleGluing.isCylinderGluing_inl rfl).exists_absorbMap_eq_left
    (c' := cylinderCollarBot X.carrier) isOpenEmbedding_cylinderCollarBot.continuous
    fun x' hx' ↦ disjoint_left.1 X.idCylinder.disjoint_collars ⟨(x', 0), rfl⟩ hx'
  filter_upwards [Bordism.eventually_halfLineCoord_lt x hε] with p hp
  exact h p.1 p.2 hp

/-- Near the top the double is the top of the second cylinder. -/
theorem eventually_cylinderDouble_top (x : X.carrier) :
    ∀ᶠ p : X.Collar in 𝓝 (x, 0), X.cylinderDouble (cylinderCollarTop X.carrier p) =
      X.doubleGluing.inr (cylinderCollarTop X.carrier p) := by
  filter_upwards [Bordism.eventually_halfLineCoord_lt x (by norm_num : (0 : ℝ) < 1 / 16)] with p hp
  exact X.doubleGluing.absorbMap_collar₁ rfl (y := p.1) (s := p.2) hp.le

theorem cylinderDouble_zero (x : X.carrier) :
    X.cylinderDouble (x, ⟨0, by norm_num⟩) = X.doubleGluing.inl (x, ⟨0, by norm_num⟩) := by
  have := (X.eventually_cylinderDouble_bot x).self_of_nhds
  rwa [cylinderCollarBot_zero] at this

theorem cylinderDouble_one (x : X.carrier) :
    X.cylinderDouble (x, ⟨1, by norm_num⟩) = X.doubleGluing.inr (x, ⟨1, by norm_num⟩) := by
  have := (X.eventually_cylinderDouble_top x).self_of_nhds
  rwa [cylinderCollarTop_zero] at this

end Canon.ClosedOrientedManifold
