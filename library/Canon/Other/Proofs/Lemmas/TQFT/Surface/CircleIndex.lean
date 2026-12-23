import Canon.Other.Proofs.Lemmas.Manifold.SumCollar
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Circle

/-!
# Number and angle of a point of a power of the circle

A point of the `p`-th power of the circle is the number of its circle and an angle. Collars of
such a power preserve orientation if they do so on each circle.
-/

open scoped Manifold Topology ContDiff
open Function Set

noncomputable section

namespace Canon.TQFT

/-- The number of the circle of a point of a circle power. -/
def circleIndex (p : ℕ) : (circlePower p).manifold.carrier → Fin p :=
  circlePowerMap p fun i _ => i

/-- The angle of a point of a circle power. -/
def circleAngle (p : ℕ) : (circlePower p).manifold.carrier → Circle :=
  circlePowerMap p fun _ => id

/-- A point of the `i`-th circle has number `i`. -/
theorem circleIndex_incl {p : ℕ} (i : Fin p) (u : Circle) :
    circleIndex p (circlePowerIncl p i u) = i :=
  circlePowerMap_incl _ i u

/-- A point of the `i`-th circle has the given angle. -/
theorem circleAngle_incl {p : ℕ} (i : Fin p) (u : Circle) :
    circleAngle p (circlePowerIncl p i u) = u :=
  circlePowerMap_incl _ i u

/-- Number and angle determine the point, and all pairs occur. -/
theorem bijective_circleIndex_angle (p : ℕ) :
    Bijective fun x => (circleIndex p x, circleAngle p x) := by
  refine ⟨fun x y h => ?_, fun ⟨i, u⟩ =>
    ⟨circlePowerIncl p i u, Prod.ext (circleIndex_incl i u) (circleAngle_incl i u)⟩⟩
  obtain ⟨i, u, rfl⟩ := exists_circlePowerIncl x
  obtain ⟨j, v, rfl⟩ := exists_circlePowerIncl y
  simp only [circleIndex_incl, circleAngle_incl, Prod.mk.injEq] at h
  rw [h.1, h.2]

/-- The number of the circle is locally constant. -/
theorem isLocallyConstant_circleIndex (p : ℕ) : IsLocallyConstant (circleIndex p) :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => by
    obtain ⟨i, u, rfl⟩ := exists_circlePowerIncl x
    refine ⟨range (circlePowerIncl p i), ?_, mem_range_self u, ?_⟩
    · exact ((isLocalDiffeomorph_circlePowerIncl p i).isOpenEmbedding fun a b h =>
        (Prod.ext_iff.1
            (circlePowerIncl_injective p (a₁ := (i, a)) (a₂ := (i, b)) h)).2).isOpen_range
    · rintro _ ⟨v, rfl⟩
      rw [circleIndex_incl, circleIndex_incl]

/-- The angle is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circleAngle (p : ℕ) :
    IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (circleAngle p) :=
  isLocalDiffeomorph_circlePowerMap fun _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph

/-- A collar of a circle power preserves orientations if it does so on each circle. -/
theorem isOrientationPreserving_circlePower_prod {p : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) M]
    [IsManifold (collarModel 1) ∞ M] {o : ManifoldOrientation (collarModel 1) M}
    {f : (circlePower p).manifold.Collar → M}
    (hf : MDifferentiable (collarModel 1) (collarModel 1) f)
    (h : ∀ i, IsOrientationPreserving circle.collarOrientation o
      (f ∘ Prod.map (circlePowerIncl p i) id)) :
    IsOrientationPreserving (circlePower p).manifold.collarOrientation o f := by
  rintro ⟨x, t⟩
  obtain ⟨i, u, rfl⟩ := exists_circlePowerIncl x
  have hd : MDifferentiable (𝓡 1) (𝓡 1) (circlePowerIncl p i) :=
    (isLocalDiffeomorph_circlePowerIncl p i).mdifferentiable (by simp)
  exact PreservesOrientationAt.of_comp_right (f := Prod.map (circlePowerIncl p i) id) (x := (u, t))
    ((isOrientationPreserving_circlePowerIncl p i).prodMap (isOrientationPreserving_id _) hd
      mdifferentiable_id (u, t))
    (h i (u, t)) (hf _) ((hd u).prodMap mdifferentiableAt_id)

end Canon.TQFT
