/-
The circle action on a Seifert manifold put together from a circle bundle and solid tori.
-/
import Canon.Lemmas.Links3.Seifert.Presentation

/-!
# The circle action on a Seifert manifold

The circle acts on a Seifert manifold over the sphere by rotation of the fibres.  On the circle
bundle of a presentation it is the action on the second factor; on a solid torus it becomes a
linear action that turns the disc and the core together.

## Main definitions

* `Published3.SeifertPresentation.circleAction P`: the action of the circle on the manifold.
-/

open scoped Manifold

namespace Published3.SeifertPresentation

open Manifold3 Metric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {α β : Fin (n + 2) → ℤ}
  (P : SeifertPresentation o α β)

/-- The pieces of the manifold, the circle bundle and the solid tori, as one map onto it. -/
def pieces : (holedAnnulus n × Circle) ⊕ (Fin (n + 2) × closedBall (0 : ℂ) 1 × Circle) → M :=
  Sum.elim P.bundle fun x => P.tube x.1 x.2

/-- The rotation by `θ` of the pieces: in the circle bundle the fibres are turned by `θ`, in the
`i`-th solid torus the disc is turned by `θ ^ b_i` and the core by `θ ^ (-β_i)`. -/
noncomputable def rotatePieces (θ : Circle) :
    (holedAnnulus n × Circle) ⊕ (Fin (n + 2) × closedBall (0 : ℂ) 1 × Circle) →
      (holedAnnulus n × Circle) ⊕ (Fin (n + 2) × closedBall (0 : ℂ) 1 × Circle) :=
  Sum.map (fun x => (x.1, θ * x.2)) fun x => (x.1,
    ⟨(θ ^ P.b x.1 : Circle), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ * x.2.1,
    θ ^ (-β x.1) * x.2.2)

/-- The rotation by `1` is the identity. -/
private theorem rotatePieces_one
    (x : (holedAnnulus n × Circle) ⊕ (Fin (n + 2) × closedBall (0 : ℂ) 1 × Circle)) :
    P.rotatePieces 1 x = x := by
  rcases x with ⟨z, t⟩ | ⟨i, z, w⟩
  · exact congrArg (fun t => Sum.inl (z, t)) (one_mul t)
  · refine congrArg Sum.inr (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_))
    · show (((1 : Circle) ^ P.b i : Circle) : ℂ) * z = z
      rw [one_zpow, Circle.coe_one, one_mul]
    · show (1 : Circle) ^ (-β i) * w = w
      rw [one_zpow, one_mul]

/-- Rotations are composed by multiplication. -/
private theorem rotatePieces_mul (θ η : Circle)
    (x : (holedAnnulus n × Circle) ⊕ (Fin (n + 2) × closedBall (0 : ℂ) 1 × Circle)) :
    P.rotatePieces (θ * η) x = P.rotatePieces θ (P.rotatePieces η x) := by
  rcases x with ⟨z, t⟩ | ⟨i, z, w⟩
  · exact congrArg (fun t => Sum.inl (z, t)) (mul_assoc θ η t)
  · refine congrArg Sum.inr (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_))
    · show (((θ * η) ^ P.b i : Circle) : ℂ) * z = (θ ^ P.b i : Circle) * ((η ^ P.b i : Circle) * z)
      rw [mul_zpow, Circle.coe_mul, mul_assoc]
    · show (θ * η) ^ (-β i) * w = θ ^ (-β i) * (η ^ (-β i) * w)
      rw [mul_zpow, mul_assoc]

/-- The pieces cover the manifold. -/
theorem pieces_surjective : Function.Surjective P.pieces := fun x =>
  (P.exists_eq x).elim (fun ⟨y, hy⟩ => ⟨Sum.inl y, hy⟩) fun ⟨i, y, hy⟩ => ⟨Sum.inr (i, y), hy⟩

/-- On a boundary torus the rotations of the circle bundle and of the solid torus agree. -/
private theorem pieces_rotatePieces_of_eq {θ : Circle} {y : holedAnnulus n × Circle}
    {x : Fin (n + 2) × closedBall (0 : ℂ) 1 × Circle} (h : P.bundle y = P.tube x.1 x.2) :
    P.pieces (P.rotatePieces θ (Sum.inl y)) = P.pieces (P.rotatePieces θ (Sum.inr x)) := by
  obtain ⟨i, ⟨z, hz⟩, w⟩ := x
  have h1 : ‖z‖ = 1 := (P.tube_mem_range_bundle_iff i _).1 ⟨y, h⟩
  obtain ⟨u, rfl⟩ : ∃ u : Circle, (u : ℂ) = z := ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
  obtain rfl := P.bundle_injective (h.trans (P.tube_boundary i u w))
  obtain ⟨h2, h3⟩ := P.zpow_mul_zpow_rotate θ u w i
  have h4 := P.tube_boundary i (θ ^ P.b i * u) (θ ^ (-β i) * w)
  rw [h2, h3] at h4
  exact h4.symm.trans (congrArg (P.tube i) (Prod.ext (Subtype.ext (Circle.coe_mul _ _)) rfl))

/-- The rotation of the manifold does not depend on the piece. -/
theorem pieces_rotatePieces_congr (θ : Circle)
    {x y : (holedAnnulus n × Circle) ⊕ (Fin (n + 2) × closedBall (0 : ℂ) 1 × Circle)}
    (h : P.pieces x = P.pieces y) :
    P.pieces (P.rotatePieces θ x) = P.pieces (P.rotatePieces θ y) := by
  rcases x with x | ⟨i, x⟩ <;> rcases y with y | ⟨j, y⟩
  · obtain rfl : x = y := P.bundle_injective h
    rfl
  · exact P.pieces_rotatePieces_of_eq h
  · exact (P.pieces_rotatePieces_of_eq h.symm).symm
  · obtain rfl : i = j := P.eq_of_tube_eq h
    obtain rfl : x = y := P.tube_injective i h
    rfl

/-- The **circle action** on a Seifert manifold over the sphere that rotates the fibres, for a
presentation of the manifold: `θ` acts on the circle bundle by `(z, t) ↦ (z, θ t)` and on the
`i`-th solid torus by `(z, w) ↦ (θ ^ b_i z, θ ^ (-β_i) w)`, where `b_i` and `β_i` are the numbers
of times that longitude and meridian run along the boundary circle of the base.

See more: aganagic-shakirov-knot-homology-refined p.31
Convention: over the sphere; the core of the `i`-th solid torus has the multiplicity `|β_i|`, which the source calls `α_i`; defined also when some `β_i` is `0`, and then this core consists of fixed points. -/
@[instance_reducible]
noncomputable def circleAction : MulAction Circle M where
  smul θ x := P.pieces (P.rotatePieces θ (Function.surjInv P.pieces_surjective x))
  one_smul x := by
    refine Eq.trans (congrArg P.pieces ?_) (Function.surjInv_eq P.pieces_surjective x)
    exact P.rotatePieces_one _
  mul_smul θ η x := by
    refine Eq.trans (congrArg P.pieces ?_) (P.pieces_rotatePieces_congr θ
      (Function.surjInv_eq P.pieces_surjective _).symm)
    exact P.rotatePieces_mul θ η _

end Published3.SeifertPresentation
