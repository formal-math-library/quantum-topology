import Canon.Other.Proofs.Lemmas.Manifold.GlueOrientation
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderTriple
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SideShift
import Canon.Other.Proofs.TQFT.CornerBordism.Vertical

/-!
# Vertical composition is associative

Up to equivalence: the iterated gluings are diffeomorphic, and on the sides the diffeomorphism is
the shift of the interval between the two ways of making a cylinder three.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' W'' W''' : Bordism X Y}
  (M : CornerBordism W W') (N : CornerBordism W' W'') (P : CornerBordism W'' W''')

theorem vgluingAssocData : CollarGluing.AssocData (M.vgluing N) (N.vgluing P)
    ((M.vcomp N).vgluing P) (M.vgluing (N.vcomp P)) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, N.disjoint_faces⟩

variable {M N P}

/-- On a side the diffeomorphism of the iterated gluings is the shift between three cylinders. -/
theorem eventually_assoc_side {T : ClosedOrientedManifold d}
    {D₁ : CollarGluing.FaceData T.doubleGluing (M.vgluing N)}
    {D₂ : CollarGluing.FaceData T.doubleGluing (N.vgluing P)}
    {D : CollarGluing.FaceData T.doubleGluing ((M.vcomp N).vgluing P)}
    {D' : CollarGluing.FaceData T.doubleGluing (M.vgluing (N.vcomp P))}
    (e₁ : ∀ p, D.face₁ p = D₁.collar (T.cylinderDouble p.1, p.2))
    (e₂ : ∀ p, D.face₂ p = D₂.face₂ p) (e₁' : ∀ p, D'.face₁ p = D₁.face₁ p)
    (e₂' : ∀ p, D'.face₂ p = D₂.collar (T.cylinderDouble p.1, p.2))
    (e : ∀ p, D₁.face₂ p = D₂.face₁ p) (a : T.carrier × Icc (0 : ℝ) 1) :
    ∀ᶠ q : T.SideCollar in 𝓝 (a, 0),
      (vgluingAssocData M N P).diffeomorph (D.collar (T.cylinderDouble q.1, q.2)) =
        D'.collar (T.cylinderDouble (T.reassoc q.1), q.2) := by
  have hw : ∀ {w : ℝ}, 0 < w → ∀ᶠ q : T.SideCollar in 𝓝 (a, 0), halfLineCoord q.2 ≤ w / 8 :=
    fun hw ↦ (Bordism.eventually_halfLineCoord_lt a (by linarith)).mono fun _ h ↦ h.le
  filter_upwards [hw D₁.width_pos, hw D₂.width_pos, hw D.width_pos, hw D'.width_pos]
    with q h₁ h₂ h h'
  rcases T.reassoc_cases q.1 with ⟨b, c, hb, hc, hr⟩ | ⟨b, c, b', hb, hc, hr, hb'⟩ |
    ⟨c, b', hc, hr, hb'⟩
  · rw [hb, hr, D.collar_inl_of_le h, D'.collar_inl_of_le h', e₁, hc, D₁.collar_inl_of_le h₁,
      e₁']
    rfl
  · rw [hb, hr, D.collar_inl_of_le h, D'.collar_inr_of_le h', e₁, hc, D₁.collar_inr_of_le h₁,
      e₂', hb', D₂.collar_inl_of_le h₂, e]
    rfl
  · rw [hc, hr, D.collar_inr_of_le h, D'.collar_inr_of_le h', e₂, e₂', hb',
      D₂.collar_inr_of_le h₂]
    rfl

variable (M N P)

/-- The diffeomorphism of the two iterated composites that keeps each of the three pieces. -/
def vcompAssocDiffeomorph : ((M.vcomp N).vcomp P).carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯
    (M.vcomp (N.vcomp P)).carrier :=
  (vgluingAssocData M N P).diffeomorph

/-- Vertical composition is associative up to equivalence, which moves the components as the
inclusions of the three pieces say. -/
theorem isEquivalentVia_vcomp_assoc :
    IsEquivalentVia ((M.vcomp N).vcomp P) (M.vcomp (N.vcomp P))
      (vcompAssocDiffeomorph M N P).continuous.connectedComponentsMap := by
  obtain ⟨g, hg⟩ := X.exists_reassoc_shift
  obtain ⟨g', hg'⟩ := Y.exists_reassoc_shift
  have h := vgluingAssocData M N P
  refine IsEquivalentVia.of_shift g g' (h.diffeomorph :
      ((M.vcomp N).vcomp P).carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯
        (M.vcomp (N.vcomp P)).carrier)
    (h.isOrientationPreserving_diffeomorph
      (a₁ := M.isOrientationPreserving_vgluing₁ N) (a₂ := M.isOrientationReversing_vgluing₂ N)
      (b₁ := N.isOrientationPreserving_vgluing₁ P) (b₂ := N.isOrientationReversing_vgluing₂ P)
      (d₁ := (M.vcomp N).isOrientationPreserving_vgluing₁ P)
      (d₂ := (M.vcomp N).isOrientationReversing_vgluing₂ P)
      (e₁ := M.isOrientationPreserving_vgluing₁ (N.vcomp P))
      (e₂ := M.isOrientationReversing_vgluing₂ (N.vcomp P)))
    (fun _ ↦ rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    (fun a ↦ ?_) fun a ↦ ?_
  · filter_upwards [eventually_assoc_side (D₁ := inFace M N) (D₂ := inFace N P)
      (D := inFace (M.vcomp N) P) (D' := inFace M (N.vcomp P)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) a] with q hq
    rw [hg] at hq
    exact hq
  · filter_upwards [eventually_assoc_side (D₁ := outFace M N) (D₂ := outFace N P)
      (D := outFace (M.vcomp N) P) (D' := outFace M (N.vcomp P)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) a] with q hq
    rw [hg'] at hq
    exact hq

/-- Vertical composition is associative up to equivalence. -/
theorem vcomp_assoc : IsEquivalent ((M.vcomp N).vcomp P) (M.vcomp (N.vcomp P)) :=
  (isEquivalentVia_vcomp_assoc M N P).isEquivalent

end Canon.CornerBordism
