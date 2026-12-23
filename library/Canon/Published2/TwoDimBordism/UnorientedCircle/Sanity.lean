/-
Tests of the circle in the unoriented bordism category.
-/
import Canon.Bordism.Circle
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold3.MappingTorus.Thickening
import Canon.Lemmas.Topology.CircleDegree
import Canon.Published2.TwoDimBordism.UnorientedCircle

/-!
# Tests of the unoriented circle

It is the manifold under the oriented circle, and every connected closed oriented one-manifold is
isomorphic to it.  Its reflection is an automorphism of order two which is not the identity.
-/

namespace Published2.TwoDimBordism.UnorientedCircleSanity

open scoped Manifold ContDiff
open CategoryTheory Unoriented.BordismB

/-- The circle is the manifold under the oriented circle. -/
theorem forget_circle : BordismB.circle.forget = unorientedCircle :=
  rfl

/-- **Property.** The circle is connected, so it is neither empty nor a union of two circles. -/
theorem connectedSpace_unorientedCircle : ConnectedSpace unorientedCircle.carrier :=
  inferInstanceAs (ConnectedSpace Circle)

/-- **Property.** Every connected closed oriented one-manifold is isomorphic to the circle in the
unoriented bordism category. -/
theorem nonempty_iso_unorientedCircle (M : BordismB.ClosedOrientedManifold 1)
    [ConnectedSpace M.carrier] : Nonempty (M.forget ≅ unorientedCircle) := by
  obtain ⟨φ, -⟩ := Manifold.exists_diffeomorph_circle_preserves (by simp) M.orientation
  exact ⟨ClosedManifold.isoOfDiffeo (M := M.forget) (N := unorientedCircle) φ.symm⟩

/-- The reflection `z ↦ z⁻¹` of the circle, as an automorphism of the unoriented bordism
category. -/
noncomputable def reflection : unorientedCircle ≅ unorientedCircle :=
  ClosedManifold.isoOfDiffeo (M := unorientedCircle) (N := unorientedCircle)
    Manifold.circleInversion

/-- **Property.** The reflection of the circle has order two. -/
theorem reflection_hom_comp_reflection_hom : reflection.hom ≫ reflection.hom = 𝟙 _ :=
  reflection.hom_inv_id

/-- If two diffeomorphisms of a closed manifold have equivalent mapping cylinders, then one of them
followed by the inverse of the other is homotopic to the identity. -/
theorem homotopic_of_ofDiffeo_equiv {m : ℕ} {M : ClosedManifold m}
    {f g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier} (h : (ofDiffeo f).Equiv (ofDiffeo g)) :
    ContinuousMap.Homotopic (ContinuousMap.id M.carrier)
      ⟨fun x => g.symm (f x), g.symm.continuous.comp f.continuous⟩ := by
  obtain ⟨ψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  let e := cylinderDiffeomorph M
  let φ : (cylinder M).carrier → (cylinder M).carrier := fun w => ψ w
  have hφ : Continuous φ := ψ.continuous
  have h0 : ∀ x, (e (φ (e.symm (⟨0, by simp⟩, x)))).2 = x := by
    intro x
    have hs : e.symm (⟨0, by simp⟩, x) = (cylinder M).inCollar (Manifold.halfLineMk 0, x) :=
      e.injective ((e.apply_symm_apply _).trans (cylinderDiffeomorph_inCollar_zero x).symm)
    have h1 : φ ((cylinder M).inCollar (Manifold.halfLineMk 0, x)) =
        (cylinder M).inCollar (Manifold.halfLineMk 0, x) :=
      hin (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using hε)
    rw [hs, h1]
    exact congrArg Prod.snd (cylinderDiffeomorph_inCollar_zero x)
  have h1 : ∀ x, (e (φ (e.symm (⟨1, by simp⟩, x)))).2 = g.symm (f x) := by
    intro x
    have hs : e.symm (⟨1, by simp⟩, x) =
        (cylinder M).outCollar (Manifold.halfLineMk 0, f.symm (f x)) := by
      rw [f.symm_apply_apply]
      exact e.injective ((e.apply_symm_apply _).trans (cylinderDiffeomorph_outCollar_zero x).symm)
    have h2 : φ ((cylinder M).outCollar (Manifold.halfLineMk 0, f.symm (f x))) =
        (cylinder M).outCollar (Manifold.halfLineMk 0, g.symm (f x)) :=
      hout (Manifold.halfLineMk 0, f x) (by simpa [Manifold.halfLineMk] using hδ)
    rw [hs, h2]
    exact congrArg Prod.snd (cylinderDiffeomorph_outCollar_zero (g.symm (f x)))
  exact ⟨{ toFun := fun p => (e (φ (e.symm (p.1, p.2)))).2
           continuous_toFun := continuous_snd.comp (e.continuous.comp (hφ.comp
             (e.symm.continuous.comp (continuous_fst.prodMk continuous_snd))))
           map_zero_left := h0
           map_one_left := h1 }⟩

/-- **Property.** The reflection of the circle is not the identity: an unoriented theory has an
involution on the value of the circle, which an oriented theory does not have. -/
theorem reflection_hom_ne_id : reflection.hom ≠ 𝟙 unorientedCircle := by
  intro h
  have h1 := homotopic_of_ofDiffeo_equiv (M := unorientedCircle)
    (Hom.mk_eq_mk_iff.1 (h.trans (ClosedManifold.id_eq_ofDiffeo unorientedCircle)))
  have h2 : Circle.degree (ContinuousMap.id Circle) =
      Circle.degree ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
    refine (Circle.degree_eq_of_homotopic h1).trans (congrArg Circle.degree ?_)
    exact ContinuousMap.ext fun z => (zpow_neg_one (G := Circle) z).symm
  rw [Circle.degree_id, Circle.degree_zpow] at h2
  exact absurd h2 (by decide)

end Published2.TwoDimBordism.UnorientedCircleSanity
