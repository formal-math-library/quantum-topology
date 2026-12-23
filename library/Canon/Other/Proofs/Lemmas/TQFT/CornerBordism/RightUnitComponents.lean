import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ComponentControl
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.RightUnitNatural

/-!
# The right unit and components

Gluing the cylinder over an identity along the side over the target keeps the components, so the
equivalence that makes the right unit natural may be taken to keep them too.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open Canon.Manifold CornerBordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y}

/-- A locally constant function of a surface is unchanged by absorbing the cylinder. -/
theorem Bordism.Iso.apply_rightUnit {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (f : C(W.carrier, α)) (z : (outGluing W).Space) {g : (outGluing W).Space → α}
    (hl : ∀ v, g ((outGluing W).inl v) = f v)
    (hr : ∀ y t, g ((outGluing W).inr (y, t)) = f (W.outCollar (y, 0))) :
    f ((rightUnit W).toDiffeomorph z) = g z := by
  have line : ∀ x r, f (W.outCollar (x, r)) = f (W.outCollar (x, 0)) := fun x r ↦ by
    have h := (inferInstance : PreconnectedSpace ℝ).constant
      ((f.continuous.comp W.isOpenEmbedding_outCollar.continuous).comp
        ((continuous_const (y := x)).prodMk continuous_halfLineMk))
      (x := halfLineCoord r) (y := halfLineCoord 0)
    simpa only [Function.comp_apply, halfLineMk_coord] using h
  rcases (outGluing W).exists_inl_or_inr z with ⟨v, rfl⟩ | ⟨⟨x, t⟩, rfl⟩
  swap
  · obtain ⟨r, hr'⟩ := rightUnit_mem_line W (y := x) (Or.inr ⟨t, rfl⟩)
    rw [hr, ← hr', line]
  · rw [hl]
    by_cases hv : v ∈ W.outCollar '' {p | halfLineCoord p.2 ≤ 5}
    · obtain ⟨⟨x, r⟩, -, rfl⟩ := hv
      obtain ⟨r', hr'⟩ := rightUnit_mem_line W (y := x) (Or.inl ⟨r, rfl⟩)
      rw [← hr', line, line x r]
    · exact congrArg f (rightUnit_inl W hv)

namespace CornerBordism

variable (M : CornerBordism W W')

/-- The component of the bordism with corners that a point of it with the cylinder glued on lies
over. -/
def rightUnitRetraction :
    C((M.hgluing (refl Y.idCylinder)).Space, ConnectedComponents M.carrier) where
  toFun := (M.hgluing (refl Y.idCylinder)).desc
    ConnectedComponents.mk (fun q ↦ ConnectedComponents.mk (M.outSide ((q.1.1, q.2), 0)))
    fun _ ↦ rfl
  continuous_toFun := (M.hgluing (refl Y.idCylinder)).continuous_desc
    ConnectedComponents.continuous_coe
    (ConnectedComponents.continuous_coe.comp (M.isOpenEmbedding_outSide.continuous.comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk continuous_const)))

/-- Each point of the bordism with the cylinder glued on lies in the component of the inclusion
of the component under it. -/
theorem connectedComponentsMap_rightUnitRetraction (z : (M.hgluing (refl Y.idCylinder)).Space) :
    (M.hgluing (refl Y.idCylinder)).continuous_inl.connectedComponentsMap
    (rightUnitRetraction M z) =
      ConnectedComponents.mk z := by
  let G := M.hgluing (refl Y.idCylinder)
  rcases G.exists_inl_or_inr z with ⟨p, rfl⟩ | ⟨⟨⟨x, t⟩, s⟩, rfl⟩
  swap
  · have e : G.inl (M.outSide ((x, s), 0)) = G.inr ((refl Y.idCylinder).inSide ((x, s), 0)) :=
      G.inl_collar_zero (x, s)
    refine (congrArg ConnectedComponents.mk e).trans ?_
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hc := congrArg (G.continuous_inr.comp
      (((continuous_const (y := x)).prodMk continuous_id).prodMk
        (continuous_const (y := s)))).connectedComponentsMap
      (Subsingleton.elim (ConnectedComponents.mk ((refl Y.idCylinder).inSide ((x, s), 0)).1.2)
        (ConnectedComponents.mk t))
    exact hc
  · rfl

theorem bijective_connectedComponentsMap_hcomp_refl :
    Function.Bijective
      (M.hgluing (refl Y.idCylinder)).continuous_inl.connectedComponentsMap := by
  refine Function.bijective_iff_has_inverse.2
    ⟨(rightUnitRetraction M).continuous.connectedComponentsLift, fun c ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    exact connectedComponentsMap_rightUnitRetraction M z

/-- The right unit is natural by an equivalence that keeps the components. -/
theorem isEquivalentVia_rightUnit :
    IsEquivalentVia (M.precomp (Bordism.Iso.rightUnit W))
      ((M.hcomp (refl Y.idCylinder)).postcomp (Bordism.Iso.rightUnit W'))
      (M.hgluing (refl Y.idCylinder)).continuous_inl.connectedComponentsMap := by
  let R := refl Y.idCylinder
  let G := M.hgluing R
  have h : IsEquivalent ((M.hcomp R).postcomp (Bordism.Iso.rightUnit W'))
      (M.precomp (Bordism.Iso.rightUnit W)) := by
    have e := Bordism.Iso.hcompHom_rightUnit (homMk M)
    rw [← homMk_refl, hcompHom_homMk, Bordism.Iso.homMk_comp_hom,
      Bordism.Iso.hom_comp_homMk] at e
    exact homMk_eq_iff.1 e
  have key : ∀ (p : M.carrier) (z : G.Space), rightUnitRetraction M z = ConnectedComponents.mk p →
      ConnectedComponents.mk (G.inl p) = ConnectedComponents.mk z := fun p z e ↦
    (congrArg G.continuous_inl.connectedComponentsMap e.symm).trans
      (connectedComponentsMap_rightUnitRetraction M z)
  let j : C((M.precomp (Bordism.Iso.rightUnit W)).carrier,
      ((M.hcomp R).postcomp (Bordism.Iso.rightUnit W')).carrier) := ⟨G.inl, G.continuous_inl⟩
  have away : ∀ p, ¬ (M.precomp (Bordism.Iso.rightUnit W)).MeetsFace p → p ∈ G.away₁ :=
    fun p hp ⟨y, hy⟩ ↦ hp (Or.inr (Or.inr (Or.inr ⟨y, congrArg ConnectedComponents.mk hy.symm⟩)))
  refine h.symm.isEquivalentVia j (fun z ↦ ?_) (fun w ↦ ?_) (fun x ↦ rfl)
    (fun y ↦ key _ _ rfl) (bijective_connectedComponentsMap_hcomp_refl M)
    (fun p hp ↦ ⟨G.isLocalDiffeomorphAt_inl (away p hp),
      G.preservesOrientationAt_inl (hc₁ := M.isOrientationPreserving_outSide)
        (hc₂ := R.isOrientationReversing_inSide) (away p hp)⟩)
    G.inl_injective.injOn
  · refine key _ _ ?_
    refine (Bordism.Iso.apply_rightUnit
      ⟨fun w ↦ ConnectedComponents.mk (M.botCollar (w, 0)), ConnectedComponents.continuous_coe.comp
        (M.isOpenEmbedding_botCollar.continuous.comp (continuous_id.prodMk continuous_const))⟩ z
      (g := fun z ↦ rightUnitRetraction M ((botFace M R).collar (z, 0))) ?_ ?_).symm
    · exact fun v ↦ congrArg (rightUnitRetraction M) ((botFace M R).collar_zero_inl v)
    · exact fun x t ↦ (congrArg (rightUnitRetraction M)
        ((botFace M R).collar_zero_inr (x, t))).trans
        ((congrArg (fun q : (Y.carrier × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1 ↦
            ConnectedComponents.mk (M.outSide ((q.1.1, q.2), 0)))
          (cylinderCollarBot_zero (M := Y.idCylinder.carrier) (x, t))).trans
          (congrArg ConnectedComponents.mk (M.botCollar_outCollar_zero x).symm))
  · refine key _ _ ?_
    refine ((Bordism.Iso.apply_rightUnit
      ⟨fun w ↦ ConnectedComponents.mk (M.topCollar (w, 0)), ConnectedComponents.continuous_coe.comp
        (M.isOpenEmbedding_topCollar.continuous.comp (continuous_id.prodMk continuous_const))⟩
      ((Bordism.Iso.rightUnit W').toDiffeomorph.symm w)
      (g := fun z ↦ rightUnitRetraction M ((topFace M R).collar (z, 0))) ?_ ?_).symm.trans
      (congrArg (fun w ↦ ConnectedComponents.mk (M.topCollar (w, 0)))
        ((Bordism.Iso.rightUnit W').toDiffeomorph.apply_symm_apply w)))
    · exact fun v ↦ congrArg (rightUnitRetraction M) ((topFace M R).collar_zero_inl v)
    · exact fun x t ↦ (congrArg (rightUnitRetraction M)
        ((topFace M R).collar_zero_inr (x, t))).trans
        ((congrArg (fun q : (Y.carrier × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1 ↦
            ConnectedComponents.mk (M.outSide ((q.1.1, q.2), 0)))
          (cylinderCollarTop_zero (M := Y.idCylinder.carrier) (x, t))).trans
          (congrArg ConnectedComponents.mk (M.topCollar_outCollar_zero x).symm))

end CornerBordism

end Canon

end
