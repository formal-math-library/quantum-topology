import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ComponentControl
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.LeftUnitNatural

/-!
# The left unit and components

Gluing the cylinder over an identity along the side over the source keeps the components, so the
equivalence that makes the left unit natural may be taken to keep them too.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open Canon.Manifold CornerBordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y}

/-- A locally constant function of a surface is unchanged by absorbing the cylinder. -/
theorem Bordism.Iso.apply_leftUnit {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (f : C(W.carrier, α)) (z : (inGluing W).Space) {g : (inGluing W).Space → α}
    (hl : ∀ x t, g ((inGluing W).inl (x, t)) = f (W.inCollar (x, 0)))
    (hr : ∀ v, g ((inGluing W).inr v) = f v) :
    f ((leftUnit W).toDiffeomorph z) = g z := by
  have line : ∀ x r, f (W.inCollar (x, r)) = f (W.inCollar (x, 0)) := fun x r ↦ by
    have h := (inferInstance : PreconnectedSpace ℝ).constant
      ((f.continuous.comp W.isOpenEmbedding_inCollar.continuous).comp
        ((continuous_const (y := x)).prodMk continuous_halfLineMk))
      (x := halfLineCoord r) (y := halfLineCoord 0)
    simpa only [Function.comp_apply, halfLineMk_coord] using h
  rcases (inGluing W).exists_inl_or_inr z with ⟨⟨x, t⟩, rfl⟩ | ⟨v, rfl⟩
  · obtain ⟨r, hr'⟩ := leftUnit_mem_line W (x := x) (Or.inl ⟨t, rfl⟩)
    rw [hl, ← hr', line]
  · rw [hr]
    by_cases hv : v ∈ W.inCollar '' {p | halfLineCoord p.2 ≤ 5}
    · obtain ⟨⟨x, r⟩, -, rfl⟩ := hv
      obtain ⟨r', hr'⟩ := leftUnit_mem_line W (x := x) (Or.inr ⟨r, rfl⟩)
      rw [← hr', line, line x r]
    · exact congrArg f (leftUnit_inr W hv)

namespace CornerBordism

variable (M : CornerBordism W W')

/-- The component of the bordism with corners that a point of it with the cylinder glued on lies
over. -/
def unitRetraction : C(((refl X.idCylinder).hgluing M).Space, ConnectedComponents M.carrier) where
  toFun := ((refl X.idCylinder).hgluing M).desc
    (fun q ↦ ConnectedComponents.mk (M.inSide ((q.1.1, q.2), 0))) ConnectedComponents.mk
    fun _ ↦ rfl
  continuous_toFun := ((refl X.idCylinder).hgluing M).continuous_desc
    (ConnectedComponents.continuous_coe.comp (M.isOpenEmbedding_inSide.continuous.comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk continuous_const)))
    ConnectedComponents.continuous_coe

/-- Each point of the bordism with the cylinder glued on lies in the component of the inclusion
of the component under it. -/
theorem connectedComponentsMap_unitRetraction (z : ((refl X.idCylinder).hgluing M).Space) :
    ((refl X.idCylinder).hgluing M).continuous_inr.connectedComponentsMap (unitRetraction M z) =
      ConnectedComponents.mk z := by
  let G := (refl X.idCylinder).hgluing M
  rcases G.exists_inl_or_inr z with ⟨⟨⟨x, t⟩, s⟩, rfl⟩ | ⟨p, rfl⟩
  · have e : G.inl ((refl X.idCylinder).outSide ((x, s), 0)) = G.inr (M.inSide ((x, s), 0)) :=
      G.inl_collar_zero (x, s)
    refine (congrArg ConnectedComponents.mk e.symm).trans ?_
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hc := congrArg (G.continuous_inl.comp
      (((continuous_const (y := x)).prodMk continuous_id).prodMk
        (continuous_const (y := s)))).connectedComponentsMap
      (Subsingleton.elim (ConnectedComponents.mk ((refl X.idCylinder).outSide ((x, s), 0)).1.2)
        (ConnectedComponents.mk t))
    exact hc
  · rfl

theorem bijective_connectedComponentsMap_refl_hcomp :
    Function.Bijective
      ((refl X.idCylinder).hgluing M).continuous_inr.connectedComponentsMap := by
  refine Function.bijective_iff_has_inverse.2
    ⟨(unitRetraction M).continuous.connectedComponentsLift, fun c ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    exact connectedComponentsMap_unitRetraction M z

/-- The left unit is natural by an equivalence that keeps the components. -/
theorem isEquivalentVia_leftUnit :
    IsEquivalentVia (M.precomp (Bordism.Iso.leftUnit W))
      (((refl X.idCylinder).hcomp M).postcomp (Bordism.Iso.leftUnit W'))
      ((refl X.idCylinder).hgluing M).continuous_inr.connectedComponentsMap := by
  let R := refl X.idCylinder
  let G := R.hgluing M
  have h : IsEquivalent ((R.hcomp M).postcomp (Bordism.Iso.leftUnit W'))
      (M.precomp (Bordism.Iso.leftUnit W)) := by
    have e := Bordism.Iso.hcompHom_leftUnit (homMk M)
    rw [← homMk_refl, hcompHom_homMk, Bordism.Iso.homMk_comp_hom,
      Bordism.Iso.hom_comp_homMk] at e
    exact homMk_eq_iff.1 e
  have key : ∀ (p : M.carrier) (z : G.Space), unitRetraction M z = ConnectedComponents.mk p →
      ConnectedComponents.mk (G.inr p) = ConnectedComponents.mk z := fun p z e ↦
    (congrArg G.continuous_inr.connectedComponentsMap e.symm).trans
      (connectedComponentsMap_unitRetraction M z)
  let j : C((M.precomp (Bordism.Iso.leftUnit W)).carrier,
      ((R.hcomp M).postcomp (Bordism.Iso.leftUnit W')).carrier) := ⟨G.inr, G.continuous_inr⟩
  have away : ∀ p, ¬ (M.precomp (Bordism.Iso.leftUnit W)).MeetsFace p → p ∈ G.away₂ :=
    fun p hp ⟨y, hy⟩ ↦ hp (Or.inr (Or.inr (Or.inl ⟨y, congrArg ConnectedComponents.mk hy.symm⟩)))
  refine h.symm.isEquivalentVia j (fun z ↦ ?_) (fun w ↦ ?_) (fun x ↦ key _ _ rfl)
    (fun y ↦ rfl) (bijective_connectedComponentsMap_refl_hcomp M)
    (fun p hp ↦ ⟨G.isLocalDiffeomorphAt_inr (away p hp),
      G.preservesOrientationAt_inr (hc₁ := R.isOrientationPreserving_outSide)
        (hc₂ := M.isOrientationReversing_inSide) (away p hp)⟩)
    G.inr_injective.injOn
  · refine key _ _ ?_
    refine (Bordism.Iso.apply_leftUnit
      ⟨fun w ↦ ConnectedComponents.mk (M.botCollar (w, 0)), ConnectedComponents.continuous_coe.comp
        (M.isOpenEmbedding_botCollar.continuous.comp (continuous_id.prodMk continuous_const))⟩ z
      (g := fun z ↦ unitRetraction M ((botFace R M).collar (z, 0))) ?_ ?_).symm
    · exact fun x t ↦ (congrArg (unitRetraction M)
        ((botFace R M).collar_zero_inl (x, t))).trans
        ((congrArg (fun q : (X.carrier × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1 ↦
            ConnectedComponents.mk (M.inSide ((q.1.1, q.2), 0)))
          (cylinderCollarBot_zero (M := X.idCylinder.carrier) (x, t))).trans
          (congrArg ConnectedComponents.mk (M.botCollar_inCollar_zero x).symm))
    · exact fun v ↦ congrArg (unitRetraction M) ((botFace R M).collar_zero_inr v)
  · refine key _ _ ?_
    refine ((Bordism.Iso.apply_leftUnit
      ⟨fun w ↦ ConnectedComponents.mk (M.topCollar (w, 0)), ConnectedComponents.continuous_coe.comp
        (M.isOpenEmbedding_topCollar.continuous.comp (continuous_id.prodMk continuous_const))⟩
      ((Bordism.Iso.leftUnit W').toDiffeomorph.symm w)
      (g := fun z ↦ unitRetraction M ((topFace R M).collar (z, 0))) ?_ ?_).symm.trans
      (congrArg (fun w ↦ ConnectedComponents.mk (M.topCollar (w, 0)))
        ((Bordism.Iso.leftUnit W').toDiffeomorph.apply_symm_apply w)))
    · exact fun x t ↦ (congrArg (unitRetraction M)
        ((topFace R M).collar_zero_inl (x, t))).trans
        ((congrArg (fun q : (X.carrier × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1 ↦
            ConnectedComponents.mk (M.inSide ((q.1.1, q.2), 0)))
          (cylinderCollarTop_zero (M := X.idCylinder.carrier) (x, t))).trans
          (congrArg ConnectedComponents.mk (M.topCollar_inCollar_zero x).symm))
    · exact fun v ↦ congrArg (unitRetraction M) ((topFace R M).collar_zero_inr v)

end CornerBordism

end Canon

end
