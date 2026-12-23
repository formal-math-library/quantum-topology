import Canon.Other.Proofs.Lemmas.Skein.Height.Interpolation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.BentCylinder
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Values
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Closing skeins of a thickened surface round the circle

The thickened surface closed round the circle lies in the product of the surface with the circle.
Read in the bent cylinder, a skein of the thickened surface glued to the reversed bent cylinder is
this closure.

## Main definitions

* `Canon.TraceClosure.closureMap`, `Canon.TraceClosure.closure`: the closure;
* `Canon.TraceClosure.cylinderMap`: the thickened surface in the bent cylinder.

## Main results

* `Canon.TraceClosure.exists_thetaValue_bentDouble`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.TraceClosure

variable {S : ClosedOrientedManifold 2} {N : ClosedOrientedManifold 3}
  (e : (S.carrier × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
  (he : IsOrientationPreserving (S.orientation.prod TQFT.circleOrientation) N.orientation e)

/-- The thickened surface closed round the circle. -/
def closureMap (q : S.carrier × openUnitInterval) : N.carrier :=
  e (q.1, Circle.exp (2 * π * q.2))

theorem contMDiff_closureMap : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (closureMap e) :=
  e.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_circleExp.comp
    ((contDiff_const.mul contDiff_id).contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd))))

theorem injective_closureMap : Injective (closureMap e) := fun p q h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (e.injective h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h₂
  refine Prod.ext h₁ (Subtype.ext ?_)
  have hm' : (p.2 : ℝ) = q.2 + m := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
  have h1 : (m : ℝ) < 1 := by linarith [p.2.2.2, q.2.2.1]
  have h2 : (-1 : ℝ) < m := by linarith [p.2.2.1, q.2.2.2]
  have h1' : m < 1 := by exact_mod_cast h1
  have h2' : -1 < m := by exact_mod_cast h2
  obtain rfl : m = 0 := by omega
  simpa using hm'

include he in
theorem isOrientationPreserving_closureMap :
    IsOrientationPreserving (Skein.thickeningOrientation S.orientation) N.orientation
      (closureMap e) := by
  have hv : ∀ h : openUnitInterval, PreservesOrientationAt Skein.heightOrientation
      ManifoldOrientation.real Subtype.val h := fun h =>
    ManifoldOrientation.isOrientationPreserving_restrict _ _ h
  have hg : IsOrientationPreserving Skein.heightOrientation TQFT.circleOrientation
      fun h : openUnitInterval => Circle.exp (2 * π * h) := fun h =>
    PreservesOrientationAt.comp (g := Circle.exp) (TQFT.isOrientationPreserving_circleExp _)
      ((preservesOrientationAt_line_of_deriv_pos (g := fun s : ℝ => 2 * π * s)
        (by simp [pi_pos])).comp (hv h) ((differentiableAt_id.const_mul _).mdifferentiableAt)
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)))
      (contMDiff_circleExp.mdifferentiableAt (n := ∞) (by simp))
      (((differentiableAt_id.const_mul _).mdifferentiableAt).comp h
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)))
  have hgd : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun h : openUnitInterval => Circle.exp (2 * π * h) :=
    contMDiff_circleExp.comp ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_subtype_val)
  let g : openUnitInterval → Circle := fun h => Circle.exp (2 * π * h)
  have hp : IsOrientationPreserving (Skein.thickeningOrientation S.orientation)
      (S.orientation.prod TQFT.circleOrientation) (Prod.map id g) :=
    (isOrientationPreserving_id S.orientation).prodMap hg mdifferentiable_id
      (hgd.mdifferentiable (by simp))
  show IsOrientationPreserving _ _ (⇑e ∘ Prod.map id g)
  exact he.comp hp (e.mdifferentiable (by simp))
    (mdifferentiable_id.prodMap (hgd.mdifferentiable (by simp)))

/-- The closure of a skein of the thickened surface round the circle. -/
def closure (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra S.orientation R A →ₗ[R] SkeinModule N.orientation R A :=
  SkeinModule.map R A (contMDiff_closureMap e) (injective_closureMap e)
    (isOrientationPreserving_closureMap e he)

section Cylinder

variable {T : ClosedOrientedManifold 2}

/-- The thickened surface, its orientation reversed, in the bent cylinder. -/
def cylinderMap (q : T.reverse.carrier × openUnitInterval) :
    (Bordism.bentCylinder T).carrier :=
  ((q.1, ⟨1 - (q.2 : ℝ), by linarith [q.2.2.2], by linarith [q.2.2.1]⟩) :
    T.carrier × Icc (0 : ℝ) 1)

theorem contMDiff_cylinderMap :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ (cylinderMap (T := T)) :=
  contMDiff_fst.prodMk (contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨(continuous_const.sub (continuous_subtype_val.comp continuous_snd)).subtype_mk _,
      (contDiff_const.sub contDiff_id).contMDiff.comp
        (contMDiff_subtype_val.comp contMDiff_snd)⟩)

theorem isInteriorPoint_cylinderMap (q : T.reverse.carrier × openUnitInterval) :
    (collarModel 2).IsInteriorPoint (cylinderMap (T := T) q) := by
  show ((q.1, ⟨1 - (q.2 : ℝ), by linarith [q.2.2.2], by linarith [q.2.2.1]⟩) :
    T.carrier × Icc (0 : ℝ) 1) ∈ ((𝓡 2).prod (𝓡∂ 1)).interior (T.carrier × Icc (0 : ℝ) 1)
  rw [ModelWithCorners.interior_prod]
  exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior
    ⟨by show (0 : ℝ) < 1 - q.2; linarith [q.2.2.2], by show 1 - (q.2 : ℝ) < 1; linarith [q.2.2.1]⟩⟩

theorem injective_cylinderMap : Injective (cylinderMap (T := T)) := fun p q h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext h₁ (Subtype.ext (sub_right_injective (congrArg Subtype.val h₂ :)))

theorem isOrientationPreserving_cylinderMap :
    IsOrientationPreserving (Skein.thickeningOrientation T.reverse.orientation)
      (Bordism.bentCylinder T).orientation (cylinderMap (T := T)) := by
  let g : openUnitInterval → Icc (0 : ℝ) 1 := fun h =>
    ⟨1 - (h : ℝ), by linarith [h.2.2], by linarith [h.2.1]⟩
  have hgd : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ g := contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨(continuous_const.sub continuous_subtype_val).subtype_mk _,
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_subtype_val⟩
  have hg : IsOrientationPreserving Skein.heightOrientation (-ManifoldOrientation.Icc 0 1) g :=
    fun h => PreservesOrientationAt.of_comp_left (g := (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
      (o'' := -ManifoldOrientation.real)
      (preservesOrientationAt_neg_neg_iff.2 (isOrientationPreserving_intervalVal _))
      ((preservesOrientationAt_line_of_deriv_neg (g := fun s : ℝ => 1 - s) (by simp)).comp
        (ManifoldOrientation.isOrientationPreserving_restrict _ _ h)
        ((differentiableAt_id.const_sub _).mdifferentiableAt)
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)))
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
      (hgd.mdifferentiableAt (by simp))
  have e₀ : T.cylinderOrientation = (-T.orientation).prod (-ManifoldOrientation.Icc 0 1) := by
    have h1 : (-T.orientation).prod (ManifoldOrientation.Icc 0 1) = -T.cylinderOrientation :=
      ManifoldOrientation.ext (funext fun p => prodOrientation_neg_left _ _)
    rw [← ManifoldOrientation.neg_prod_right, h1, neg_neg]
  show IsOrientationPreserving ((-T.orientation).prod Skein.heightOrientation)
    T.cylinderOrientation (Prod.map id g)
  rw [e₀]
  exact (isOrientationPreserving_id _).prodMap hg mdifferentiable_id
    (hgd.mdifferentiable (by simp))

end Cylinder

/-- A skein of the thickened surface in the bent cylinder, glued to the reversed bent cylinder
without link, has the value of its closure, up to one factor. -/
theorem exists_thetaValue_bentDouble {p : ℕ} {a : ℂˣ}
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) {T : ClosedOrientedManifold 2}
    {l : Submodule ℝ (RealFirstCohomology T.carrier)} (hl : IsLagrangian T.cupForm l)
    {l' : Submodule ℝ (RealFirstCohomology T.reverse.carrier)}
    (hl' : IsLagrangian T.reverse.cupForm l') {N : ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier]
    (e : (T.reverse.carrier × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving (T.reverse.orientation.prod TQFT.circleOrientation)
      N.orientation e)
    (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue p a K v →
      v = Φ (SkeinModule.mk N.orientation ℂ a K)) :
    let x₀ : WeightedBordism ExtendedSurface.empty
        (ExtendedSurface.disjointUnion ⟨T.reverse, l', hl'⟩ ⟨T, l, hl⟩) :=
      ⟨Bordism.bentCylinder T, 0⟩
    ∃ w : ℤ, ∀ (K : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (T.reverse.carrier × openUnitInterval))
        (hK hE),
      θ ((x₀.withLink (K.map contMDiff_cylinderMap injective_cylinderMap
          isOrientationPreserving_cylinderMap.injective_mfderiv) hK).comp
        (x₀.withLink (FramedLink.emptyLink _ _) hE).reverse) =
      LinkDiagram.bhmvKappa p a ^ w *
        Φ (closure e he ℂ a (SkeinAlgebra.mk T.reverse.orientation ℂ a K)) := by
  intro x₀
  obtain ⟨Ψ, hΨ, hΨo⟩ := Bordism.exists_diffeomorph_bentDouble T N e he
  refine ⟨(x₀.comp x₀.reverse).weight, fun K hK hE => ?_⟩
  -- the half turn is a squeezed whole turn
  let G : ℝ → ℝ := fun y => Real.sigmoid y / 2
  have hG : ∀ y, G y ∈ Ioo (0 : ℝ) 1 := fun y =>
    ⟨half_pos (Real.sigmoid_pos y), show Real.sigmoid y / 2 < 1 by linarith [Real.sigmoid_lt_one y]⟩
  have hGs : ContDiff ℝ ∞ G := (contDiff_sigmoid.of_le le_top).div_const _
  have hGd : ∀ y, 0 < deriv G y := fun y => by
    rw [((Real.hasDerivAt_sigmoid y).div_const 2).deriv]
    exact half_pos (mul_pos (Real.sigmoid_pos y) (sub_pos.2 (Real.sigmoid_lt_one y)))
  let f : T.reverse.carrier × openUnitInterval → N.carrier :=
    closureMap e ∘ Skein.reparam G hG
  have hr : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Skein.reparam G hG : T.reverse.carrier × openUnitInterval → _) :=
    (Skein.contMDiff_reparam (I := 𝓡 2) (F := T.reverse.carrier) (G := fun _ => G)
      (hGs.comp contDiff_snd) fun _ => hG).comp (contMDiff_const (c := (0 : ℝ)) |>.prodMk
        contMDiff_id)
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ f := (contMDiff_closureMap e).comp hr
  have hfi : Injective f := (injective_closureMap e).comp
    (Skein.injective_reparam hG (strictMono_of_deriv_pos hGd).injective)
  have hfo : IsOrientationPreserving (Skein.thickeningOrientation T.reverse.orientation)
      N.orientation f := (isOrientationPreserving_closureMap e he).comp
    (Skein.isOrientationPreserving_reparam _ hGs hG hGd)
    ((contMDiff_closureMap e).mdifferentiable (by simp)) (hr.mdifferentiable (by simp))
  have hcl : closure e he ℂ a (SkeinAlgebra.mk T.reverse.orientation ℂ a K) =
      SkeinModule.mk N.orientation ℂ a (K.map hf hfi hfo.injective_mfderiv) := by
    refine Eq.trans ?_ (SkeinModule.map_mk (R := ℂ) (A := a) hf hfi hfo K)
    refine LinearMap.congr_fun (Skein.map_comp_reparam (R := ℂ) (A := a) hGs hG hGd
      (contMDiff_closureMap e) (injective_closureMap e) (isOrientationPreserving_closureMap e he)
      (isOrientationPreserving_closureMap e he).injective_mfderiv hf hfi hfo).symm _
  rw [hcl]
  set W := (x₀.withLink (K.map contMDiff_cylinderMap injective_cylinderMap
    isOrientationPreserving_cylinderMap.injective_mfderiv) hK).comp
      (x₀.withLink (FramedLink.emptyLink _ _) hE).reverse
  let Ψ' : W.bordism.carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ N.carrier := Ψ
  refine LinkedBordism.thetaValue_eq_apply_of_diffeomorph hθ hΦ W Ψ' hΨo _ ?_
  refine (LinkedBordism.image_support_comp _ _ (g := Ψ')
    fun x _ => Ψ'.mdifferentiable (by simp) x).trans ?_
  have hE' : (x₀.withLink (FramedLink.emptyLink _ _) hE).reverse.link.support = ∅ := by
    show (FramedLink.emptyLink (collarModel 2) x₀.bordism.carrier).support = ∅
    simp [FramedLink.support, FramedLink.emptyLink]
  rw [hE', image_empty, union_empty]
  refine (congrArg (image _) (FramedLink.support_map K contMDiff_cylinderMap injective_cylinderMap
    isOrientationPreserving_cylinderMap.injective_mfderiv)).trans ?_
  rw [FramedLink.support_map]
  refine (image_image_tangentMap (fun v _ => contMDiff_cylinderMap.mdifferentiable (by simp) _)
    fun v hv => ?_).trans (image_tangentMap_congr fun v _ => .of_forall fun z => ?_)
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
    exact (Ψ'.mdifferentiable (by simp) _).comp _ ((LinkedBordism.isLocalDiffeomorphAt_inl _ _
      (hK i t)).mdifferentiableAt (by simp))
  · show Ψ _ = closureMap e (Skein.reparam G hG z)
    refine (hΨ _).trans (congrArg (fun u => e (z.1, Circle.exp u)) ?_)
    show π * (1 - (1 - (z.2 : ℝ))) = 2 * π * (Real.sigmoid (Skein.lineHeight z.2) / 2)
    rw [← Skein.coe_lineHeight_symm, Skein.lineHeight.symm_apply_apply]
    ring

end Canon.TraceClosure

end
