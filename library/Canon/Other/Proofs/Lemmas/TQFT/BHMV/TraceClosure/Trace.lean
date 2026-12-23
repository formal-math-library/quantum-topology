import Canon.Other.Proofs.Lemmas.LinearAlgebra.TracialFunctional
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Finiteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SurjectiveQuotient
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Vanishing

/-!
# The value of a closure is the trace of the skein

Turning the circle half round exchanges the two factors of a closed product, and closures of
skeins killed by the representation have value zero, so the value of a closure is a tracial
functional of the operator: a multiple of its trace.

## Main results

* `Canon.TraceClosure.closure_mul_comm`
* `Canon.TraceClosure.finrank_mul_apply_closure`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.TraceClosure

variable {S : ClosedOrientedManifold 2} {N : ClosedOrientedManifold 3}
  (e : (S.carrier × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
  (he : IsOrientationPreserving (S.orientation.prod TQFT.circleOrientation) N.orientation e)

/-- The product of the surface with the circle, turned along the circle by `s` half turns. -/
def halfTurn (s : ℝ) : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier :=
  e.symm.trans (((Diffeomorph.refl (𝓡 2) S.carrier ∞).prodCongr
    { toEquiv := Equiv.mulLeft (Circle.exp (π * s))
      contMDiff_toFun := contMDiff_const.mul contMDiff_id
      contMDiff_invFun := contMDiff_const.mul contMDiff_id }).trans e)

theorem halfTurn_apply (s : ℝ) (y : S.carrier) (z : Circle) :
    halfTurn e s (e (y, z)) = e (y, Circle.exp (π * s) * z) := by
  show e (Prod.map id (fun w => Circle.exp (π * s) * w) (e.symm (e (y, z)))) = _
  rw [e.symm_apply_apply]
  rfl

theorem halfTurn_one_closureMap_raise (q : S.carrier × openUnitInterval) :
    halfTurn e 1 (closureMap e (Skein.raise q)) = closureMap e (Skein.lower q) := by
  refine (halfTurn_apply e 1 _ _).trans (congrArg (fun z => e (q.1, z)) ?_)
  rw [← Circle.exp_add, Circle.exp_eq_exp]
  refine ⟨1, ?_⟩
  show π * 1 + 2 * π * ((1 + (q.2 : ℝ)) / 2) = 2 * π * ((q.2 : ℝ) / 2) + (1 : ℤ) * (2 * π)
  push_cast
  ring

theorem halfTurn_one_closureMap_lower (q : S.carrier × openUnitInterval) :
    halfTurn e 1 (closureMap e (Skein.lower q)) = closureMap e (Skein.raise q) := by
  refine (halfTurn_apply e 1 _ _).trans (congrArg (fun z => e (q.1, z)) ?_)
  rw [← Circle.exp_add]
  refine congrArg Circle.exp ?_
  show π * 1 + 2 * π * ((q.2 : ℝ) / 2) = 2 * π * ((1 + (q.2 : ℝ)) / 2)
  ring

/-- Turning a link half round the circle does not change its class. -/
theorem mk_map_halfTurn (R : Type*) [CommRing R] (A : Rˣ) (K : FramedLink (𝓡 3) N.carrier)
    {hinj himm} :
    SkeinModule.mk N.orientation R A (K.map (halfTurn e 1).contMDiff hinj himm) =
      SkeinModule.mk N.orientation R A K := by
  have hsm : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × N.carrier => halfTurn e q.1 q.2 :=
    e.contMDiff.comp (((e.symm.contMDiff.comp contMDiff_snd).fst).prodMk
      ((contMDiff_circleExp.comp ((contDiff_const.mul contDiff_id).contMDiff.comp
        contMDiff_fst)).mul (e.symm.contMDiff.comp contMDiff_snd).snd))
  have h0 : ⇑(halfTurn e 0) = id := funext fun z => by
    obtain ⟨⟨y, w⟩, rfl⟩ := e.surjective z
    show halfTurn e 0 (e (y, w)) = e (y, w)
    rw [halfTurn_apply, mul_zero, Circle.exp_zero, one_mul]
  refine ((SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ (K.isotopyStep_map_family hsm
    (fun s => (halfTurn e s).injective)
    (fun s x => (bijective_differential ((halfTurn e s).isLocalDiffeomorph x) (by simp)).injective)
    h0 rfl contMDiff_id (halfTurn e 1).contMDiff injective_id hinj
    (isOrientationPreserving_id N.orientation).injective_mfderiv himm))).symm).trans
    (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_))
  rw [FramedLink.support_map, tangentMap_id, image_id]

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- Closures do not see the order of a product. -/
theorem closure_mul_comm (x y : SkeinAlgebra S.orientation R A) :
    closure e he R A (x * y) = closure e he R A (y * x) := by
  induction x using SkeinAlgebra.induction_on with
  | h0 => rw [zero_mul, mul_zero]
  | hadd x x' h h' => rw [add_mul, mul_add, map_add, map_add, h, h']
  | hmk r L =>
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
    refine congrArg (r • ·) ?_
    induction y using SkeinAlgebra.induction_on with
    | h0 => rw [zero_mul, mul_zero]
    | hadd y y' h h' => rw [add_mul, mul_add, map_add, map_add, h, h']
    | hmk r K =>
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
      refine congrArg (r • ·) ?_
      rw [SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk]
      show SkeinModule.map R A _ _ _ (SkeinModule.mk _ R A _) =
        SkeinModule.map R A _ _ _ (SkeinModule.mk _ R A _)
      rw [SkeinModule.map_mk, SkeinModule.map_mk, ← mk_map_halfTurn e R A
        (hinj := (halfTurn e 1).injective) (himm := fun z =>
          (bijective_differential ((halfTurn e 1).isLocalDiffeomorph z) (by simp)).injective)]
      refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
      refine ((FramedLink.support_map _ _ _ _).trans (congrArg (image _)
        ((FramedLink.support_map _ _ _ _).trans (congrArg (image _)
        ((FramedLink.support_union _ _ _).trans (congrArg₂ (· ∪ ·) (FramedLink.support_map _ _ _ _)
        (FramedLink.support_map _ _ _ _))))))).trans ?_
      refine Eq.trans ?_ ((FramedLink.support_map _ _ _ _).trans (congrArg (image _)
        ((FramedLink.support_union _ _ _).trans (congrArg₂ (· ∪ ·) (FramedLink.support_map _ _ _ _)
        (FramedLink.support_map _ _ _ _))))).symm
      simp only [image_union]
      have hc := fun v : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (S.carrier × openUnitInterval) =>
        (contMDiff_closureMap e).mdifferentiable (by simp) v.proj
      have ht := (halfTurn e 1).mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
      rw [image_image_tangentMap (fun v _ => hc v) (fun v _ => ht _),
        image_image_tangentMap (fun v _ => hc v) (fun v _ => ht _), union_comm]
      refine congrArg₂ (· ∪ ·) ?_ ?_
      · rw [image_image_tangentMap (fun v _ => Skein.contMDiff_lower.mdifferentiable (by simp) _)
          fun v _ => (ht _).comp _ ((contMDiff_closureMap e).mdifferentiable (by simp) _),
          image_image_tangentMap (fun v _ => Skein.contMDiff_raise.mdifferentiable (by simp) _)
          fun v _ => (contMDiff_closureMap e).mdifferentiable (by simp) _]
        exact image_tangentMap_congr fun v _ =>
          .of_forall fun z => halfTurn_one_closureMap_lower e z
      · rw [image_image_tangentMap (fun v _ => Skein.contMDiff_raise.mdifferentiable (by simp) _)
          fun v _ => (ht _).comp _ ((contMDiff_closureMap e).mdifferentiable (by simp) _),
          image_image_tangentMap (fun v _ => Skein.contMDiff_lower.mdifferentiable (by simp) _)
          fun v _ => (contMDiff_closureMap e).mdifferentiable (by simp) _]
        exact image_tangentMap_congr fun v _ =>
          .of_forall fun z => halfTurn_one_closureMap_raise e z

/-- The closure of the empty skein is the empty link. -/
theorem closure_one :
    closure e he R A 1 = SkeinModule.mk N.orientation R A (FramedLink.emptyLink _ _) := by
  show SkeinModule.map R A _ _ _ (SkeinModule.mk _ R A _) = _
  rw [SkeinModule.map_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  simp [FramedLink.support, FramedLink.emptyLink, FramedLink.map]

/-- The dimension of the state space times the value of the closure of a skein is the trace of the
skein times the value of the product with the circle. -/
theorem finrank_mul_apply_closure [ConnectedSpace S.carrier] [ConnectedSpace N.carrier] {p : ℕ}
    (hp : 3 ≤ p) {a : ℂˣ} (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) {genera : List ℕ}
    {c : S.carrier × openUnitInterval → standardHandlebodyUnion genera}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation S.orientation)
      (standardHandlebodyOrientation genera) c)
    (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue p a K v →
      v = Φ (SkeinModule.mk N.orientation ℂ a K))
    (x : SkeinAlgebra S.orientation ℂ a) :
    (Module.finrank ℂ (bhmvStateSpace ℂ a genera) : ℂ) * Φ (closure e he ℂ a x) =
      LinearMap.trace ℂ _ (bhmvRepresentation ℂ a hc x) *
        Φ (SkeinModule.mk N.orientation ℂ a (FramedLink.emptyLink _ _)) := by
  have h2p : orderOf a = 2 * p := (IsPrimitiveRoot.coe_units_iff.1 ha).eq_orderOf.symm
  have : Module.Finite ℂ (bhmvStateSpace ℂ a genera) :=
    BHMVPlanar.finite_bhmvStateSpace (orderOf_pos_iff.1 (by omega)) (fun h => by
      have := Nat.le_of_dvd (by norm_num) (h2p ▸ orderOf_dvd_of_pow_eq_one h)
      omega) genera
  obtain ⟨ψ, hψ, hψop⟩ := BHMVPlanar.exists_surjective_algHom_isTQFTOperator hp ha hc
  obtain rfl := eq_bhmvRepresentation_of_isTQFTOperator hc hψop
  obtain ⟨σ, hσ⟩ := (bhmvRepresentation ℂ a hc).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hψ)
  let φ : Module.End ℂ (bhmvStateSpace ℂ a genera) →ₗ[ℂ] ℂ := (Φ.comp (closure e he ℂ a)).comp σ
  have hfac : ∀ y, φ (bhmvRepresentation ℂ a hc y) = Φ (closure e he ℂ a y) := fun y => by
    show Φ (closure e he ℂ a (σ (bhmvRepresentation ℂ a hc y))) = _
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    refine apply_closure_eq_zero e he hp ha hc Φ hΦ ?_
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hσ _
  have hcomm : ∀ f g, φ (f * g) = φ (g * f) := fun f g => by
    obtain ⟨y, rfl⟩ := hψ f
    obtain ⟨z, rfl⟩ := hψ g
    rw [← map_mul, ← map_mul, hfac, hfac, closure_mul_comm e he]
  rw [← hfac, ← closure_one e he, ← hfac, map_one]
  exact finrank_mul_eq_trace_mul φ hcomm _

end Canon.TraceClosure

end
