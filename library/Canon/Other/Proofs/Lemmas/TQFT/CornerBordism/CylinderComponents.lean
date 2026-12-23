import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.DiffeomorphCylinderLeft
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.DiffeomorphCylinderRight
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.LeftUnitComponents
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.RightUnitComponents
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureReparam

/-!
# Cylinders of diffeomorphisms and components

A bordism with corners keeps its components when the cylinder over the cylinder of a
diffeomorphism is glued along one of its sides, and the equivalence that absorbs this cylinder may
be taken to keep them.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X₀ X Y Z : ClosedOrientedManifold d} {W₀ W W' W₁ : Bordism X Y}

/-- An equivalence can be inverted along with its map of components. -/
theorem IsEquivalentVia.symm {M M' : CornerBordism W W'} {f} (h : IsEquivalentVia M M' f)
    {g : ConnectedComponents M'.carrier → ConnectedComponents M.carrier}
    (hg : ∀ c, g (f c) = c) : IsEquivalentVia M' M g := by
  obtain ⟨φ, hφ, hb, ht, hi, ho, hn⟩ := h
  refine ⟨φ.symm, hφ.symm_diffeomorph,
    fun w ↦ (hb w).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm,
    fun w ↦ (ht w).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm,
    fun x ↦ (hi x).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm,
    fun y ↦ (ho y).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm, fun p ↦ ?_⟩
  calc ConnectedComponents.mk (φ.symm p) = g (f (ConnectedComponents.mk (φ.symm p))) := (hg _).symm
    _ = g (ConnectedComponents.mk p) := by rw [← hn, φ.apply_symm_apply]

/-- The map of components of an equivalence is bijective. -/
theorem IsEquivalentVia.bijective {M M' : CornerBordism W W'} {f} (h : IsEquivalentVia M M' f) :
    Function.Bijective f := by
  obtain ⟨φ, -, -, -, -, -, hn⟩ := h
  rw [show f = φ.continuous.connectedComponentsMap from funext fun c ↦ by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    exact (hn p).symm]
  refine Function.bijective_iff_has_inverse.2
    ⟨φ.symm.continuous.connectedComponentsMap, fun c ↦ ?_, fun c ↦ ?_⟩ <;>
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  · exact congrArg ConnectedComponents.mk (φ.symm_apply_apply p)
  · exact congrArg ConnectedComponents.mk (φ.apply_symm_apply p)

/-- Reparametrising bottom and top keeps an equivalence and its map of components. -/
theorem IsEquivalentVia.reparam {M M' : CornerBordism W W'} {f} (h : IsEquivalentVia M M' f)
    (a : Bordism.Iso W₀ W) (b : Bordism.Iso W' W₁) :
    IsEquivalentVia ((M.precomp a).postcomp b) ((M'.precomp a).postcomp b) f := by
  obtain ⟨φ, hφ, hb, ht, hi, ho, hn⟩ := h
  exact ⟨φ, hφ, fun w ↦ ((a.toDiffeomorph.continuous.prodMap continuous_id).tendsto'
      (w, (0 : EuclideanHalfSpace 1)) (a.toDiffeomorph w, 0) rfl).eventually
      (hb (a.toDiffeomorph w)),
    fun w ↦ ((b.toDiffeomorph.symm.continuous.prodMap continuous_id).tendsto'
      (w, (0 : EuclideanHalfSpace 1)) (b.toDiffeomorph.symm w, 0) rfl).eventually
      (ht (b.toDiffeomorph.symm w)), hi, ho, hn⟩

section Right

variable (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
  (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ) (M : CornerBordism W W')

theorem bijective_connectedComponentsMap_hcomp_cylinder :
    Function.Bijective
      (M.hgluing (refl (Bordism.cylinder ψ hψ))).continuous_inl.connectedComponentsMap :=
  bijective_connectedComponentsMap_hcomp_refl M

/-- The cylinder of a diffeomorphism is absorbed at the target, each component going to itself. -/
theorem isEquivalentVia_hcomp_cylinder :
    IsEquivalentVia ((M.postcompTarget ψ hψ).precomp (Bordism.Iso.compCylinder W ψ hψ))
      ((M.hcomp (refl (Bordism.cylinder ψ hψ))).postcomp (Bordism.Iso.compCylinder W' ψ hψ))
      (M.hgluing (refl (Bordism.cylinder ψ hψ))).continuous_inl.connectedComponentsMap := by
  obtain ⟨F, hF, hb, ht, hi, ho, hn⟩ := isEquivalentVia_rightUnit M
  exact ⟨F, hF, hb, ht, hi, fun z ↦ (((ψ.symm.continuous.prodMap continuous_id).prodMap
    continuous_id).tendsto' (z, (0 : EuclideanHalfSpace 1)) ((ψ.symm z.1, z.2), 0) rfl).eventually
      (ho (ψ.symm z.1, z.2)), hn⟩

end Right

section Left

variable (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
  (hφ : IsOrientationPreserving X₀.orientation X.orientation φ) (M : CornerBordism W W')

/-- The cylinder of a diffeomorphism is absorbed at the source, each component going to itself. -/
theorem isEquivalentVia_cylinder_hcomp :
    IsEquivalentVia ((M.precompSource φ hφ).precomp (Bordism.Iso.cylinderComp φ hφ W))
      (((refl (Bordism.cylinder φ hφ)).hcomp M).postcomp (Bordism.Iso.cylinderComp φ hφ W'))
      ((refl (Bordism.cylinder φ hφ)).hgluing M).continuous_inr.connectedComponentsMap := by
  set M₀ := M.precompSource φ hφ
  let h := isReparam_cylinder_hgluing φ hφ M
  let D : ((refl X₀.idCylinder).hcomp M₀).carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯
      ((refl (Bordism.cylinder φ hφ)).hcomp M).carrier := h.diffeomorph
  have key : IsEquivalentVia
      (((refl X₀.idCylinder).hcomp M₀).postcomp (Bordism.Iso.cylinderShift φ hφ W'))
      (((refl (Bordism.cylinder φ hφ)).hcomp M).precomp (Bordism.Iso.cylinderShift φ hφ W))
      D.continuous.connectedComponentsMap :=
    isEquivalentVia_hcomp_precompSource φ hφ M
  have e := (isEquivalentVia_leftUnit M₀).reparam (Bordism.Iso.cylinderShift φ hφ W).symm
    (Bordism.Iso.refl _)
  have e' := key.reparam (Bordism.Iso.cylinderShift φ hφ W).symm
    ((Bordism.Iso.cylinderShift φ hφ W').symm.trans (Bordism.Iso.leftUnit (W'.precomp φ hφ)))
  obtain ⟨F, hF, hb, ht, hi, ho, hn⟩ := e
  obtain ⟨F', hF', hb', ht', hi', ho', hn'⟩ := e'
  refine ⟨F.trans F', hF'.comp hF (F'.mdifferentiable (by simp)) (F.mdifferentiable (by simp)),
    fun w ↦ ?_, fun w ↦ ?_, fun x ↦ ?_, fun y ↦ ?_, fun p ↦ ?_⟩
  · filter_upwards [hb w, hb' w] with p hp hp'
    obtain ⟨v, t⟩ := p
    refine (congrArg F' hp).trans (hp'.trans ?_)
    exact congrArg (fun q ↦ ((refl (Bordism.cylinder φ hφ)).hcomp M).botCollar (q, t))
      ((Bordism.Iso.cylinderShift φ hφ W).toDiffeomorph.apply_symm_apply v)
  · filter_upwards [ht w, ht' w] with p hp hp'
    obtain ⟨v, t⟩ := p
    refine (congrArg F' hp).trans (Eq.trans (congrArg F' ?_) hp')
    exact congrArg (fun q ↦ ((refl X₀.idCylinder).hcomp M₀).topCollar (q, t))
      ((Bordism.Iso.cylinderShift φ hφ W').toDiffeomorph.symm_apply_apply _).symm
  · filter_upwards [hi x, hi' x] with p hp hp'
    exact (congrArg F' hp).trans hp'
  · filter_upwards [ho y, ho' y] with p hp hp'
    exact (congrArg F' hp).trans hp'
  · exact (hn' (F p)).trans (congrArg D.continuous.connectedComponentsMap (hn p))

theorem bijective_connectedComponentsMap_cylinder_hcomp :
    Function.Bijective
      ((refl (Bordism.cylinder φ hφ)).hgluing M).continuous_inr.connectedComponentsMap :=
  (isEquivalentVia_cylinder_hcomp φ hφ M).bijective

end Left

end Canon.CornerBordism

end
