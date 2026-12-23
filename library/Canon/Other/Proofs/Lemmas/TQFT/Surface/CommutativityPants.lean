import Canon.Other.Proofs.Lemmas.Manifold.Pants.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleSegments
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Exchange
import Canon.Other.Proofs.TQFT.Pants

/-!
# The pairs of pants are commutative

The half turn `z ↦ -z` of the band exchanges the two ovals and turns the outer curve by half a
turn, which is isotopic to the identity. So exchanging the two circles changes neither pair of
pants.

## Main results

* `Canon.TQFT.braiding_comp_pantsMul`;
* `Canon.TQFT.pantsComul_comp_braiding`.
-/

open CategoryTheory MonoidalCategory Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Manifold.PantsDomain

/-- The half turn of the band. -/
def halfTurn (z : domain.Surface) : domain.Surface :=
  ⟨-domain.val z, by
    have h : domain.val z ∈ band := domain.val_mem z
    show -domain.val z ∈ band
    simpa only [band, mem_ofPred_eq, neg_sq] using h⟩

theorem val_halfTurn (z : domain.Surface) : domain.val (halfTurn z) = -domain.val z :=
  rfl

theorem involutive_halfTurn : Involutive halfTurn := fun z ↦
  domain.val_injective (by rw [val_halfTurn, val_halfTurn, neg_neg])

theorem continuous_halfTurn : Continuous halfTurn :=
  domain.isEmbedding_val.continuous_iff.2 domain.continuous_val.neg

/-- The half turn exchanges the collars of the two ovals. -/
theorem halfTurn_ovalCollar (p : (Circle ⊕ Circle) × EuclideanHalfSpace 1) :
    halfTurn (ovalCollar p) = ovalCollar (p.1.swap, p.2) := by
  refine domain.val_injective ?_
  rcases p with ⟨u | u, s⟩
  · rfl
  · exact neg_neg (rightCollar (u, halfLineCoord s))

/-- The half turn turns the collar of the outer curve by half a turn. -/
theorem halfTurn_outerBandCollar {u w : Circle} (h : (w : ℂ) = -u) (s : EuclideanHalfSpace 1) :
    halfTurn (outerBandCollar (u, s)) = outerBandCollar (w, s) := by
  refine domain.val_injective ?_
  show -outerCollar (u, halfLineCoord s) = outerCollar (w, halfLineCoord s)
  simp only [outerCollar, h, mul_neg, neg_sq, neg_mul]

theorem contMDiff_halfTurn :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ halfTurn := fun z ↦ by
  obtain ⟨Γ, -, hΓ⟩ := TQFT.exists_circle_rotation Real.pi
  have hw : ∀ u, (Γ u : ℂ) = -u := fun u ↦ by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    simp [hΓ, Circle.exp_add]
  by_cases hz : z ∈ domain.collar '' {p | p.2 = 0}
  · obtain ⟨⟨(u | u) | u, s⟩, -, rfl⟩ := hz
    · exact ((isLocalDiffeomorph_ovalCollar (.inl u, s)).contMDiffAt_comp_iff_o).1 <|
        ((isLocalDiffeomorph_ovalCollar.contMDiff).comp
          ((Diffeomorph.sumComm (𝓡 1) Circle ∞ Circle).contMDiff.prodMap contMDiff_id)
          (.inl u, s)).congr_of_eventuallyEq (.of_forall halfTurn_ovalCollar)
    · exact ((isLocalDiffeomorph_ovalCollar (.inr u, s)).contMDiffAt_comp_iff_o).1 <|
        ((isLocalDiffeomorph_ovalCollar.contMDiff).comp
          ((Diffeomorph.sumComm (𝓡 1) Circle ∞ Circle).contMDiff.prodMap contMDiff_id)
          (.inr u, s)).congr_of_eventuallyEq (.of_forall halfTurn_ovalCollar)
    · exact ((isLocalDiffeomorph_outerBandCollar (u, s)).contMDiffAt_comp_iff_o).1 <|
        ((isLocalDiffeomorph_outerBandCollar.contMDiff).comp
          (Γ.contMDiff.prodMap contMDiff_id) (u, s)).congr_of_eventuallyEq
          (.of_forall fun p ↦ halfTurn_outerBandCollar (hw p.1) p.2)
  · have hz' : halfTurn z ∉ domain.collar '' {p | p.2 = 0} := fun h ↦ hz <| by
      rw [← domain.val_mem_image_zero_iff] at h ⊢
      change _ ∈ collars '' _ at h
      show _ ∈ collars '' _
      rw [collars_image_zero, val_halfTurn] at *
      simpa only [mem_ofPred_eq, neg_sq] using h
    exact (domain.isLocalDiffeomorphAt_val hz').contMDiffAt_of_comp_o
      continuous_halfTurn.continuousAt
      (((ContinuousLinearEquiv.neg ℝ (M := ℂ)).toDiffeomorph.contMDiff).comp
        domain.contMDiff_val z)

/-- The half turn as a diffeomorphism. -/
def halfTurnDiffeo :
    domain.Surface ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯ domain.Surface where
  toFun := halfTurn
  invFun := halfTurn
  left_inv := involutive_halfTurn
  right_inv := involutive_halfTurn
  contMDiff_toFun := contMDiff_halfTurn
  contMDiff_invFun := contMDiff_halfTurn

/-- The half turn preserves the orientation of the band. -/
theorem isOrientationPreserving_halfTurn :
    IsOrientationPreserving (-domain.orientation) (-domain.orientation) halfTurnDiffeo := by
  let c := Diffeomorph.sumComm (𝓡 1) Circle ∞ Circle
  let o := TQFT.circleOrientation.sum TQFT.circleOrientation
  have hc : IsOrientationPreserving o o c := isOrientationPreserving_sumComm _ _ (n := ∞)
  have hm := isLocalDiffeomorph_ovalCollar.mdifferentiable (by simp)
  have h := (isOrientationReversing_ovalCollar.comp
    (hc.prodMap (isOrientationPreserving_id (ManifoldOrientation.halfSpace 1))
      (c.mdifferentiable (by simp)) mdifferentiable_id) hm
    ((c.mdifferentiable (by simp)).prodMap mdifferentiable_id)) (Sum.inl 1, 0)
  have h₁ : PreservesOrientationAt (-domain.orientation) (-domain.orientation) halfTurnDiffeo
      (ovalCollar (Sum.inl 1, 0)) := by
    refine PreservesOrientationAt.of_comp_right
      (isOrientationReversing_ovalCollar (Sum.inl 1, 0))
      (PreservesOrientationAt.congr h (.of_forall fun q ↦ halfTurn_ovalCollar q)) ?_ (hm _)
    exact halfTurnDiffeo.mdifferentiable (by simp) _
  have : ConnectedSpace domain.Surface := connectedSpace_surface
  exact fun q ↦ h₁.of_isPreconnected isPreconnected_univ
    (fun y _ ↦ (contMDiff_halfTurn y).of_le (WithTop.coe_le_coe.2 le_top))
    (fun y _ ↦ bijective_differential (halfTurnDiffeo.isLocalDiffeomorph y) (by simp))
    (mem_univ _) (mem_univ q)

end Canon.Manifold.PantsDomain

namespace Canon.TQFT

open Canon.Manifold

/-- Exchanging the incoming circles does not change the pair of pants. -/
theorem braiding_comp_pantsMul :
    (β_ Bord.circle Bord.circle).hom ≫
        Bord.homMk (X := Bord.circle ⊗ Bord.circle) (Y := Bord.circle) pantsMul =
      Bord.homMk (X := Bord.circle ⊗ Bord.circle) (Y := Bord.circle) pantsMul := by
  obtain ⟨Γ, hΓo, hΓ⟩ := exists_circle_rotation Real.pi
  have hw : ∀ u, (Γ u : ℂ) = -u := fun u ↦ by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    simp [hΓ, Circle.exp_add]
  have hid : Bord.ofDiffeomorph (X := Bord.circle) (Y := Bord.circle) Γ hΓo = 𝟙 _ :=
    IsDiffeoHom.eq_id_circle ⟨Γ, hΓo, rfl⟩
  let c : (Bord.circle ⊗ Bord.circle).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (Bord.circle ⊗ Bord.circle).manifold.carrier := Diffeomorph.sumComm (𝓡 1) Circle ∞ Circle
  have hc : IsOrientationPreserving (Bord.circle ⊗ Bord.circle).manifold.orientation
      (Bord.circle ⊗ Bord.circle).manifold.orientation c :=
    isOrientationPreserving_sumComm _ _ (n := ∞)
  have key : (Bord.ofDiffeomorph c hc ≫
      Bord.homMk (X := Bord.circle ⊗ Bord.circle) (Y := Bord.circle) pantsMul) ≫
        Bord.ofDiffeomorph (X := Bord.circle) (Y := Bord.circle) Γ hΓo =
      Bord.homMk (X := Bord.circle ⊗ Bord.circle) (Y := Bord.circle) pantsMul := by
    rw [Bord.ofDiffeomorph_comp_homMk, Bord.homMk_comp_ofDiffeomorph]
    exact Bord.homMk_sound ⟨PantsDomain.halfTurnDiffeo,
      PantsDomain.isOrientationPreserving_halfTurn,
      fun _ ↦ .of_forall fun p ↦ by
        show PantsDomain.halfTurn (PantsDomain.ovalCollar (c p.1, p.2)) = _
        rw [PantsDomain.halfTurn_ovalCollar]
        exact congrArg PantsDomain.ovalCollar (Prod.ext (Sum.swap_swap p.1) rfl),
      fun _ ↦ .of_forall fun p ↦ by
        show PantsDomain.halfTurn (PantsDomain.outerBandCollar (Γ.symm p.1, p.2)) = _
        exact PantsDomain.halfTurn_outerBandCollar
          (by rw [← hw, Γ.apply_symm_apply]) p.2⟩
  rw [hid, Category.comp_id] at key
  exact key

/-- Exchanging the outgoing circles does not change the reversed pair of pants. -/
theorem pantsComul_comp_braiding :
    Bord.homMk (X := Bord.circle) (Y := Bord.circle ⊗ Bord.circle) pantsComul ≫
        (β_ Bord.circle Bord.circle).hom =
      Bord.homMk (X := Bord.circle) (Y := Bord.circle ⊗ Bord.circle) pantsComul := by
  obtain ⟨Γ, hΓo, hΓ⟩ := exists_circle_rotation Real.pi
  have hw : ∀ u, (Γ u : ℂ) = -u := fun u ↦ by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    simp [hΓ, Circle.exp_add]
  have hid : Bord.ofDiffeomorph (X := Bord.circle) (Y := Bord.circle) Γ hΓo = 𝟙 _ :=
    IsDiffeoHom.eq_id_circle ⟨Γ, hΓo, rfl⟩
  let c : (Bord.circle ⊗ Bord.circle).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (Bord.circle ⊗ Bord.circle).manifold.carrier := Diffeomorph.sumComm (𝓡 1) Circle ∞ Circle
  have hc : IsOrientationPreserving (Bord.circle ⊗ Bord.circle).manifold.orientation
      (Bord.circle ⊗ Bord.circle).manifold.orientation c :=
    isOrientationPreserving_sumComm _ _ (n := ∞)
  have key : Bord.ofDiffeomorph (X := Bord.circle) (Y := Bord.circle) Γ hΓo ≫
      Bord.homMk (X := Bord.circle) (Y := Bord.circle ⊗ Bord.circle) pantsComul ≫
        Bord.ofDiffeomorph c hc =
      Bord.homMk (X := Bord.circle) (Y := Bord.circle ⊗ Bord.circle) pantsComul := by
    rw [Bord.homMk_comp_ofDiffeomorph, Bord.ofDiffeomorph_comp_homMk]
    exact Bord.homMk_sound ⟨PantsDomain.halfTurnDiffeo,
      isOrientationPreserving_neg_neg_iff.1 PantsDomain.isOrientationPreserving_halfTurn,
      fun x ↦ .of_forall fun p ↦ by
        show PantsDomain.halfTurn (PantsDomain.outerBandCollar (Γ p.1, p.2)) = _
        exact PantsDomain.halfTurn_outerBandCollar (by rw [hw, neg_neg]) p.2,
      fun _ ↦ .of_forall fun p ↦ by
        show PantsDomain.halfTurn (PantsDomain.ovalCollar (c.symm p.1, p.2)) = _
        rw [PantsDomain.halfTurn_ovalCollar]
        exact congrArg PantsDomain.ovalCollar (Prod.ext (Sum.swap_swap p.1) rfl)⟩
  rw [hid, Category.id_comp] at key
  exact key

end Canon.TQFT
