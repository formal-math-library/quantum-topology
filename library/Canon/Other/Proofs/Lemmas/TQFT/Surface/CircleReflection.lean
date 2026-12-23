import Canon.Other.Proofs.Lemmas.TQFT.Surface.CrosscapScalars
import Canon.Other.Proofs.Lemmas.TQFT.Surface.HoledDiscSymmetry

/-!
# The reflection of the circle and the mirror symmetry of the models

Complex conjugation maps the closed disc and the band of the pair of pants to themselves and
inverts every boundary circle. So without orientations the inversion of the circle passes through
the four models.

## Main definitions

* `TQFT.circleReflection`: the inversion of the circle, as a morphism without orientations.

## Main results

* `Manifold.CollaredDisc.exists_mirror`, `Manifold.PantsDomain.exists_mirror`;
* `TQFT.discFrom_circleReflection`, `TQFT.circleReflection_discTo`,
  `TQFT.pantsMul_circleReflection`, `TQFT.circleReflection_pantsComul`;
* `TQFT.mobiusHom_circleReflection`.
-/

open CategoryTheory MonoidalCategory Set Function Filter Topology Complex
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Canon.Manifold

namespace CollaredDisc

/-- The mirror of the collar is the collar at the inverse angle. -/
theorem conj_planeCollar (u : Circle) (t : ℝ) :
    conj (planeCollar (u, t)) = planeCollar (u⁻¹, t) := by
  simp [planeCollar, ← Circle.coe_inv_eq_conj]

/-- The mirror symmetry of the disc inverts its boundary circle. -/
theorem exists_mirror :
    ∃ Φ : CollaredDisc ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯ CollaredDisc,
    ∀ p, Φ (collar p) = collar (p.1⁻¹, p.2) := by
  let Φ : CollaredDisc → CollaredDisc := fun z ↦
    ⟨conj (val z), (norm_conj _).trans_le (norm_val_le z)⟩
  have hΦΦ : Involutive Φ := fun z ↦ val_injective (conj_conj (val z))
  have hcol : ∀ p, Φ (collar p) = collar (p.1⁻¹, p.2) := fun p ↦
    val_injective (conj_planeCollar _ _)
  have hs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ Φ := fun z ↦ by
    rcases lt_or_ge ‖val z‖ 1 with hz | hz
    · have hz' : ‖val (Φ z)‖ < 1 := (norm_conj _).trans_lt hz
      have hc : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ (val ∘ Φ) :=
        conjCLE.contDiff.contMDiff.comp contMDiff_val
      refine (isLocalDiffeomorphAt_val hz').contMDiffAt_of_comp_o ?_ (hc z)
      exact ((continuous_conj.comp continuous_val).subtype_mk _).continuousAt
    · obtain ⟨p, rfl⟩ := exists_collar_eq (z := z) (by linarith)
      refine (isLocalDiffeomorph_collar p).contMDiffAt_comp_iff_o.1 ?_
      rw [show Φ ∘ collar = collar ∘ Prod.map (fun u : Circle ↦ u⁻¹) id from funext hcol]
      exact (isLocalDiffeomorph_collar.contMDiff.comp
        ((HoledDisc.turn false).contMDiff.prodMap contMDiff_id)) p
  exact ⟨⟨hΦΦ.toPerm Φ, hs, hs⟩, hcol⟩

end CollaredDisc

namespace PantsDomain

/-- The square root of `1 + w` commutes with conjugation off the cut. -/
theorem conj_rootOneAdd {w : ℂ} (h : 1 + w ∈ slitPlane) :
    conj (rootOneAdd w) = rootOneAdd (conj w) := by
  have hl := log_conj (1 + w) (slitPlane_arg_ne_pi h)
  rw [map_add, map_one] at hl
  rw [rootOneAdd, rootOneAdd, ← exp_conj, map_div₀, hl, map_ofNat]

/-- The mirror of the collar of the oval around `1`. -/
theorem conj_rightCollar (u : Circle) (t : ℝ) :
    conj (rightCollar (u, t)) = rightCollar (u⁻¹, t) := by
  rw [rightCollar, conj_rootOneAdd (mem_slitPlane_inner (u, t))]
  simp [rightCollar, ← Circle.coe_inv_eq_conj]

/-- The mirror of the collar of the outer curve. -/
theorem conj_outerCollar (u : Circle) (t : ℝ) :
    conj (outerCollar (u, t)) = outerCollar (u⁻¹, t) := by
  rw [outerCollar, map_mul, conj_rootOneAdd (mem_slitPlane_outer (u, t))]
  simp [outerCollar, ← Circle.coe_inv_eq_conj]

/-- The mirror symmetry of the band inverts its three boundary circles. -/
theorem exists_mirror :
    ∃ Φ : domain.Surface ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯ domain.Surface,
      (∀ p, Φ (ovalCollar p) = ovalCollar (p.1.map (·⁻¹) (·⁻¹), p.2)) ∧
        ∀ p, Φ (outerBandCollar p) = outerBandCollar (p.1⁻¹, p.2) := by
  let r := HoledDisc.turn false
  obtain ⟨Φ, -, hΦ⟩ := domain.exists_diffeomorph conjCLE.toLinearEquiv.toEquiv conjCLE.contDiff
    conjCLE.symm.contDiff (fun z ↦ by
      show conj z ∈ band ↔ z ∈ band
      rw [band, mem_ofPred_eq, mem_ofPred_eq, show conj z ^ 2 - 1 = conj (z ^ 2 - 1) by simp,
        norm_conj])
    ((r.sumCongr r).sumCongr r) (by
      rintro ⟨(u | u) | u, t⟩
      · exact conj_rightCollar u t
      · show conj (-rightCollar (u, t)) = -rightCollar (u⁻¹, t)
        rw [map_neg, conj_rightCollar]
      · exact conj_outerCollar u t)
  refine ⟨Φ, fun p ↦ (hΦ _).trans ?_, fun p ↦ hΦ _⟩
  rcases p with ⟨u | u, s⟩ <;> rfl

end PantsDomain

end Canon.Manifold

namespace Canon.TQFT

open Canon.Manifold

/-- The inversion of the circle, as a morphism without orientations. -/
def circleReflection : unorientedCircle ⟶ unorientedCircle :=
  UnorientedBord.ofDiffeomorph (HoledDisc.turn false)

/-- The inversion reverses the orientation of the circle. -/
theorem isOrientationReversing_turn_false :
    IsOrientationReversing circleOrientation circleOrientation (HoledDisc.turn false) :=
  isOrientationReversing_circle_inv

theorem circleReflection_comp_self : circleReflection ≫ circleReflection = 𝟙 _ :=
  (UnorientedBord.ofDiffeomorph_comp _ _).trans (UnorientedBord.ofDiffeomorph_eq_id
    fun z : Circle ↦ inv_inv z)

/-- The inversion keeps the Möbius band. -/
theorem mobiusHom_circleReflection : mobiusHom ≫ circleReflection = mobiusHom :=
  (UnorientedBord.homMk_comp_ofDiffeomorph _ _).trans (UnorientedBord.homMk_sound
    (circleHalfTurn.isEquivalent_foldBordism_conj circleHalfTurn (HoledDisc.turn false).symm
      fun z : Circle ↦ show (Circle.exp Real.pi * z)⁻¹ = Circle.exp Real.pi * z⁻¹ by
        rw [mul_inv, inv_eq_of_mul_eq_one_right exp_pi_mul_self]).symm)

/-- The inversion passes the disc into the circle. -/
theorem discFrom_circleReflection :
    Bord.forget.map discFromHom ≫ circleReflection = Bord.forget.map discFromHom := by
  obtain ⟨Φ, hΦ⟩ := CollaredDisc.exists_mirror
  exact (UnorientedBord.homMk_comp_ofDiffeomorph discFrom.forget _).trans
    (UnorientedBord.homMk_sound ⟨Φ,
      fun x ↦ isEmptyElim (α := (ClosedManifold.empty 1).carrier) x,
      fun _ ↦ .of_forall fun p ↦ (hΦ _).trans
        (congrArg CollaredDisc.collar (Prod.ext (inv_inv (G := Circle) p.1) rfl))⟩)

/-- The inversion passes the disc out of the circle. -/
theorem circleReflection_discTo :
    circleReflection ≫ Bord.forget.map discToHom = Bord.forget.map discToHom := by
  obtain ⟨Φ, hΦ⟩ := CollaredDisc.exists_mirror
  exact (UnorientedBord.ofDiffeomorph_comp_homMk discTo.forget _).trans
    (UnorientedBord.homMk_sound ⟨Φ,
      fun _ ↦ .of_forall fun p ↦ (hΦ _).trans
        (congrArg CollaredDisc.collar (Prod.ext (inv_inv (G := Circle) p.1) rfl)),
      fun x ↦ isEmptyElim (α := (ClosedManifold.empty 1).carrier) x⟩)

/-- The inversion passes the pair of pants from two circles to one. -/
theorem pantsMul_circleReflection :
    (Bord.forget.map pantsMulHom : unorientedCircle ⊗ unorientedCircle ⟶ unorientedCircle) ≫
        circleReflection =
      (circleReflection ⊗ₘ circleReflection) ≫ Bord.forget.map pantsMulHom := by
  obtain ⟨Φ, hin, hout⟩ := PantsDomain.exists_mirror
  let r := HoledDisc.turn false
  have h₂ : circleReflection ⊗ₘ circleReflection =
      UnorientedBord.ofDiffeomorph (X := unorientedCircle ⊗ unorientedCircle)
        (Y := unorientedCircle ⊗ unorientedCircle) (r.sumCongr r) :=
    UnorientedBord.sumHom_ofDiffeomorph _ _
  rw [h₂]
  refine (UnorientedBord.homMk_comp_ofDiffeomorph (X := unorientedCircle ⊗ unorientedCircle)
    (Y := unorientedCircle) (Z := unorientedCircle) pantsMul.forget r).trans (Eq.trans ?_
    (UnorientedBord.ofDiffeomorph_comp_homMk (X := unorientedCircle ⊗ unorientedCircle)
      (Y := unorientedCircle ⊗ unorientedCircle) (Z := unorientedCircle) pantsMul.forget
      (r.sumCongr r)).symm)
  refine UnorientedBord.homMk_sound
    ⟨Φ, fun _ ↦ .of_forall fun p ↦ ?_, fun _ ↦ .of_forall fun p ↦ ?_⟩
  · rcases p with ⟨u | u, s⟩ <;> exact hin _
  · exact (hout _).trans
      (congrArg PantsDomain.outerBandCollar (Prod.ext (inv_inv (G := Circle) p.1) rfl))

/-- The inversion passes the pair of pants from one circle to two. -/
theorem circleReflection_pantsComul :
    circleReflection ≫
        (Bord.forget.map pantsComulHom : unorientedCircle ⟶ unorientedCircle ⊗ unorientedCircle) =
      Bord.forget.map pantsComulHom ≫ (circleReflection ⊗ₘ circleReflection) := by
  obtain ⟨Φ, hin, hout⟩ := PantsDomain.exists_mirror
  let r := HoledDisc.turn false
  have h₂ : circleReflection ⊗ₘ circleReflection =
      UnorientedBord.ofDiffeomorph (X := unorientedCircle ⊗ unorientedCircle)
        (Y := unorientedCircle ⊗ unorientedCircle) (r.sumCongr r) :=
    UnorientedBord.sumHom_ofDiffeomorph _ _
  rw [h₂]
  refine (UnorientedBord.ofDiffeomorph_comp_homMk (X := unorientedCircle) (Y := unorientedCircle)
    (Z := unorientedCircle ⊗ unorientedCircle) pantsComul.forget r).trans (Eq.trans ?_
    (UnorientedBord.homMk_comp_ofDiffeomorph (X := unorientedCircle)
      (Y := unorientedCircle ⊗ unorientedCircle) (Z := unorientedCircle ⊗ unorientedCircle)
      pantsComul.forget (r.sumCongr r)).symm)
  refine UnorientedBord.homMk_sound
    ⟨Φ, fun _ ↦ .of_forall fun p ↦ ?_, fun _ ↦ .of_forall fun p ↦ ?_⟩
  · exact (hout _).trans
      (congrArg PantsDomain.outerBandCollar (Prod.ext (inv_inv (G := Circle) p.1) rfl))
  · rcases p with ⟨u | u, s⟩ <;> exact hin _

end Canon.TQFT
