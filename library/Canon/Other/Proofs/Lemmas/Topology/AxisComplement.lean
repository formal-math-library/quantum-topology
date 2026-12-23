import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The complement of the vertical axis in space

It retracts to the horizontal unit circle, so it is path connected and its first homology
consists of the multiples of the class of that circle.

## Main results

* `Canon.exists_eq_zsmul_loopHomologyClass_id`
* `Canon.isPathConnected_vertAxisCompl`, `Canon.exists_eq_zsmul_vertAxisCircle`
-/

noncomputable section

open Set Topology
open scoped Real unitInterval

namespace Canon

/-- The first homology of the circle consists of the multiples of one turn. -/
theorem exists_eq_zsmul_loopHomologyClass_id (z : singularHomology 1 Circle) :
    ∃ n : ℤ, z = n • loopHomologyClass (ContinuousMap.id Circle) := by
  have : PathConnectedSpace Circle := Function.Surjective.pathConnectedSpace
    (fun z => ⟨Complex.arg (z : ℂ), Circle.exp_arg z⟩) Circle.exp.continuous
  have hb : Function.Bijective (hurewiczHom (1 : Circle)) := by
    rw [hurewiczHom_eq_toHomology]
    exact (Hurewicz.hurewiczIso (1 : Circle)).toLinearEquiv.bijective
  obtain ⟨a, rfl⟩ := hb.2 z
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  obtain ⟨n, rfl⟩ := exists_zpow_circlePath g
  refine ⟨n, ?_⟩
  rw [show abelianizedClass (FundamentalGroup.fromPath ⟦circlePath⟧ ^ n) =
      n • abelianizedClass (FundamentalGroup.fromPath ⟦circlePath⟧) from
    congrArg Additive.ofMul (map_zpow Abelianization.of _ n), map_zsmul]
  exact congrArg _ (congrArg (fun g => hurewiczHom (1 : Circle) (abelianizedClass g))
    (congrArg (Quotient.mk _) (Path.ext rfl)).symm)

/-- The points of space off the vertical axis. -/
def vertAxisCompl : Set (EuclideanSpace ℝ (Fin 3)) := {x | ¬(x 0 = 0 ∧ x 1 = 0)}

/-- The horizontal unit circle, off the vertical axis. -/
def vertAxisCircle : C(Circle, vertAxisCompl) where
  toFun w := ⟨!₂[(w : ℂ).re, (w : ℂ).im, 0], fun ⟨h0, h1⟩ => by
    simp at h0 h1
    exact Circle.coe_ne_zero w (Complex.ext h0 h1)⟩
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)) _

/-- The direction of a point from the vertical axis. -/
def vertAxisAngle : C(vertAxisCompl, Circle) where
  toFun x := ⟨(⟨x.1 0, x.1 1⟩ : ℂ) / ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖, by
    have h : (⟨x.1 0, x.1 1⟩ : ℂ) ≠ 0 := fun h =>
      x.2 ⟨congrArg Complex.re h, congrArg Complex.im h⟩
    simp [Submonoid.unitSphere, h]⟩
  continuous_toFun := by
    have h : ∀ x : vertAxisCompl, (⟨x.1 0, x.1 1⟩ : ℂ) ≠ 0 := fun x h =>
      x.2 ⟨congrArg Complex.re h, congrArg Complex.im h⟩
    have hc : Continuous fun x : vertAxisCompl => (⟨x.1 0, x.1 1⟩ : ℂ) := by
      rw [show (fun x : vertAxisCompl => (⟨x.1 0, x.1 1⟩ : ℂ)) = fun x : vertAxisCompl =>
        ((x.1 0 : ℝ) : ℂ) + ((x.1 1 : ℝ) : ℂ) * Complex.I from funext fun x => by
          simp [Complex.ext_iff]]
      fun_prop
    refine Continuous.subtype_mk (hc.div (Complex.continuous_ofReal.comp hc.norm) fun x => ?_) _
    simp [h x]

private lemma vertAxisCircle_vertAxisAngle (x : vertAxisCompl) :
    (vertAxisCircle (vertAxisAngle x) : EuclideanSpace ℝ (Fin 3)) 0 =
        x.1 0 / ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ ∧
      (vertAxisCircle (vertAxisAngle x) : EuclideanSpace ℝ (Fin 3)) 1 =
        x.1 1 / ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ :=
  ⟨Complex.div_ofReal_re _ _, Complex.div_ofReal_im _ _⟩

/-- Off the axis every point slides to the unit circle without meeting the axis. -/
theorem homotopic_id_vertAxisCircle :
    (ContinuousMap.id vertAxisCompl).Homotopic (vertAxisCircle.comp vertAxisAngle) := by
  have key : ∀ (s : I) (x : vertAxisCompl),
      (1 - (s : ℝ)) • x.1 + (s : ℝ) • (vertAxisCircle (vertAxisAngle x) : EuclideanSpace ℝ
        (Fin 3)) ∈
        vertAxisCompl := fun s x => by
    set z : ℂ := ⟨x.1 0, x.1 1⟩
    have hz : z ≠ 0 := fun h => x.2 ⟨congrArg Complex.re h, congrArg Complex.im h⟩
    have hc : (0 : ℝ) < (1 - s) + (s : ℝ) / ‖z‖ := by
      rcases s.2.2.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (by linarith) (div_nonneg s.2.1 (norm_nonneg _))
      · rw [h]; simpa using norm_pos_iff.2 hz
    rintro ⟨h0, h1⟩
    refine x.2 ⟨?_, ?_⟩
    · refine (mul_eq_zero.1 ((?_ : ((1 - s) + (s : ℝ) / ‖z‖) * x.1 0 = _).trans h0)).resolve_left
        hc.ne'
      simp [(vertAxisCircle_vertAxisAngle x).1, z]
      ring
    · refine (mul_eq_zero.1 ((?_ : ((1 - s) + (s : ℝ) / ‖z‖) * x.1 1 = _).trans h1)).resolve_left
        hc.ne'
      simp [(vertAxisCircle_vertAxisAngle x).2, z]
      ring
  exact ⟨{ toFun := fun p => ⟨_, key p.1 p.2⟩
           continuous_toFun :=
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (continuous_subtype_val.comp continuous_snd)).add
              ((continuous_subtype_val.comp continuous_fst).smul
                (continuous_subtype_val.comp ((vertAxisCircle.continuous.comp
                  vertAxisAngle.continuous).comp continuous_snd)))).subtype_mk _
           map_zero_left := fun x => Subtype.ext (by simp)
           map_one_left := fun x => Subtype.ext (by simp) }⟩

/-- The complement of the axis is path connected. -/
theorem isPathConnected_vertAxisCompl : IsPathConnected vertAxisCompl := by
  have : PathConnectedSpace Circle := Function.Surjective.pathConnectedSpace
    (fun z => ⟨Complex.arg (z : ℂ), Circle.exp_arg z⟩) Circle.exp.continuous
  obtain ⟨H⟩ := homotopic_id_vertAxisCircle
  refine isPathConnected_iff_pathConnectedSpace.2 ⟨⟨vertAxisCircle 1⟩, fun x y => ?_⟩
  exact ⟨((H.evalAt x).trans
    ((PathConnectedSpace.somePath (vertAxisAngle x) (vertAxisAngle y)).map
      vertAxisCircle.continuous)).trans
      (H.evalAt y).symm⟩

/-- The first homology of the complement of the axis consists of the multiples of the circle. -/
theorem exists_eq_zsmul_vertAxisCircle (z : singularHomology 1 vertAxisCompl) :
    ∃ n : ℤ, z = n • loopHomologyClass vertAxisCircle := by
  obtain ⟨n, hn⟩ := exists_eq_zsmul_loopHomologyClass_id (singularHomologyMap 1 vertAxisAngle z)
  refine ⟨n, ?_⟩
  have h := Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic homotopic_id_vertAxisCircle z
  rw [singularHomologyMap_id, singularHomologyMap_comp, hn, map_zsmul,
    ← loopHomologyClass_eq_map] at h
  exact h

end Canon

end
