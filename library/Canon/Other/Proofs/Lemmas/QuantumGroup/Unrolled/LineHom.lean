import Canon.Other.Proofs.TQFT.NonSemisimple.LineFusion

/-!
# Morphisms between products of one-dimensional modules

An endomorphism of a module of one dimension is a multiple of the identity, and the coupons that
join lines of ends coloured by one-dimensional modules with one sum compose to coupons.

## Main results

* `Canon.UnrolledWeightModule.exists_smul_id_lineModule`
* `Canon.UnrolledWeightModule.lineFusionLabel_box_comp`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- An endomorphism of a one-dimensional module is a scalar. -/
theorem exists_smul_id_lineModule (k : ℤ) (f : lineModule r k ⟶ lineModule r k) :
    ∃ c : ℂ, f = c • 𝟙 (lineModule r k) := by
  have key : ∀ g : ℂ →ₗ[ℂ] ℂ, ∃ c : ℂ, g = c • LinearMap.id := fun g ↦
    ⟨g 1, LinearMap.ext_ring (by simp)⟩
  obtain ⟨c, hc⟩ := key (linearMap f)
  exact ⟨c, hom_ext_linearMap hc⟩

/-- Coupons that join lines compose to the coupon that joins the outer lines. -/
theorem lineFusionLabel_box_comp (s t u : List ℤ) (h : s.sum = t.sum) (h' : t.sum = u.sum) :
    (lineFusionLabel r s t h).box ≫ (lineFusionLabel r t u h').box =
      (lineFusionLabel r s u (h.trans h')).box := by
  show ((lineEndsIso r s).hom ≫ eqToHom _ ≫ (lineEndsIso r t).inv) ≫
    (lineEndsIso r t).hom ≫ eqToHom _ ≫ (lineEndsIso r u).inv = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc]
  rfl

end Canon.UnrolledWeightModule

end
