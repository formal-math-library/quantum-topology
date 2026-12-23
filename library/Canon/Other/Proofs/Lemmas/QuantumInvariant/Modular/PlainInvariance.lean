import Canon.Other.Proofs.Knot.Tangle.SlicedCode
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Loose
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Curls
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWeight
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRibbon

/-!
# The evaluation of a plain diagram

When the twists of the colours are scalars, a plain move of a sliced diagram multiplies its
evaluation by the change of the product of these scalars to the signs of the crossings of a label
with itself. So the evaluation divided by this product is an invariant of the plain diagram.

## Main results

* `Canon.SlicedTangle.eval_eq_smul_of_plainIsotopic`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SlicedTangle

open RibbonCategory

universe w' w v u

variable {k : Type w'} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} {F : κ → C} {θ : κ → kˣ}
  (hθ : ∀ c, (twist (F c)).hom = (θ c : k) • 𝟙 (F c))

include hθ

/-- The twist of an end of either direction is the scalar of its colour. -/
theorem twist_endObject (a : TangleEnd κ) :
    (twist (endObject F a)).hom = (θ a.1 : k) • 𝟙 (endObject F a) := by
  obtain ⟨c, d⟩ := a
  cases d
  · change (twist (F c)ᘁ).hom = _
    refine (twist_rightDual (F c)).trans ?_
    rw [hθ, rightAdjointMate, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
    exact congrArg (_ • ·) rightAdjointMate_id
  · exact hθ c

/-- A curl evaluates to its scalar. -/
theorem evalPath_curlWord (a : TangleEnd κ) (o : Bool) :
    evalPath F (noCouponMap F) (curlWord a o) (isPath_curlWord a o) =
      ((θ a.1 ^ (if o then (1 : ℤ) else -1) : kˣ) : k) • 𝟙 (endsObject F [a]) := by
  cases o
  · have h : (twist (endObject F a)).inv = ((θ a.1)⁻¹ : kˣ).val • 𝟙 (endObject F a) := by
      rw [← cancel_mono (twist (endObject F a)).hom, Iso.inv_hom_id, twist_endObject hθ a,
        Linear.smul_comp, Category.id_comp, smul_smul, Units.inv_mul, one_smul]
    rw [eval_negativeCurl, h, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      if_neg Bool.false_ne_true, zpow_neg_one]
    rfl
  · refine (eval_curlDiagram (F := F) (G := noCouponMap F) a).trans ?_
    rw [twist_endObject hθ a, MonoidalLinear.smul_whiskerRight, id_whiskerRight, if_pos rfl,
      zpow_one]
    rfl

/-- A plain move multiplies the evaluation by the change of the weight. -/
theorem eval_eq_smul_of_plainStep {s t : List (TangleEnd κ)}
    {d d' : SlicedTangle κ (NoCoupon κ) s t} (h : Step PlainMove d d') :
    d.eval F (noCouponMap F) =
      ((selfWeight θ d.slices / selfWeight θ d'.slices : kˣ) : k) •
        d'.eval F (noCouponMap F) := by
  classical
  obtain ⟨b, a, w, w', l, r, hm, hd, hd'⟩ := h
  cases hm with
  | turaev hm =>
    rw [hd, hd', show selfWeight θ (b ++ (w.map (Slice.whisker · l r) ++ a)) =
      selfWeight θ (b ++ (w'.map (Slice.whisker · l r) ++ a)) by simp [hm.selfWeight_eq],
      div_self', Units.val_one, one_smul]
    exact eval_eq_of_equivalent (respectsCouponMoves_noCoupon F)
      (Relation.EqvGen.rel _ _ ⟨b, a, w, w', l, r, .inl hm, hd, hd'⟩)
  | uncurl e o =>
    obtain ⟨ds, dp⟩ := d
    obtain ⟨ds', dp'⟩ := d'
    obtain rfl : ds = _ := hd
    obtain rfl : ds' = _ := hd'
    obtain ⟨u, hb, hwa⟩ := isPath_append_iff.1 dp
    obtain ⟨v, hwv, ha⟩ := isPath_append_iff.1 hwa
    obtain ⟨u', hb', hwa'⟩ := isPath_append_iff.1 dp'
    obtain rfl := IsPath.tgt_unique hb hb'
    have hcurl := (isPath_curlWord (Coupon := NoCoupon κ) e o).whisker l r
    obtain rfl : u = l ++ ([e] ++ r) := IsPath.src_unique (by simp) hwv hcurl
    obtain rfl := hwv.tgt_unique hcurl
    have hk : (selfWeight θ (b ++ ((curlWord (Coupon := NoCoupon κ) e o).map
          (Slice.whisker · l r) ++ a)) /
        selfWeight θ (b ++ (([] : List (Slice κ (NoCoupon κ))).map (Slice.whisker · l r) ++ a))) =
        θ e.1 ^ (if o then (1 : ℤ) else -1) := by
      simp only [selfWeight_append, selfWeight_whisker, mul_div_mul_left_eq_div,
        mul_div_mul_right_eq_div]
      obtain ⟨c, δ⟩ := e
      cases o <;> simp [selfWeight, curlWord, Slice.selfFactor, crossingIsPositive]
    change evalPath F (noCouponMap F) _ dp = _ • evalPath F (noCouponMap F) _ dp'
    rw [evalPath_append F (noCouponMap F) hb hwa dp,
      evalPath_append F (noCouponMap F) hb hwa' dp',
      evalPath_append F (noCouponMap F) hwv ha hwa,
      evalPath_whisker F (noCouponMap F) l r (isPath_curlWord e o), evalPath_curlWord hθ e o,
      ← hk]
    have hpad : ∀ c : k, padEnds F l r (c • 𝟙 (endsObject F [e])) =
        c • 𝟙 (endsObject F (l ++ ([e] ++ r))) := fun c => by
      have h : padEnds F l r (𝟙 (endsObject F [e])) = 𝟙 (endsObject F (l ++ ([e] ++ r))) :=
        padEnds_eqToHom F l r (rfl : [e] = [e])
      rw [← h]
      simp only [padEnds, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul]
    rw [hpad, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    rfl

/-- The evaluation divided by the weights of the scalar twists is an invariant of the plain
labelled diagram. -/
theorem eval_eq_smul_of_plainIsotopic {s t : List (TangleEnd κ)}
    {d d' : SlicedTangle κ (NoCoupon κ) s t} (h : PlainIsotopic s t d.slices d'.slices) :
    d.eval F (noCouponMap F) =
      ((selfWeight θ d.slices / selfWeight θ d'.slices : kˣ) : k) •
        d'.eval F (noCouponMap F) := by
  obtain ⟨h₁, h₂, e⟩ := h
  change LocallyEquivalent PlainMove d d' at e
  clear h₁ h₂
  induction e with
  | rel D D' hs => exact eval_eq_smul_of_plainStep hθ hs
  | refl D => simp
  | symm D D' _ ih =>
    rw [ih, smul_smul, ← Units.val_mul, div_mul_div_cancel, div_self', Units.val_one, one_smul]
  | trans D D' D'' _ _ ih ih' =>
    rw [ih, ih', smul_smul, ← Units.val_mul, div_mul_div_cancel]

end Canon.SlicedTangle

end
