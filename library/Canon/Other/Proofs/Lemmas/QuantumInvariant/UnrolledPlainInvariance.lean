import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Loose
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourLifts
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Curls
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveRecolouring
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TwistScalar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRibbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnrolledLinkInvariant
import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Knot.Tangle.SlicedCode

/-!
# The renormalised value of a plain diagram coloured by typical modules

On a sliced diagram whose labels are coloured by modules `V_α`, the Turaev moves keep the
renormalised value and a curl multiplies it by the twist scalar of its colour to the sign of the
curl. So the value divided by the twist scalars to the signs of the crossings of a label with itself
is an invariant of the plain diagram; for one colour, the scalar to the power of the writhe.

## Main results

* `Canon.UnrolledWeightModule.isLevelValue_of_scalarTwist`
* `Canon.UnrolledWeightModule.isLevelValue_of_labelledPlainIsotopic`
* `Canon.UnrolledWeightModule.isLevelValue_of_plainIsotopic`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

namespace UnrolledWeightModule

open SlicedTangle RenormalizedInvariant ModifiedTraceConstruction RibbonCategory

variable (r : ℕ) [r.AtLeastTwo] (α : ℂ)

/-- The scalar of the twist of `V_α`. -/
abbrev twistScalar : ℂ := qPow r ((α ^ 2 - (r - 1 : ℂ) ^ 2) / 2)

variable {r α}

omit [r.AtLeastTwo] in
/-- The scalar is not zero. -/
theorem twistScalar_ne_zero : twistScalar r α ≠ 0 := qPow_ne_zero _ _

variable {V : UnrolledWeightModule r} {c : ℂ} (hV : (twist V).hom = c • 𝟙 V)
include hV

/-- The twist of a strand with a scalar twist, of either direction, is the scalar. -/
theorem twist_hom_end (d : Bool) :
    (twist (endObject id (V, d))).hom = c • 𝟙 (endObject id (V, d)) := by
  cases d
  · change (twist Vᘁ).hom = _
    refine (twist_rightDual V).trans ?_
    rw [hV, rightAdjointMate, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
    exact congrArg (_ • ·) rightAdjointMate_id
  · exact hV

/-- The inverse twist of such a strand is the inverse scalar. -/
theorem twist_inv_end (hc : c ≠ 0) (d : Bool) :
    (twist (endObject id (V, d))).inv = c⁻¹ • 𝟙 (endObject id (V, d)) := by
  rw [← cancel_mono (twist (endObject id (V, d))).hom, Iso.inv_hom_id,
    twist_hom_end hV, Linear.smul_comp, Category.id_comp, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

omit hV

/-- A curl, set among vertical strands, evaluates to a power of the twist scalar. -/
theorem evalPath_curl_whisker (a : TangleEnd (UnrolledWeightModule r)) (hc : c ≠ 0)
    (ha : (twist a.1).hom = c • 𝟙 a.1) (o : Bool) (l m : List (TangleEnd (UnrolledWeightModule r)))
    (h' : IsPath (Coupon := CouponColour (UnrolledWeightModule r)) (l ++ ([a] ++ m))
      ([].map (Slice.whisker · l m)) (l ++ ([a] ++ m))) :
    evalPath id couponColour _ ((isPath_curlWord a o).whisker l m) =
      (if o then c else c⁻¹) • evalPath id couponColour _ h' := by
  obtain ⟨W, d⟩ := a
  rw [evalPath_whisker id couponColour l m (isPath_curlWord _ o),
    evalPath_whisker id couponColour l m (w := []) (s := [(W, d)]) (t := [(W, d)]) rfl h']
  have e : evalPath id couponColour (curlWord (W, d) o)
        (isPath_curlWord (Coupon := CouponColour (UnrolledWeightModule r)) _ o) =
      (if o then c else c⁻¹) • 𝟙 (endsObject id [(W, d)]) := by
    cases o
    · rw [eval_negativeCurl, twist_inv_end ha hc d, MonoidalLinear.smul_whiskerRight,
        id_whiskerRight]
      rfl
    · refine (eval_curlDiagram (F := (id : UnrolledWeightModule r → UnrolledWeightModule r))
        (Coupon := CouponColour (UnrolledWeightModule r)) (G := couponColour) (W, d)).trans ?_
      rw [twist_hom_end ha d, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
      rfl
  rw [e]
  simp only [padEnds, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]
  rfl

/-- The colours between the lines of a curl. -/
theorem coloursFrom_curl {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (a : TangleEnd κ) (o : Bool) :
    ColoursFrom (Coupon := Coupon) [a] [a]
      (curlWord a o) := by
  intro x hx b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    simp [Slice.tgt, Generator.tgt, TangleEnd.flip] at hb ⊢ <;> grind

variable (r) in
/-- The twist scalars of the colours as units. -/
def twistUnits {κ : Type} (α : κ → ℂ) (k : κ) : ℂˣ :=
  Units.mk0 (twistScalar r (α k)) twistScalar_ne_zero

/-- A plain move changes the value by the change of the weight of the crossings of a label with
itself, when the modules of the labels have scalar twists. -/
theorem isLevelValue_of_scalarTwistStep {κ : Type} (f : κ → UnrolledWeightModule r) (τ : κ → ℂˣ)
    (hτ : ∀ k, (twist (f k)).hom = (τ k : ℂ) • 𝟙 (f k))
    {d d' : SlicedTangle κ (NoCoupon κ) [] []} (h : Step PlainMove d d') (x : ℂ) :
    IsLevelValue (typicalTrace r) (d.colourStrands f) x ↔
      IsLevelValue (typicalTrace r) (d'.colourStrands f)
        (((selfWeight τ d'.slices / selfWeight τ d.slices : ℂˣ) : ℂ) * x) := by
  classical
  obtain ⟨b, a, w, w', l, m, hm, hd, hd'⟩ := h
  have hwr : selfWeight τ d'.slices / selfWeight τ d.slices =
      selfWeight τ w' / selfWeight τ w := by
    simp [hd, hd', mul_div_mul_left_eq_div, mul_div_mul_right_eq_div]
  let col : List (Slice κ (NoCoupon κ)) →
      List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :=
    fun v => v.map (Slice.colourStrands f)
  cases hm with
  | turaev hm =>
    have he : Equivalent (Coupon := CouponColour (UnrolledWeightModule r)) (d.colourStrands f)
        (d'.colourStrands f) := by
      refine Relation.EqvGen.rel _ _ ⟨col b, col a, col w,
        col w', l.map (Prod.map f _root_.id), m.map (Prod.map f _root_.id),
        Or.inl (hm.colourStrands f), ?_, ?_⟩
      · simp [SlicedTangle.colourStrands, hd, Slice.colourStrands_whisker, col]
      · simp [SlicedTangle.colourStrands, hd', Slice.colourStrands_whisker, col]
    rw [hwr, hm.selfWeight_eq, div_self', Units.val_one, one_mul]
    exact isLevelValue_iff_of_equivalent (SlicedTangle.respectsCouponMoves id couponColour)
      (isObjectIdeal_rightIdealGeneratedBy _) isModifiedTrace_typicalTrace he x
  | uncurl e o =>
    obtain ⟨k, δ⟩ := e
    set V := f k
    set c : ℂ := if o then (τ k : ℂ) else (τ k : ℂ)⁻¹ with hc₀
    have hpow : ((selfWeight τ d'.slices / selfWeight τ d.slices : ℂˣ) : ℂ) = c⁻¹ := by
      rw [hwr, hc₀]
      cases o <;> simp [selfWeight, Slice.selfFactor, crossingIsPositive]
    have hc0 : c ≠ 0 := by
      rw [hc₀]; split <;> simp
    set L := l.map (Prod.map f _root_.id)
    set R := m.map (Prod.map f _root_.id)
    have hD : (d.colourStrands f : ClosedRibbonGraphDiagram (UnrolledWeightModule r)).slices =
        col b ++
          ((curlWord (Coupon := CouponColour (UnrolledWeightModule r)) (V, δ) o).map
              (Slice.whisker · L R) ++ col a) := by
      simp [SlicedTangle.colourStrands, hd, col, Slice.colourStrands, Slice.whisker,
        Generator.colourStrands, TangleEnd.flip, L, R, V]
    have hD' : (d'.colourStrands f : ClosedRibbonGraphDiagram (UnrolledWeightModule r)).slices =
        col b ++ ([].map (Slice.whisker · L R) ++ col a) := by
      simp [SlicedTangle.colourStrands, hd', col]
    have p : IsPath [] (col b ++ _) [] := hD ▸ (d.colourStrands f).isPath
    obtain ⟨u, hb, hwa⟩ := isPath_append_iff.1 p
    obtain ⟨v, hwv, ha⟩ := isPath_append_iff.1 hwa
    have hcurl := isPath_curlWord (Coupon := CouponColour (UnrolledWeightModule r)) (V, δ) o
    obtain rfl : u = L ++ ([(V, δ)] ++ R) :=
      IsPath.src_unique (by simp) hwv (hcurl.whisker L R)
    obtain rfl := hwv.tgt_unique (hcurl.whisker L R)
    have hid : IsPath (Coupon := CouponColour (UnrolledWeightModule r)) (L ++ ([(V, δ)] ++ R))
        ([].map (Slice.whisker · L R)) (L ++ ([(V, δ)] ++ R)) := rfl
    have hmid := evalPath_curl_whisker (V, δ) (τ k).ne_zero (hτ k) o L R hid
    rw [← hc₀] at hmid
    rw [hpow]
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ :=
        exists_isLevelValue_of_smul_step (isObjectIdeal_rightIdealGeneratedBy _)
        isModifiedTrace_typicalTrace hmid (coloursFrom_curl _ o) hb ha hD hD' hx
      rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    · intro hx
      have hmid' : evalPath id couponColour _ hid =
          c⁻¹ • evalPath id couponColour _ (hcurl.whisker L R) := by
        rw [hmid, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      obtain ⟨y, hy, e⟩ := exists_isLevelValue_of_smul_step (w := [])
        (isObjectIdeal_rightIdealGeneratedBy _) isModifiedTrace_typicalTrace hmid'
        (fun z hz => absurd hz (List.not_mem_nil)) hb ha hD' hD hx
      rwa [mul_right_injective₀ (inv_ne_zero hc0) e]

/-- The renormalised value, divided by scalar twists to the signs of the crossings of a label
with itself, is an invariant of the plain labelled diagram. -/
theorem isLevelValue_of_scalarTwist {κ : Type} (f : κ → UnrolledWeightModule r) (τ : κ → ℂˣ)
    (hτ : ∀ k, (twist (f k)).hom = (τ k : ℂ) • 𝟙 (f k))
    {d d' : SlicedTangle κ (NoCoupon κ) [] []} (h : PlainIsotopic [] [] d.slices d'.slices)
    (x : ℂ) :
    IsLevelValue (typicalTrace r) (d.colourStrands f) x ↔
      IsLevelValue (typicalTrace r) (d'.colourStrands f)
        (((selfWeight τ d'.slices / selfWeight τ d.slices : ℂˣ) : ℂ) * x) := by
  obtain ⟨h₁, h₂, e⟩ := h
  change LocallyEquivalent PlainMove d d' at e
  clear h₁ h₂
  revert x
  induction e with
  | rel D D' hs => exact isLevelValue_of_scalarTwistStep f τ hτ hs
  | refl D => simp
  | symm D D' _ ih =>
    intro x
    rw [ih (_ * x), ← mul_assoc, ← Units.val_mul, div_mul_div_cancel, div_self', Units.val_one,
      one_mul]
  | trans D D' D'' _ _ ih ih' =>
    intro x
    rw [ih x, ih' _, ← mul_assoc, ← Units.val_mul, div_mul_div_cancel]

/-- The same for labels coloured by modules `V_α`, whose twists are the twist scalars. -/
theorem isLevelValue_of_labelledPlainIsotopic {κ : Type} (α : κ → ℂ)
    {d d' : SlicedTangle κ (NoCoupon κ) [] []} (h : PlainIsotopic [] [] d.slices d'.slices)
    (x : ℂ) :
    IsLevelValue (typicalTrace r) (d.colourStrands fun k => highestWeightModule r (α k)) x ↔
      IsLevelValue (typicalTrace r) (d'.colourStrands fun k => highestWeightModule r (α k))
        (((selfWeight (twistUnits r α) d'.slices / selfWeight (twistUnits r α) d.slices : ℂˣ) : ℂ)
          * x) :=
  isLevelValue_of_scalarTwist _ _ (fun k => twist_hom_highestWeightModule (α k)) h x

/-- The renormalised value, times the twist scalar to minus the writhe, is an invariant of the
plain diagram with all strands coloured `V_α`. -/
theorem isLevelValue_of_plainIsotopic {d d' : SlicedTangle Unit (NoCoupon Unit) [] []}
    (h : PlainIsotopic [] [] d.slices d'.slices) (x : ℂ) :
    IsLevelValue (typicalTrace r) (d.colourStrands fun _ => highestWeightModule r α) x ↔
      IsLevelValue (typicalTrace r) (d'.colourStrands fun _ => highestWeightModule r α)
        (twistScalar r α ^ (wordWrithe d'.slices - wordWrithe d.slices) * x) := by
  refine (isLevelValue_of_labelledPlainIsotopic (fun _ => α) h x).trans ?_
  rw [show twistUnits r (fun _ : Unit => α) =
    fun _ => Units.mk0 (twistScalar r α) twistScalar_ne_zero from rfl, selfWeight_unit,
    selfWeight_unit, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_sub₀ twistScalar_ne_zero]

end UnrolledWeightModule

end Canon
