/-
A loop in any colour round one strand of simple colour.
-/
import Canon.Bridge.Proofs.SpinModular.Pair.Meridian
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands

/-!
# Meridians in arbitrary colours

A circle framed by the axis round one strand, or round none, multiplies the value of a coloured
graph by the scalar with which the loop of its colour acts on the colour of the strand.  Expanded
linearly this gives the factor of a meridian in any combination of colours; no modularity is used.

## Main results

* `HandleCalculus.value_withLoops_bundle`: a circle round a bundle on which its loop is a scalar.
* `HandleCalculus.value_withLoops_meridian`: a meridian in one colour.
* `HandleCalculus.valueWithLoops_meridian_weight`: a meridian in weighted colours.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff
open Canon Canon.RibbonValue
open Skein Skein.RibbonLevel
open Skein.Encircled (side side_mul_self lane linesPicture isDrawing_linesPicture)
open CylinderProfile (point)

namespace HandleCalculus

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]

/-- A circle of framing number zero on the flat unit circle round a unit framed bundle, on whose
colour its loop is the scalar `c`, multiplies the value by `c`. -/
theorem value_withLoops_bundle {T : ClosedGraph C} {s : List (TangleEnd C)}
    (h : T.1.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧
        ((T.1.band a u).2 : EuclideanSpace ℝ (Fin 3)) = b • EuclideanSpace.single 0 1)
    (K : SpatialFramedLink) (hK : K.numComponents = 1) (hf : ∀ i, K.framingNumber i = 0)
    (hcurve : ∀ i t, K.curve i t = !₂[cos (2 * π * t), side true * sin (2 * π * t), 0])
    (U : C) {c : k}
    (hc : rightPartialTrace U ((β_ (Canon.endsObject (_root_.id : C → C) s) U).hom ≫
        (β_ U (Canon.endsObject (_root_.id : C → C) s)).hom) =
      c • 𝟙 (Canon.endsObject (_root_.id : C → C) s))
    (hd : Disjoint K.toFramedLink.image T.1.image) :
    value k (withLoops T K.toFramedLink (fun _ => U) hd) = c * value k T := by
  obtain ⟨S, hS, hout, hin, hrows⟩ :=
    exists_encircled_drawing_of_framingNumber true T h hu K hK hf hcurve U hd
  let dd : Option Unit → SlicedTangle C (CouponColour C) s s
    | none => SlicedTangle.id s
    | some _ => SlicedTangle.encircling true s U
  let GG : Option Unit → ClosedGraph C
    | none => T.bundleCharted
    | some _ => S
  let a : Option Unit → k
    | none => -c
    | some _ => 1
  have hC : (RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBox = linesPicture s := by
    rw [ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted]
    exact h.restrict_chartPicture hu
  have hrowC : ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 →
      IsStraightRow (RibbonPicture.ofGraph T.bundleCharted.1) s (lane s.length) a b :=
    fun a b ha hb => by
      rw [ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted]
      exact h.isStraightRow_chartPicture hu ha hb
  have hco : ∀ x, (RibbonPicture.ofGraph (GG x).1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBoxᶜ := by
    rintro (_ | _)
    exacts [rfl, restrict_closedBox_compl_congr hout]
  have heval : (dd (some ())).eval _root_.id (fun _ _ f => f) =
      c • (SlicedTangle.id s : SlicedTangle C (CouponColour C) s s).eval _root_.id
        (fun _ _ f => f) := by
    rw [SlicedTangle.eval_id, ← hc]
    simp only [dd, SlicedTangle.eval_encircling, Canon.overUnder]
    rfl
  have key := sum_mul_value_eq_zero_of_substitution (k := k) GG a dd
    (fun x y => (hco x).trans (hco y).symm)
    (by rintro (_ | _); exacts [hC ▸ isDrawing_linesPicture s, hin])
    (δ := 1 / 3) (by norm_num) (x := lane s.length) (x' := lane s.length)
    (by
      rw [show -(1 + 1 / 3 : ℝ) = -(4 / 3) by norm_num, show (1 + 1 / 3 : ℝ) = 4 / 3 by norm_num]
      rintro (_ | _)
      · exact ⟨hrowC _ _ le_rfl (by norm_num), hrowC _ _ (by norm_num) le_rfl⟩
      · exact ⟨hrows _ _ le_rfl (by norm_num) (.inl le_rfl),
          hrows _ _ (by norm_num) le_rfl (.inr le_rfl)⟩)
    (by
      rw [Fintype.sum_option, Fintype.sum_unique]
      simp only [a, one_smul]
      rw [show (default : Unit) = () from rfl, heval, neg_smul]
      exact neg_add_cancel _)
  rw [Fintype.sum_option, Fintype.sum_unique] at key
  simp only [GG, a] at key
  rw [← value_eq_of_isIsotopic (k := k) T.isIsotopic_bundleCharted,
    ← value_eq_of_isIsotopic (k := k) hS] at key
  linear_combination key

omit [HasScalarEnd_o k (𝟙_ C)] [MonoidalLinear k C] [MonoidalPreadditive C] in
/-- Where the loop of a colour is a scalar on an object it is the same scalar on an isomorphic
one. -/
theorem rightPartialTrace_monodromy_of_iso {X Y : C} (E : X ≅ Y) (U : C) {c : k}
    (hc : rightPartialTrace U ((β_ Y U).hom ≫ (β_ U Y).hom) = c • 𝟙 Y) :
    rightPartialTrace U ((β_ X U).hom ≫ (β_ U X).hom) = c • 𝟙 X := by
  have e : ((E.hom ▷ U) ≫ ((β_ Y U).hom ≫ (β_ U Y).hom) ≫ ((𝟙 Y) ▷ U)) =
      ((𝟙 X) ▷ U) ≫ ((β_ X U).hom ≫ (β_ U X).hom) ≫ (E.hom ▷ U) := by
    simp
  have h := congrArg (rightPartialTrace U) e
  rw [rightPartialTrace_naturality, rightPartialTrace_naturality, Category.comp_id,
    Category.id_comp, hc] at h
  rw [← cancel_mono E.hom, ← h]
  simp

/-- A meridian in one colour that runs with positive linking round a strand run upwards. -/
private theorem value_withLoops_meridian_upwards (R : ClosedGraph C) (a : R.1.Strand)
    (K : SpatialFramedLink) (hK : K.numComponents = 1)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ R.1.image ↔ x 0 = 0 ∧ x 1 = 0)
    {s : ℝ → ℝ} (hs : StrictMono s) (hsc : Continuous s)
    (hsd : ∀ z, s z ∈ R.1.domain a) (hrun : ∀ z, φ !₂[0, 0, z] = R.1.curve a (s z))
    (hcurve : ∀ i t, K.curve i t = φ (point true (2 * π * t) 0)) {e : ℝ} (he : e ≠ 0)
    (hfield : ∀ i t, K.framing i t =
      fderiv ℝ φ (point true (2 * π * t) 0) (e • EuclideanSpace.single 2 1))
    (U : C) {c : k}
    (hc : rightPartialTrace U ((β_ (R.1.strandColour a) U).hom ≫
        (β_ U (R.1.strandColour a)).hom) = c • 𝟙 (R.1.strandColour a))
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    value k (withLoops R K.toFramedLink (fun _ => U) hd) = c * value k R := by
  obtain ⟨R', K', hd', hK', hB, hfr, hcirc, hiso, hloops⟩ :=
    exists_meridian_bundle R a true K hK hφ hinj ho haxis hs hsc hsd hrun hcurve he hfield hd
  obtain ⟨T, him, hcar, hB', hu, hunion⟩ := ClosedEmbeddedRibbonGraph.exists_unitFramed R' hB
  have hdT : Disjoint K'.toFramedLink.image T.1.image := him ▸ hd'
  let X : C := Canon.endsObject (_root_.id : C → C) [(R.1.strandColour a, true)]
  let E : X ≅ R.1.strandColour a := ρ_ (R.1.strandColour a)
  have hX := rightPartialTrace_monodromy_of_iso E U hc
  have h1 := value_withLoops_bundle hB' hu K' hK' hfr hcirc U hX hdT
  rw [value_eq_of_isIsotopic (k := k)
    (hiso.trans _ _ _ (isIsotopic_of_isCarriedBy_motion .refl hcar)), ← h1]
  refine value_eq_of_isIsotopic ((hloops U).trans _ _ _ ?_)
  have h₁ : Disjoint R'.1.image (K'.toFramedLink.toRibbonGraph (Coupon := CouponColour C)
      fun _ => U).1.image := hd'.symm.mono_right (FramedLink.image_toRibbonGraph _ _).le
  have h₂ : Disjoint T.1.image (K'.toFramedLink.toRibbonGraph (Coupon := CouponColour C)
      fun _ => U).1.image := hdT.symm.mono_right (FramedLink.image_toRibbonGraph _ _).le
  exact (Relation.EqvGen.rel _ _ (.of_hasPieces
      (EmbeddedRibbonGraph.hasPieces_union_comm _ R'.1 h₁.symm))).trans _ _ _
    ((hunion _ h₁ h₂).1.trans _ _ _ (Relation.EqvGen.rel _ _ (.of_hasPieces
      (EmbeddedRibbonGraph.hasPieces_union_comm T.1 _ h₂))))

section Weighted

variable [Fintype (SimpleClass C)] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]

omit [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- With weights that are the same on dual classes the directions of the loops do not matter beside
a graph of loops. -/
theorem valueWithLoops_reverse_weight (G : ClosedGraph C) (hE : G.1.numEdges = 0)
    (hP : G.1.numCoupons = 0) (L : SpatialFramedLink) (r : Fin L.numComponents → Bool)
    (t : SimpleClass C ≃ SimpleClass C) (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)))
    (W : Fin L.numComponents → SimpleClass C → k)
    (hW : ∀ i, r i = true → ∀ s, W i (t s) = W i s)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (L.reverseComponents r).toFramedLink.image G.1.image) :
    valueWithLoops k G (L.reverseComponents r).toFramedLink (fun a : SimpleClass C => a.rep) W =
      valueWithLoops k G L.toFramedLink (fun a : SimpleClass C => a.rep) W := by
  classical
  refine (valueWithLoops_of_disjoint hd' _ _).trans
    (Eq.trans ?_ (valueWithLoops_of_disjoint hd _ _).symm)
  refine Fintype.sum_equiv
    (Equiv.piCongrRight fun i => bif r i then t else Equiv.refl (SimpleClass C)) _ _ fun f => ?_
  change Fin L.numComponents → SimpleClass C at f
  have e : ∀ i, Nonempty (((bif r i then t else Equiv.refl (SimpleClass C)) (f i)).rep ≅
      bif r i then ((f i).repᘁ : C) else (f i).rep) := fun i => by
    cases r i
    · exact ⟨Iso.refl _⟩
    · exact ht (f i)
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (value_withLoops_reverse G hE hP L r _ _ e hd hd')
  show W i (f i) = W i ((bif r i then t else Equiv.refl (SimpleClass C)) (f i))
  cases hr : r i
  · rfl
  · exact (hW i hr (f i)).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] [HasScalarEnd_o k (𝟙_ C)]
  [Fintype (SimpleClass C)] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- The flat circles of the two directions are carried onto one another by running backwards. -/
private theorem point_neg (o : Bool) (t : ℝ) :
    point o (2 * π * -t) 0 = point (!o) (2 * π * t) 0 := by
  rw [show 2 * π * -t = -(2 * π * t) by ring]
  ext i
  fin_cases i <;> cases o <;> simp [point, side]

/-- The weighted meridian that runs with positive linking round a strand run upwards. -/
private theorem valueWithLoops_meridian_weight_upwards (R : ClosedGraph C) (α : R.1.Strand)
    (a : SimpleClass C) (hcol : R.1.strandColour α = a.rep) (w : SimpleClass C → k)
    (K : SpatialFramedLink) (hK : K.numComponents = 1)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ R.1.image ↔ x 0 = 0 ∧ x 1 = 0)
    {s : ℝ → ℝ} (hs : StrictMono s) (hsc : Continuous s)
    (hsd : ∀ z, s z ∈ R.1.domain α) (hrun : ∀ z, φ !₂[0, 0, z] = R.1.curve α (s z))
    (hcurve : ∀ i u, K.curve i u = φ (point true (2 * π * u) 0)) {e : ℝ} (he : e ≠ 0)
    (hfield : ∀ i u, K.framing i u =
      fderiv ℝ φ (point true (2 * π * u) 0) (e • EuclideanSpace.single 2 1))
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    valueWithLoops k R K.toFramedLink (fun s : SimpleClass C => s.rep) (fun _ => w) =
      (∑ U : SimpleClass C, w U * Canon.loopScalar k a.rep U.rep) * value k R := by
  classical
  have : Unique (Fin K.toFramedLink.numComponents) :=
    (finCongr (show K.toFramedLink.numComponents = 1 from hK)).unique
  rw [valueWithLoops_of_disjoint hd, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun f => ?_
  change Fin K.toFramedLink.numComponents → SimpleClass C at f
  rw [Fintype.prod_unique]
  have hf : ((fun s : SimpleClass C => s.rep) ∘ f) = fun _ => (f default).rep :=
    funext fun i => congrArg (fun j => (f j).rep) (Unique.eq_default i)
  have key := value_withLoops_meridian_upwards R α K hK hφ hinj ho haxis hs hsc hsd hrun hcurve he
    hfield (f default).rep (c := Canon.loopScalar k a.rep (f default).rep)
    (by rw [hcol]; exact Canon.rightPartialTrace_monodromy k a.rep (f default).rep) hd
  rw [show value k (withLoops R K.toFramedLink ((fun s : SimpleClass C => s.rep) ∘ f) hd) =
      value k (withLoops R K.toFramedLink (fun _ => (f default).rep) hd) from
    congrArg (fun c => value k (withLoops R K.toFramedLink c hd)) hf, key, ← mul_assoc]
  rfl

/-- **A meridian in weighted colours.**  Beside a graph of loops a meridian framed along a strand of
simple colour `a`, run either way, in a combination of colours that is the same on dual classes,
multiplies the value by the combination of the scalars of the loops round that colour. -/
theorem valueWithLoops_meridian_weight (R : ClosedGraph C) (hE : R.1.numEdges = 0)
    (hP : R.1.numCoupons = 0) (α : R.1.Strand) (a : SimpleClass C)
    (hcol : R.1.strandColour α = a.rep) (t : SimpleClass C ≃ SimpleClass C)
    (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C))) (w : SimpleClass C → k)
    (hw : ∀ s, w (t s) = w s) (o : Bool) (K : SpatialFramedLink) (hK : K.numComponents = 1)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ R.1.image ↔ x 0 = 0 ∧ x 1 = 0)
    {s : ℝ → ℝ} (hs : StrictMono s ∨ StrictAnti s) (hsc : Continuous s)
    (hsd : ∀ z, s z ∈ R.1.domain α) (hrun : ∀ z, φ !₂[0, 0, z] = R.1.curve α (s z))
    (hcurve : ∀ i u, K.curve i u = φ (point o (2 * π * u) 0)) {e : ℝ} (he : e ≠ 0)
    (hfield : ∀ i u, K.framing i u =
      fderiv ℝ φ (point o (2 * π * u) 0) (e • EuclideanSpace.single 2 1))
    (hd : Disjoint K.toFramedLink.image R.1.image) :
    valueWithLoops k R K.toFramedLink (fun s : SimpleClass C => s.rep) (fun _ => w) =
      (∑ U : SimpleClass C, w U * Canon.loopScalar k a.rep U.rep) * value k R := by
  -- run the axis upwards
  wlog hmono : StrictMono s generalizing φ s o e
  · have hanti : StrictAnti s := hs.resolve_left hmono
    have hF : ∀ x, (halfTurn.toFun 1 x : EuclideanSpace ℝ (Fin 3)) = !₂[x 0, -x 1, -x 2] :=
      halfTurn_apply
    have hl : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ halfTurn.toFun 1) x := fun x =>
      (isLocalDiffeomorph_halfTurn x).comp (K := 𝓡 3)
        (P := EuclideanSpace ℝ (Fin 3)) (hφ _)
    refine this (!o) (φ := φ ∘ halfTurn.toFun 1) hl (hinj.comp (halfTurn.injective_at 1))
      (ho.comp (fun x => preservesOrientationAt_halfTurn x)
        (fun x => (hφ x).mdifferentiableAt (by simp))
        (isLocalDiffeomorph_halfTurn.contMDiff.mdifferentiable (by simp)))
      (fun x => by rw [Function.comp_apply, hF, haxis]; simp)
      (s := fun z => s (-z)) (.inl fun x y h => hanti (neg_lt_neg h))
      (hsc.comp continuous_neg) (fun z => hsd _) (fun z => ?_) (fun i u => ?_)
      (e := -e) (neg_ne_zero.2 he) (fun i u => ?_) (fun x y h => hanti (neg_lt_neg h))
    · rw [Function.comp_apply, hF, ← hrun (-z)]
      congr 1
      ext j; fin_cases j <;> simp
    · rw [Function.comp_apply, hF, hcurve]
      congr 1
      ext j; fin_cases j <;> cases o <;> simp [point, side]
    · have hq : halfTurn.toFun 1 (point (!o) (2 * π * u) 0) = point o (2 * π * u) 0 := by
        rw [hF]
        ext j; fin_cases j <;> cases o <;> simp [point, side]
      rw [fderiv_comp _ ((hφ _).mdifferentiableAt (by simp)).differentiableAt
        ((halfTurn.smooth_at 1).differentiable (by simp) _), hfield, hq]
      show _ = fderiv ℝ φ _ (fderiv ℝ (halfTurn.toFun 1) _ _)
      rw [fderiv_halfTurn]
      congr 1
      ext j; fin_cases j <;> simp
  -- run the circle with positive linking
  cases o
  · let K' := K.reverseComponents fun _ => true
    have hd' : Disjoint K'.toFramedLink.image R.1.image := by
      rw [image_toFramedLink K']
      exact (K.toLink.image_reverseComponents_eq _).symm ▸ image_toFramedLink K ▸ hd
    refine (valueWithLoops_reverse_weight R hE hP K (fun _ => true) t ht (fun _ => w)
      (fun _ _ => hw) hd hd').symm.trans ?_
    refine valueWithLoops_meridian_weight_upwards R α a hcol w K' hK hφ hinj ho haxis hmono hsc hsd
      hrun (fun i u => ?_) he (fun i u => ?_) hd'
    · change Fin K.numComponents at i
      show (if true then K.curve i (-u) else K.curve i u) = _
      rw [if_pos rfl, hcurve, point_neg]
      rfl
    · change Fin K.numComponents at i
      show (if true then K.framing i (-u) else K.framing i u) = _
      rw [if_pos rfl, hfield, point_neg]
      rfl
  · exact valueWithLoops_meridian_weight_upwards R α a hcol w K hK hφ hinj ho haxis hmono hsc hsd
      hrun hcurve he hfield hd

end Weighted

end HandleCalculus

end
