import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.StrandGlue

/-!
# Reflection of a band

The reflection `y ↦ 1 - y` exchanges the two points of a pair and keeps a band while reversing its
sign, so the cell of a band is conjugate, past the arcs over the reflection, to the same band with
the opposite sign.

## Main results

* `Bord2.zeroSet_neg`: a zero set of the negated function has the opposite sign.
* `Bord2.isConj_reflect`.
-/

open Set Filter Topology Module CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

open SignedSubmanifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
  {b : Basis (Fin (d + 1)) ℝ E} {ε : Type u} [InvolutiveNeg ε]

/-- Negating a function negates the sign of its zero set. -/
theorem zeroSet_neg {F : E → ℝ} (hF : IsRegularFunction F)
    (hF' : IsRegularFunction fun x ↦ -F x) (c : ε) :
    zeroSet b hF' c = zeroSet b hF (-c) := by
  have hn : ∀ q n, fderiv ℝ (fun x ↦ -F x) q n = fderiv ℝ F q (-n) := fun q n ↦ by
    rw [fderiv_fun_neg, map_neg]
    rfl
  have hset : {q | -F q = 0} = {q | F q = 0} := Set.ext fun q ↦ neg_eq_zero
  refine SignedSubmanifold.ext hset (funext fun q ↦ funext fun w ↦ funext fun x ↦ propext ?_)
  show (IsTangentFrame {x | -F x = 0} q w ∧ _) ↔ IsTangentFrame {x | F x = 0} q w ∧ _
  rw [hset]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨n, hn', h⟩
    refine ⟨-n, (hn q n) ▸ hn', ?_⟩
    rw [← neg_one_smul ℝ n, normalDet_smul, neg_one_mul, neg_neg]
    exact h.symm.imp (fun h ↦ ⟨neg_pos.2 h.1, h.2⟩) fun h ↦ ⟨neg_lt_zero.2 h.1, h.2⟩
  · rintro ⟨n, hn', h⟩
    refine ⟨-n, by rw [hn, neg_neg]; exact hn', ?_⟩
    rw [← neg_one_smul ℝ n, normalDet_smul, neg_one_mul]
    rw [neg_neg] at h
    exact h.symm.imp (fun h ↦ ⟨neg_pos.2 h.1, h.2⟩) fun h ↦ ⟨neg_lt_zero.2 h.1, h.2⟩

/-- The reflection of a line in `1 / 2`. -/
abbrev reflectMove : ℝ ≃ₜ ℝ := lineMove (-1) (neg_ne_zero.2 one_ne_zero) (-1)

/-- A diffeomorphism of negative determinant which keeps a function reverses the sign of its zero
set. -/
theorem reflect_spec (G : Retractable E V) (hG : G.source = univ) {F : E → ℝ}
    (hF : IsRegularFunction F) (c : ε) (θ : E ≃ₜ E)
    (h : ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm)
    (hd : ∀ x, LinearMap.det (fderiv ℝ θ x).toLinearMap = -1)
    (hd' : ∀ x, LinearMap.det (fderiv ℝ θ.symm x).toLinearMap = -1) (hθ : ∀ x, F (θ x) = F x) :
    IsSignedMap (pushMap G θ) ((zeroSet b hF c).map G (hG.symm ▸ subset_univ _))
        ((zeroSet b hF (-c)).map G (hG.symm ▸ subset_univ _)) ∧
      IsSignedMap (pushMap G θ.symm) ((zeroSet b hF (-c)).map G (hG.symm ▸ subset_univ _))
        ((zeroSet b hF c).map G (hG.symm ▸ subset_univ _)) ∧
      LeftInvOn (pushMap G θ.symm) (pushMap G θ)
        ((zeroSet b hF c).map G (hG.symm ▸ subset_univ _)).carrier ∧
      LeftInvOn (pushMap G θ) (pushMap G θ.symm)
        ((zeroSet b hF (-c)).map G (hG.symm ▸ subset_univ _)).carrier := by
  have hF' : IsRegularFunction fun x ↦ -F x := by
    simpa using hF.comp_homeomorph (Homeomorph.refl E) contDiff_id contDiff_id
      (k := -1) (neg_ne_zero.2 one_ne_zero)
  have hθ' : ∀ x, F (θ.symm x) = F x := fun x ↦ by rw [← hθ, θ.apply_symm_apply]
  refine ⟨?_, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · refine (isSignedMap_map G _).comp (IsSignedMap.comp ?_ (isSignedMap_map_inv G _))
    rw [← zeroSet_neg hF hF' c]
    exact isSignedMap_zeroSet_of_factor hF hF' c (k := -1) θ h.1 h.2
      (fun x _ ↦ by rw [hd]; norm_num) (fun x ↦ by rw [hθ, neg_one_mul])
      (neg_ne_zero.2 one_ne_zero)
  · refine (isSignedMap_map G _).comp (IsSignedMap.comp ?_ (isSignedMap_map_inv G _))
    rw [← zeroSet_neg hF hF' c]
    exact isSignedMap_zeroSet_of_factor hF' hF c (k := -1) θ.symm h.2 (by simpa using h.1)
      (fun x _ ↦ by rw [hd']; norm_num) (fun x ↦ by rw [hθ', neg_one_mul, neg_neg])
      (neg_ne_zero.2 one_ne_zero)
  all_goals
    have hq₁ := ((G.mem_map_iff (hG.symm ▸ subset_univ _)).1 hq).1
    simp [pushMap, G.left_inv _ (hG.symm ▸ mem_univ _), hq₁]

theorem reflectMove_apply (y : ℝ) : reflectMove y = 1 - y := by
  rw [lineMove_apply]
  ring

theorem det_reflectMove :
    (∀ y, LinearMap.det (fderiv ℝ reflectMove y).toLinearMap = -1) ∧
      ∀ y, LinearMap.det (fderiv ℝ reflectMove.symm y).toLinearMap = -1 :=
  ⟨det_fderiv_lineMove _ _ _, fun y ↦ (det_fderiv_lineMove_symm _ _ _ y).trans (by norm_num)⟩

variable {X Y : BordismPoints ε} {c : ε}

theorem reflect_points (hX : IsLineEnd X pairFn c) (hY : IsLineEnd Y pairFn (-c)) :
    IsSignedMap (pushMap lineTag reflectMove) X.toSubmanifold Y.toSubmanifold ∧
      IsSignedMap (pushMap lineTag reflectMove.symm) Y.toSubmanifold X.toSubmanifold ∧
      LeftInvOn (pushMap lineTag reflectMove.symm) (pushMap lineTag reflectMove)
        X.toSubmanifold.carrier ∧
      LeftInvOn (pushMap lineTag reflectMove) (pushMap lineTag reflectMove.symm)
        Y.toSubmanifold.carrier := by
  have h := reflect_spec (b := positionBasis) lineTag rfl hX.regular c reflectMove
    (contDiff_lineMove _ _ _) det_reflectMove.1 det_reflectMove.2 fun y ↦ by
      rw [reflectMove_apply]
      simp only [pairFn]
      ring
  rw [← hX.eq_linePoints, ← hY.eq_linePoints]
  exact h

/-- The bijection of two pairs which reverses their order. -/
def reflectEquiv (hX : IsLineEnd X pairFn c) (hY : IsLineEnd Y pairFn (-c)) : X.DiffeoRep Y where
  toFun := pushMap lineTag reflectMove
  invFun := pushMap lineTag reflectMove.symm
  isSignedMap_toFun := (reflect_points hX hY).1
  isSignedMap_invFun := (reflect_points hX hY).2.1
  left_inv := (reflect_points hX hY).2.2.1
  right_inv := (reflect_points hX hY).2.2.2

theorem reflect_curve (γ : CurveProfile pairFn pairFn) (hγ : ∀ t y, γ.fn (t, 1 - y) = γ.fn (t, y))
    (hX : IsLineEnd X pairFn c) (hY : IsLineEnd Y pairFn (-c)) :
    let M := γ.bordism hX hX
    let N := γ.bordism hY hY
    IsSignedMap (Prod.map id (pushMap lineTag reflectMove)) M.toSubmanifold N.toSubmanifold ∧
      IsSignedMap (Prod.map id (pushMap lineTag reflectMove.symm)) N.toSubmanifold M.toSubmanifold ∧
      LeftInvOn (Prod.map id (pushMap lineTag reflectMove.symm))
        (Prod.map id (pushMap lineTag reflectMove)) M.toSubmanifold.carrier ∧
      LeftInvOn (Prod.map id (pushMap lineTag reflectMove))
        (Prod.map id (pushMap lineTag reflectMove.symm)) N.toSubmanifold.carrier :=
  have hR := contDiff_lineMove (-1) (neg_ne_zero.2 one_ne_zero) (-1)
  reflect_spec (b := curveBasis) lineTag.prodId lineTag_prodId_source γ.regular c
    ((Homeomorph.refl ℝ).prodCongr reflectMove)
    ⟨contDiff_refl_prodCongr _ hR.1, contDiff_refl_prodCongr _ hR.2⟩
    (fun x ↦ (det_fderiv_refl_prodCongr _ hR.1 x).trans (det_reflectMove.1 _))
    (fun x ↦ (det_fderiv_refl_prodCongr _ hR.2 x).trans (det_reflectMove.2 _))
    fun x ↦ (congrArg (fun y ↦ γ.fn (x.1, y)) (reflectMove_apply x.2)).trans (hγ x.1 x.2)

theorem reflect_surface {γ γ' : CurveProfile pairFn pairFn} (S : SurfaceProfile γ γ')
    (hS : ∀ s t y, S.fn (s, t, 1 - y) = S.fn (s, t, y))
    (hX : IsLineEnd X pairFn c) (hY : IsLineEnd Y pairFn (-c)) :
    let M := S.bordism hX hX
    let N := S.bordism hY hY
    IsSignedMap (Prod.map id (Prod.map id (pushMap lineTag reflectMove))) M.toSubmanifold
        N.toSubmanifold ∧
      IsSignedMap (Prod.map id (Prod.map id (pushMap lineTag reflectMove.symm))) N.toSubmanifold
        M.toSubmanifold ∧
      LeftInvOn (Prod.map id (Prod.map id (pushMap lineTag reflectMove.symm)))
        (Prod.map id (Prod.map id (pushMap lineTag reflectMove))) M.toSubmanifold.carrier ∧
      LeftInvOn (Prod.map id (Prod.map id (pushMap lineTag reflectMove)))
        (Prod.map id (Prod.map id (pushMap lineTag reflectMove.symm))) N.toSubmanifold.carrier :=
  have hR := contDiff_lineMove (-1) (neg_ne_zero.2 one_ne_zero) (-1)
  have hR₁ := contDiff_refl_prodCongr _ hR.1
  have hR₂ := contDiff_refl_prodCongr _ hR.2
  reflect_spec (b := surfaceBasis) lineTag.prodId.prodId lineTag_prodId_prodId_source S.regular c
    ((Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl ℝ).prodCongr reflectMove))
    ⟨contDiff_refl_prodCongr _ hR₁, contDiff_refl_prodCongr _ hR₂⟩
    (fun x ↦ (det_fderiv_refl_prodCongr _ hR₁ x).trans
      ((det_fderiv_refl_prodCongr _ hR.1 _).trans (det_reflectMove.1 _)))
    (fun x ↦ (det_fderiv_refl_prodCongr _ hR₂ x).trans
      ((det_fderiv_refl_prodCongr _ hR.2 _).trans (det_reflectMove.2 _)))
    fun x ↦ (congrArg (fun y ↦ S.fn (x.1, x.2.1, y)) (reflectMove_apply x.2.2)).trans
      (hS x.1 x.2.1 x.2.2)

/-- The arcs over the reflection. -/
abbrev reflectArcs (hX : IsLineEnd X pairFn c) (hY : IsLineEnd Y pairFn (-c)) : X ⟶ Y :=
  BordismPoints.arcsHom (reflectEquiv hX hY)

variable (γ : CurveProfile pairFn pairFn) (hγ : ∀ t y, γ.fn (t, 1 - y) = γ.fn (t, y))
  (hX : IsLineEnd X pairFn c) (hY : IsLineEnd Y pairFn (-c))

/-- A band relabelled as its reflection. -/
def reflectRelabelling : MooreBordism.Relabelling (γ.bordism hX hX) (γ.bordism hY hY) :=
  ⟨((Prod.map id (pushMap lineTag reflectMove), Prod.map id (pushMap lineTag reflectMove.symm)),
      reflectEquiv hX hY, reflectEquiv hX hY),
    (reflect_curve γ hγ hX hY).1,
    (reflect_curve γ hγ hX hY).2.1,
    (reflect_curve γ hγ hX hY).2.2.1,
    (reflect_curve γ hγ hX hY).2.2.2,
    fun _ _ => rfl,
    rfl,
    ⟨1, one_pos, fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩⟩

/-- The frame of a band and its reflection. -/
def reflectFrame : BordismPoints.SquareFrame (reflectArcs hX hY) (reflectArcs hX hY)
    (γ.bordism hX hX : X ⟶ X) (γ.bordism hY hY : Y ⟶ Y) where
  left := MooreBordism.Relabelling.arcs (reflectEquiv hX hY)
  right := MooreBordism.Relabelling.arcs (reflectEquiv hX hY)
  map := reflectRelabelling γ hγ hX hY
  left_source _ _ := rfl
  right_source _ _ := rfl
  map_source _ _ := rfl
  map_target _ _ := rfl

include hγ in
/-- The cell of a symmetric band is conjugate, past the reflection, to itself with the opposite
sign. -/
theorem isConj_reflect {γ' : CurveProfile pairFn pairFn}
    (hγ' : ∀ t y, γ'.fn (t, 1 - y) = γ'.fn (t, y)) (S : SurfaceProfile γ γ')
    (hS : ∀ s t y, S.fn (s, t, 1 - y) = S.fn (s, t, y)) :
    TwoCell.IsConj
      ((TwoCell.mk (S.bordism hX hX) : (γ.bordism hX hX : X ⟶ X) ⟶ γ'.bordism hX hX) ▷
        reflectArcs hX hY)
      (reflectArcs hX hY ◁
        (TwoCell.mk (S.bordism hY hY) : (γ.bordism hY hY : Y ⟶ Y) ⟶ γ'.bordism hY hY)) := by
  have hc : TwoCell.Corresponds (reflectFrame γ hγ hX hY).map (reflectFrame γ' hγ' hX hY).map
      (TwoCell.mk (S.bordism hX hX)) (TwoCell.mk (S.bordism hY hY)) := by
    refine ⟨_, _, rfl, rfl, _, _, (reflect_surface S hS hX hY).1, (reflect_surface S hS hX hY).2.1,
      (reflect_surface S hS hX hY).2.2.1, (reflect_surface S hS hX hY).2.2.2,
      TwoBordism.hasBoundary_map_position _ _, TwoBordism.hasBoundary_map_position _ _⟩
  exact ⟨(BordismPoints.squareIso (reflectFrame γ hγ hX hY)).hom,
    (BordismPoints.squareIso (reflectFrame γ' hγ' hX hY)).hom,
    TwoCell.isSweep_squareIso _,
    TwoCell.isSweep_squareIso _, BordismPoints.IsSquareAlong.natural
      (BordismPoints.isSquareAlong_squareIso _) (BordismPoints.isSquareAlong_squareIso _) hc
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl⟩

end Canon.Bord2
