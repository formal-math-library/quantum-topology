/-
The rotation of the closure of a knot about which the manifold turns.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.TurnedPiece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Products
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights
import Canon.Sutured.KnotClosure.Models.AngleClosure

/-!
# The closure of a knot about which the manifold turns

A rotation of a closed 3-manifold that turns a tube about a knot extends over the closure of the
exterior by an annulus.  If it turns an angle about the knot, then the closure is the product of the
closed fibre, capped off, and the circle, and the bundle is odd on a torus of orbits.

## Main results

* `InstantonKnot.exists_rotation_closed`, `Supplements.exists_rotation_angle`: the rotation
  extends.
* `Supplements.exists_isTwistedProduct`: the closure is a product.
-/

open scoped Manifold ContDiff
open Set Filter Function Topology
open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {rot : Circle → M → M}

variable (hrot : ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞ fun p : Circle × M => rot p.1 p.2)
  (h1 : ∀ x, rot 1 x = x) (hmul : ∀ b c x, rot (b * c) x = rot b (rot c x))
  (hT : ∀ (c : Circle) t (w : ℂ), rot c (T 0 (t, w)) = T 0 (t, c * w))
include hrot h1 hmul hT

/-- **A rotation that turns the tube extends over the closure** of the exterior by an annulus. -/
theorem exists_rotation_closed :
    ∃ act : Circle → Closed T → Closed T,
      ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞ (fun p : Circle × Closed T => act p.1 p.2) ∧
      (∀ x, act 1 x = x) ∧ (∀ b c x, act (b * c) x = act b (act c x)) ∧
      (∀ c x, ∃ x' : exteriorInterior T, x'.1 = rot c x.1 ∧
        act c ((gluing T).inl x) = (gluing T).inl x') ∧
      ∀ c y, act c ((gluing T).inr y) = (gluing T).inr (turnPiece c y) := by
  have hlevel (c : Circle) (x : M) :
      KnotExterior.levelFn T (rot c x) = KnotExterior.levelFn T x := by
    by_cases hx : x ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hx
      rw [hT, KnotExterior.levelFn_apply, KnotExterior.levelFn_apply, norm_mul, Circle.norm_coe,
        one_mul]
    · rw [KnotExterior.levelFn_of_notMem T hx, KnotExterior.levelFn_of_notMem T]
      rintro ⟨⟨t, w⟩, h⟩
      refine hx ⟨(t, (c⁻¹ : Circle) * w), ?_⟩
      rw [← hT, h, ← hmul, inv_mul_cancel, h1]
  let rotE (c : Circle) (x : exteriorInterior T) : exteriorInterior T :=
    ⟨rot c x.1, (show 0 < KnotExterior.levelFn T x.1 from x.2).trans_eq (hlevel c x.1).symm⟩
  have hcompat (c : Circle) : ∀ x ∈ (gluing T).U,
      (gluing T).inl (rotE c x) = (gluing T).inr (turnPiece c ((gluing T).σ x)) := fun x hx => by
    obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hx
    have hw : ‖(c : ℂ) * w‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
    have hp : phase (c * w) = c * phase w := by
      have h0 : 0 < ‖w‖ := one_pos.trans h₁
      refine Circle.ext ?_
      rw [Circle.coe_mul, coe_phase (norm_pos_iff.1 h0), coe_phase (norm_pos_iff.1 (hw ▸ h0)), hw,
        mul_div_assoc]
    have he : (rotE c x).1 = T 0 (t, c * w) := (congrArg (rot c) e).symm.trans (hT c t w)
    refine (gluing T).inl_eq_inr_iff.2 ⟨⟨(t, c * w),
      ⟨trivial, mem_ball_zero_iff.2 (hw.trans_lt h₂)⟩, he.symm⟩, Subtype.ext ?_⟩
    show (toPiece T (rotE c x).1).1 = turnTorus c (toPiece T x.1).1
    rw [he, ← e, coe_toPiece T (hw ▸ h₁.le) (hw ▸ h₂), coe_toPiece T h₁.le h₂, toTorus, toTorus,
      (shell_data T).2, (shell_data T).2, KnotExterior.discCoord_apply,
      KnotExterior.discCoord_apply, hp, hw, turnTorus_squareInTorus]
  have hs := isSmooth_gluing T
  let act (c : Circle) : Closed T → Closed T :=
    (gluing T).desc (fun x => (gluing T).inl (rotE c x)) fun y => (gluing T).inr (turnPiece c y)
  have hr (c : Circle) (y : piece) : act c ((gluing T).inr y) = (gluing T).inr (turnPiece c y) :=
    (gluing T).desc_inr (hcompat c) y
  refine ⟨act, ?_, fun x => ?_, fun b c x => ?_, fun c x => ⟨rotE c x, rfl, rfl⟩, hr⟩
  · exact Manifold.OpenGluing.contMDiff_uncurry hs (((gluing T).contMDiff_inl hs).comp
      (Manifold.contMDiff_opens_iff.2 (hrot.comp (contMDiff_fst.prodMk
        (contMDiff_subtype_val.comp contMDiff_snd)))))
      ((((gluing T).contMDiff_inr hs).comp contMDiff_turnPiece).congr fun q => hr q.1 q.2)
  · obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj x
    · exact congrArg (gluing T).inl (Subtype.ext (h1 _))
    · exact (hr 1 y).trans (congrArg (gluing T).inr (Subtype.ext (turnTorus_one _)))
  · obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj x
    · exact congrArg (gluing T).inl (Subtype.ext (hmul _ _ _))
    · show act (b * c) ((gluing T).inr y) = act b (act c ((gluing T).inr y))
      rw [hr, hr, hr]
      exact congrArg (gluing T).inr (Subtype.ext (turnTorus_mul _ _ _))

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] hrot in
/-- The rotation keeps the levels of the surface of the closure. -/
theorem _root_.Supplements.squareHeight_rot (c : Circle) (x : M) :
    squareHeight T (rot c x) = squareHeight T x := by
  by_cases hx : x ∈ range (T 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := hx
    rw [hT, squareHeight, squareHeight, (shell_data T).1, (shell_data T).1, (shell_data T).2,
      (shell_data T).2, norm_mul, Circle.norm_coe, one_mul]
  · have hx' : rot c x ∉ range (T 0) := by
      rintro ⟨⟨t, w⟩, h⟩
      refine hx ⟨(t, (c⁻¹ : Circle) * w), ?_⟩
      rw [← hT, h, ← hmul, inv_mul_cancel, h1]
    have h0 {y : M} (hy : y ∉ range (T 0)) : squareHeight T y = 0 := by
      have hd : discCoord T y = 0 := extend_apply' _ _ _ hy
      simp [squareHeight, shellLevel, hd, levelCut_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
    rw [h0 hx, h0 hx']

section Angle

variable {θ : M → ℂ} (hθ : ∀ x ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1)
  (hturn : ∀ c x, θ (rot c x) = c * θ x)

omit hmul hT [IsManifold (𝓡 3) ∞ M] [T2Space M] in
include hθ hturn in
/-- An angle that the rotation turns has no critical points. -/
theorem _root_.Supplements.mfderiv_angle_ne_zero {x : M} (hx : x ∉ K.carrier) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0 := by
  have h3 : rot (Circle.exp 0) x = x := by rw [Circle.exp_zero, h1]
  have h4 := angularForm_ne_zero_of_curve (F := θ) (γ := fun s => rot (.exp s) x) (hθ x hx).2
    ((hrot.comp (contMDiff_circleExp.prodMk contMDiff_const)).mdifferentiable (by simp) 0)
    (by rw [h3]; exact (hθ x hx).1.mdifferentiableAt (by simp))
    (.of_forall fun s => (hturn _ x).trans (mul_comm _ _))
  rw [h3] at h4
  exact mfderiv_ne_zero_of_angularForm_ne_zero h4

variable (hθT : ∀ j t (w : ℂ), w ≠ 0 → θ (T j (t, w)) = w / (‖w‖ : ℂ))

include hturn hθT in
/-- **The rotation of the closure turns the angle and keeps the surface.** -/
theorem _root_.Supplements.exists_rotation_angle :
    ∃ act : Circle → Closed T → Closed T,
      ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞ (fun p : Circle × Closed T => act p.1 p.2) ∧
      (∀ x, act 1 x = x) ∧ (∀ b c x, act (b * c) x = act b (act c x)) ∧
      (∀ c p, cappedFun T θ id (act c p) = c * cappedFun T θ id p) ∧
      ∀ c p, surfaceDual T (act c p) = surfaceDual T p := by
  obtain ⟨act, hsm, hone, hact, hl, hr⟩ := exists_rotation_closed hrot h1 hmul hT
  refine ⟨act, hsm, hone, hact, fun c p => ?_, fun c p => ?_⟩
  · obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
    · obtain ⟨x', hx', e⟩ := hl c x
      exact (congrArg (cappedFun T θ id) e).trans ((congrArg θ hx').trans (hturn c x.1))
    · exact (congrArg (cappedFun T θ id) (hr c y)).trans ((cappedFun_id_inr hθT _).trans
        (Eq.trans (b := (c : ℂ) * torusCoord 0 y.1) (by simp [turnPiece, turnTorus])
          (congrArg _ (cappedFun_id_inr hθT y).symm)))
  · obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
    · obtain ⟨x', hx', e⟩ := hl c x
      refine (congrArg (surfaceDual T) e).trans ?_
      show outerDual T x' = outerDual T x
      rw [outerDual, outerDual, hx', Supplements.squareHeight_rot h1 hmul hT]
    · have h2 (z : piece) : surfaceDual T ((gluing T).inr z) = innerDual z.1 :=
        glueFun_inr T (fun x hx => innerDual_toPiece T hx) z
      refine (congrArg (surfaceDual T) (hr c y)).trans ((h2 _).trans (Eq.trans ?_ (h2 y).symm))
      have h3 : squareCoord (turnPiece c y).1 = squareCoord y.1 := by
        simp [turnPiece, turnTorus, squareCoord]
      have h4 : torusCoord 2 (turnPiece c y).1 = torusCoord 2 y.1 := by simp [turnPiece, turnTorus]
      have h5 : (turnPiece c y).1 ∈ openSquare ↔ y.1 ∈ openSquare := by
        simp [turnPiece, turnTorus, openSquare]
      by_cases h : y.1 ∈ openSquare
      · rw [innerDual, innerDual, if_pos (h5.2 h), if_pos h, h3]
      · rw [innerDual, innerDual, if_neg (mt h5.1 h), if_neg h, h4]

variable [CompactSpace M] {oM : Manifold.Orientation (𝓡 3) M} (ho : T.PreservesOrientation oM)
  {oY : Manifold.Orientation (𝓡 3) (Closed T)}
  (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) {g : ℕ}
  (hg : Surface.IsOfType ↥(K.carrier ∪ {x | θ x = 1}) g 1 0)
include hθ hturn hθT ho hY hg

/-- **The closure is the product of the closed fibre, capped off, and the circle**, and the diagonal
curve is odd on a torus of orbits. -/
theorem _root_.Supplements.exists_isTwistedProduct : ∃ (_ : ConnectedSpace (Closed T))
    (hE : IsOddSurface (range (middleCircle T .id)) (cappedFun T θ id) (g + 1)),
    (hE.marked oY).IsTwistedProduct (g + 1) := by
  have hE := isOddSurface_cappedFun_id (fun x hx => ⟨(hθ x hx).1, (hθ x hx).2,
    Supplements.mfderiv_angle_ne_zero hrot h1 hθ hturn hx⟩) hθT ho hY hg
  obtain ⟨act, hsm, hone, hact, hEact, hdual⟩ :=
    Supplements.exists_rotation_angle hrot h1 hmul hT hturn hθT
  have hn (p : Closed T) : cappedFun T θ id p ≠ 0 := norm_pos_iff.1 (hE.norm_eq_one p ▸ one_pos)
  have : ConnectedSpace {p | cappedFun T θ id p = 1} := hE.isOfType.connectedSpace
  have : ConnectedSpace (Closed T) := by
    refine Surjective.connectedSpace (f := fun q : Circle × {p | cappedFun T θ id p = 1} =>
      act q.1 q.2.1) (fun p => ?_)
      (hsm.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    obtain ⟨c, hc⟩ : ∃ c : Circle, (c : ℂ) = cappedFun T θ id p :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 (hE.norm_eq_one p)⟩, rfl⟩
    refine ⟨⟨c, act c⁻¹ p, ?_⟩, ?_⟩
    · show cappedFun T θ id (act c⁻¹ p) = 1
      rw [hEact, ← hc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    · show act c (act c⁻¹ p) = p
      rw [← hact, mul_inv_cancel, hone]
  have hfree : IsFreeCircleAction act univ := ⟨fun _ => mapsTo_univ _ _, fun y _ => hone y,
    fun b c y _ => hact b c y, fun c y _ h => Circle.ext (mul_right_cancel₀ (hn y)
      ((hEact c y).symm.trans ((congrArg _ h).trans (one_mul _).symm))), hsm.contMDiffOn⟩
  exact ⟨this, hE, hE, act, ⟨hfree, hEact⟩, surfaceDual T, isOddSurface_dual ho hY .id, hdual⟩

end Angle

end FurtherProofs.InstantonKnot

end
