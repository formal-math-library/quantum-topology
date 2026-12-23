import Canon.TangleGeneral.Higher.Proofs.Birth.GraphAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.ProductChange

/-!
# The data along the axes of graphs with shares

A graph of a straight frame whose values follow the shears with shares reads, at a point of the
axis, the mark of its source point on the lifts along a slope between that of the source plane and
that of the profile. Where this mark reads on every lift the product of the coordinates plus a
multiple of the square of the row of the axis, and on the span the rows, the data are in the class,
the axis being dual to the last row, its row in the span and the slopes allowing the second
derivatives.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.exists_hasMemberAxisData_sharedGraph`: **the data along
  the axes at all shares.**
-/

open Matrix Set HigherBord HigherTangle
open CobordismGeneral (CriticalData axisRestriction frameMap frameMap_apply)
open CobordismGeneral.Generation (axisJet axisJet_cubic axisJet_hessian rowDir)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {p : Fin (n + 1)} {ι : Type} [Fintype ι]
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {kk kk' : Fin (k + (n + 1)) → ℕ}
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} {ax : Fin (k + n)}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {θ : Fin (k + (n + 1)) → ℝ}
  {w : Fin (l + 1) → ℝ} {J : ∀ a, IntSimplex (kk a) l}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk' l}

/-- The slopes of the labels of a frame are read in the coordinates of the plane. -/
theorem StraightFrame.slope_frameLabels {g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {s : ExtSimplex l} {E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ}
    {J : CriticalData (n + 1) (FramedLabel (k + n) n)} {ν : Fin (n + 1) → Fin (k + n) → ℝ}
    (hlabel : J.label = F.frameLabels s.1 ν θ E) (u : Fin (n + 1) → ℝ) (e : Fin (n + 1)) :
    (Fin.snoc (fun c : Fin n ↦ (g *ᵥ fun r ↦
        Real.exp (θ r.castSucc / 2) * F.lift s.1 (E *ᵥ u) r) (Fin.natAdd k c)) 0 :
        Fin (n + 1) → ℝ) e = (slopeData g J).slope u e := by
  have hu : E *ᵥ u = ∑ e, u e • Eᵀ e := funext fun q ↦ by
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  show _ = frameMap (rowVectors g _) u e
  rw [frameMap_apply]
  induction e using Fin.lastCases with
  | last => simp [Finset.sum_apply, rowVectors]
  | cast e =>
    simp [Finset.sum_apply, rowVectors, hu, map_sum, mulVec, dotProduct, Finset.mul_sum,
      StraightFrame.frameLabels, hlabel, mul_left_comm]
    exact Finset.sum_comm

variable {s : ExtSimplex l} (h : IsStraightFrame R F) {a₀ : ι}
include h

/-- The jets of a frame orthonormal for the product plus a multiple of the square of the row of the
axis are in the class. -/
private theorem IsStraightFrame.isPairClass_of_squareProduct (hi : i ≤ n) (τ : ℝ)
    (hrlift : ∀ y, F.lift s.1 y ax = R s.1 a₀ (Fin.last i) ⬝ᵥ y)
    (haxis : F.axis s.1 = dualRow (F.rows s.1) (Fin.last i))
    (hspan : rowProjection (F.rows s.1) *ᵥ R s.1 a₀ (Fin.last i) = R s.1 a₀ (Fin.last i))
    (hslope : ∀ b x e, F.plane s.1 (F.lift s.1 x) = F.lift s.1 x →
      (R s.1 b *ᵥ x) e = (Fin.snoc (fun c : Fin n ↦ (g b *ᵥ fun r ↦
        Real.exp (θ r.castSucc / 2) * F.lift s.1 x r) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ)
          (rowDir e))
    {ν : Fin (n + 1) → Fin (k + n) → ℝ}
    (hν : ∀ (b : Fin (i + 1)) x, rowProjection (F.rows s.1) *ᵥ x = x →
      F.plane s.1 (F.lift s.1 x) = F.lift s.1 x →
      ν (b.castLE (Nat.succ_le_succ hi)) ⬝ᵥ x = (F.rows s.1 *ᵥ x) b)
    {lam : ℝ} {E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ}
    (hE : Eᵀ * (1 + lam • vecMulVec (R s.1 a₀ (Fin.last i)) (R s.1 a₀ (Fin.last i))) * E = 1)
    (hEP : ∀ b, F.plane s.1 (F.lift s.1 (Eᵀ b)) = F.lift s.1 (Eᵀ b)) {c c' a : ℝ} (ha : 0 < a)
    (hc : c ∈ uIcc 0 c') {D : CriticalData (n + 1) (FramedLabel (k + n) n)}
    (hDH : ∀ u w, D.hessian u w = (E *ᵥ u) ⬝ᵥ F.formAt τ s.1 *ᵥ (E *ᵥ w) +
      c * (F.lift s.1 (E *ᵥ u) ax * F.lift s.1 (E *ᵥ w) ax))
    (hDC : ∀ u, D.cubic u = a * F.lift s.1 (E *ᵥ u) ax ^ 3)
    (hDl : D.label = F.frameLabels s.1 ν θ E)
    (hc' : c' < 0 → ∀ b, IsSlopeForm (R s.1 b) (F.rows s.1) (F.formAt τ s.1 +
      c' • vecMulVec (R s.1 a₀ (Fin.last i)) (R s.1 a₀ (Fin.last i)))) :
    IsPairClass g i D := by
  obtain ⟨hcone, hal, hsl⟩ := h.straightPath_mem τ s.1
  set B := F.rows s.1
  set r := R s.1 a₀ (Fin.last i)
  have hB : IsUnit (B * Bᵀ).det := h.isUnit_det _
  have haxisTau : straightPathAxis B (F.axis s.1) (pieceClock 1 τ) = dualRow B (Fin.last i) := by
    rw [straightPathAxis, haxis]
    module
  rw [haxisTau] at hcone hal
  have hspanE : ∀ e, E *ᵥ (Eᵀ *ᵥ ((1 + lam • vecMulVec r r) *ᵥ (Bᵀ *ᵥ e))) = Bᵀ *ᵥ e := fun e ↦
    h.mulVec_frame hE hEP (h.span_mem s e)
  have hQB : ∀ e, rowProjection B *ᵥ ((1 + lam • vecMulVec r r) *ᵥ (Bᵀ *ᵥ e)) =
      (1 + lam • vecMulVec r r) *ᵥ (Bᵀ *ᵥ e) := fun e ↦ by
    simp only [add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      mulVec_add, mulVec_smul, rowProjection_mulVec_transpose hB, hspan]
  have hPE : ∀ u, F.plane s.1 (F.lift s.1 (E *ᵥ u)) = F.lift s.1 (E *ᵥ u) := fun u ↦ by
    rw [show E *ᵥ u = ∑ e, u e • Eᵀ e from funext fun q ↦ by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]]
    simp [map_sum, hEP]
  have : Nonempty ι := ⟨a₀⟩
  refine isPairClass_of_changedFrame (ℓ := fun b ↦ ν (b.castLE (Nat.succ_le_succ hi)))
    (R := R s.1) (r := r) (H := F.formAt τ s.1) (a := a) hi hB hE
    hspanE hQB hal hcone hspan (hcone a₀).2.1
    (fun u u' ↦ by rw [hDH, hrlift, hrlift]) hc (fun u ↦ by rw [hDC, hrlift]) ha
    (fun b ↦ ?_) (fun b ↦ ?_) (fun b u e ↦ ?_) hsl hc'
  · refine sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)
    set x := rowProjection B *ᵥ ν (b.castLE (Nat.succ_le_succ hi)) - B b with hx
    have hrow : rowProjection B *ᵥ B b = B b := by
      rw [show B b = Bᵀ *ᵥ Pi.single b 1 from funext fun q ↦ by simp [Matrix.mulVec_single],
        rowProjection_mulVec_transpose hB]
    have hfix : rowProjection B *ᵥ x = x := by
      rw [hx, mulVec_sub, mulVec_mulVec, rowProjection_mul_self hB, hrow]
    have hplane : F.plane s.1 (F.lift s.1 x) = F.lift s.1 x := by
      rw [← hfix, rowProjection, ← mulVec_mulVec, ← mulVec_mulVec]
      exact h.span_mem s _
    nth_rw 1 [hx]
    rw [sub_dotProduct, rowProjection_dotProduct, hfix, hν b x hfix hplane]
    exact sub_self _
  · rw [hDl]
    exact funext fun e ↦ dotProduct_comm (ν _) (Eᵀ e)
  · rw [hslope b _ e (hPE u)]
    exact StraightFrame.slope_frameLabels hDl u _

omit h in
/-- A covector read on lifts. -/
private theorem lifted_covector_dotProduct {a b c : ℕ} (ν : Fin a → ℝ)
    (S : Matrix (Fin a) (Fin b) ℝ) (L : (Fin c → ℝ) →L[ℝ] (Fin b → ℝ)) (x : Fin c → ℝ) :
    ((ν ᵥ* S) ᵥ* LinearMap.toMatrix' L.toLinearMap) ⬝ᵥ x = ν ⬝ᵥ S *ᵥ L x := by
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, LinearMap.toMatrix'_mulVec,
    ContinuousLinearMap.coe_coe]

/-- **The data along the axes of graphs with shares**: the axis is dual to the last row, the row of
the axis in the span, the source mark reads on each lift the product of the coordinates plus a
multiple of the square of the axis and on the span the rows, and the slopes allow the negative
second derivatives at the points of the axis in the box. -/
theorem IsStraightFrame.exists_hasMemberAxisData_sharedGraph
    (hp : (p : ℕ) = i) (hn : 0 < n) (hax : (ax : ℕ) + 1 = k + n)
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
    (haxis : F.axis s.1 = dualRow (F.rows s.1) (Fin.last i))
    (hspan : rowProjection (F.rows s.1) *ᵥ R s.1 a₀ (Fin.last i) = R s.1 a₀ (Fin.last i))
    (hslope : ∀ b x e, F.plane s.1 (F.lift s.1 x) = F.lift s.1 x →
      (R s.1 b *ᵥ x) e = (Fin.snoc (fun c : Fin n ↦ (g b *ᵥ fun r ↦
        Real.exp (θ r.castSucc / 2) * F.lift s.1 x r) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ)
          (rowDir e))
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax w) J)
    (sh : C(ExtSimplex l, unitInterval))
    (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex l, IsSourcePlane (F.plane u.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o u, u), ho u⟩)))
    {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    (hprod : ∀ c : ℝ, ∃ lam : ℝ, ∀ x x', F.plane s.1 x = x → F.plane s.1 x' = x' →
      weightedDot (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.1 (slopeLift ax c *ᵥ x)
        (slopeLift ax c *ᵥ x') =
          F.read s.1 x ⬝ᵥ F.read s.1 x' + lam * (x ax * x' ax))
    (hcov : ∀ (c : ℝ) (b : Fin (i + 1)) x, F.plane s.1 x = x →
      rowProjection (F.rows s.1) *ᵥ F.read s.1 x = F.read s.1 x →
      (ρ.label ⟨(o s, s), ho s⟩).1.1.2.1 (b.castLE (by omega)) ⬝ᵥ (slopeLift ax c *ᵥ x) =
        (F.rows s.1 *ᵥ F.read s.1 x) b)
    (hwt : (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = θ)
    (hbd : ∀ Y, (F.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily J →
      let c := deriv (deriv fun X ↦ F.profileAt (StraightFrame.moveTime w s.1) X s.1) Y
      c < 0 → ∀ b, IsSlopeForm (R s.1 b) (F.rows s.1)
        (F.formAt (StraightFrame.moveTime w s.1) s.1 +
          c • vecMulVec (R s.1 a₀ (Fin.last i)) (R s.1 a₀ (Fin.last i)))) :
    ∃ dom φ G sh', IsBirthChart (l := 0) p
        (memberOverPoint (planeGraphSet F.centre F.plane (F.timedHeight ax w) J) s)
        dom φ G sh' ∧
      HasMemberAxisData p (IsPairClass g i)
        (simplexMembers (planeGraphLabelled h.isPlaneField h.contDiff_centre
          (h.contDiff_timedHeight ax w) hJ (markTwistAction k n) sh ρ (sectionPoints _ o ho)
            fun q ↦ hU q.1.2) s) dom φ G := by
  have hi : i ≤ n := by omega
  have hrlift : ∀ y, F.lift s.1 y ax = R s.1 a₀ (Fin.last i) ⬝ᵥ y := fun y ↦
    (hR (Fin.last i) ax (by simp; omega) (by simp; omega) y).symm
  have hne : F.lift s.1 (straightPathAxis (F.rows s.1) (F.axis s.1)
      (pieceClock 1 (StraightFrame.moveTime w s.1))) ax ≠ 0 := by
    rw [hrlift]
    exact ((h.straightPath_mem _ s.1).1 a₀).2.1.ne'
  obtain ⟨dom, φ, G, sh', T, hchart, hφ, hG, hT, hcoord, hd⟩ :=
    h.exists_chart_straightData hp hn hax a₀ hR w J
  refine ⟨dom, φ, G, sh', hchart, fun Y _ z hz M hM c hc ↦ ?_⟩
  rw [hφ] at hz
  obtain ⟨hY, hwz, hdot, hread⟩ :=
    h.readings_label_planeGraphLabelled hne hJ sh o ho hU hsrc hz
  obtain ⟨x₀, hμ⟩ := h.exists_isInflectedProfile (StraightFrame.moveTime w s.1) s.1
  obtain ⟨cs, hcs⟩ : ∃ cs, a + (sh s : ℝ) *
      (deriv (fun X ↦ F.profileAt (StraightFrame.moveTime w s.1) X s.1) Y - a) = cs := ⟨_, rfl⟩
  simp only [hcs] at hdot hread
  obtain ⟨lam, hlam⟩ := hprod cs
  let φY := sheetVelocity φ (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1)
  let T' := (F.read s.1).comp T
  have hT' : ∀ x, F.lift s.1 (T' x) = T x := fun x ↦ h.lift_read _ _
  have hV : ∀ x, φY x = horizontalIncl k n (T x) +
      (deriv (fun X ↦ F.profileAt (StraightFrame.moveTime w s.1) X s.1) Y * T x ax) •
        lastUnit k n :=
    fun x ↦ (hd Y x 0).1
  have hPT : ∀ x, F.plane s.1 (T x) = T x := fun x ↦ (hT _).2 ⟨x, rfl⟩
  let E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ := Matrix.of fun q b ↦ T' (M b) q
  have hEu : ∀ u, E *ᵥ u = T' (frameMap M u) := fun u ↦ by
    rw [frameMap_apply, map_sum]
    funext q
    simp [E, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hEP : ∀ b, F.plane s.1 (F.lift s.1 (Eᵀ b)) = F.lift s.1 (Eᵀ b) := fun b ↦ by
    rw [show Eᵀ b = T' (M b) from rfl, hT']
    exact hPT _
  have hE : Eᵀ * (1 + lam • vecMulVec (R s.1 a₀ (Fin.last i)) (R s.1 a₀ (Fin.last i))) * E = 1 := by
    ext b e
    have := hM.weightedDot_eq b e
    rw [coordVector_velocityFrame, coordVector_velocityFrame, hV, hV,
      hdot _ _ (hPT _) (hPT _), hlam _ _ (hPT _) (hPT _)] at this
    refine Eq.trans ?_ (this.trans (Matrix.one_apply (i := b) (j := e)).symm)
    rw [← hT' (M b), ← hT' (M e), h.read_lift, h.read_lift, hrlift, hrlift,
      ← show E *ᵥ Pi.single b 1 = T' (M b) from mulVec_single_one E b,
      ← show E *ᵥ Pi.single e 1 = T' (M e) from mulVec_single_one E e]
    have key : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        A b e = Pi.single b 1 ⬝ᵥ A *ᵥ Pi.single e 1 := fun A ↦ by simp
    rw [key (Eᵀ * _ * E), dotProduct_restrict, dotProduct_add_square_mulVec, one_mulVec]
  have hEax : ∀ u, F.lift s.1 (E *ᵥ u) ax = frameMap M u p := fun u ↦ by
    rw [hEu, hT', hcoord]
  have hG' : axisRestriction (fun x ↦ G (x, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) p =
      fun X ↦ F.profileAt (StraightFrame.moveTime w s.1) X s.1 :=
    funext hG
  rw [hG'] at hc
  refine h.isPairClass_of_squareProduct hi (StraightFrame.moveTime w s.1) hrlift haxis hspan hslope
    (ν := fun q ↦ ((ρ.label ⟨(o s, s), ho s⟩).1.1.2.1 q ᵥ* slopeLift ax cs) ᵥ*
      LinearMap.toMatrix' (F.lift s.1).toLinearMap)
    (fun b x hx hP ↦ ?_) hE hEP (hμ.third Y) hc (fun u u' ↦ ?_) (fun u ↦ ?_) ?_ (hbd Y hY)
  · rw [lifted_covector_dotProduct, hcov _ b _ hP (by rw [h.read_lift, hx]), h.read_lift]
  · show (axisJet _ p Y _ M _ c).1 u u' = _
    rw [axisJet_hessian, hG', hEax, hEax, (hd _ _ _).2, hEu, hEu]
    simp only [T', ContinuousLinearMap.comp_apply]
    ring
  · show (axisJet _ p Y _ M _ c).2.1 u u u = _
    rw [axisJet_cubic, hG', hEax]
  · refine Prod.ext (funext fun q ↦ funext fun b ↦ ?_) (funext fun b ↦ funext fun q ↦ ?_)
    · show z.1.1.2.1 q ⬝ᵥ coordVector (velocityFrame φY M b) = _ ⬝ᵥ Eᵀ b
      rw [coordVector_velocityFrame, hV]
      refine (hread q (T (M b)) (hPT _)).trans ?_
      exact (congrArg _ (congrArg _ (hT' (M b)).symm)).trans
        (lifted_covector_dotProduct _ (slopeLift ax cs) (F.lift s.1) (Eᵀ b)).symm
    · show Real.exp (z.1.1.2.2.2 q.castSucc / 2) * coordVector (velocityFrame φY M b) q.castSucc =
        Real.exp (θ q.castSucc / 2) * F.lift s.1 (T' (M b)) q
      rw [coordVector_velocityFrame, hV, hwz, hwt, hT']
      simp [horizontalIncl, lastUnit, Fin.castSucc_ne_last]

end TangleGeneral.Higher

end
