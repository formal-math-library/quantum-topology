import Canon.TangleGeneral.Higher.Proofs.Birth.AxisValueReadings
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.CubeFormHeight
import Canon.TangleGeneral.Higher.Proofs.Members.Frame

/-!
# The data along the axes of graphs with any values

On the graph of a straight frame whose values follow the shears at a share the mark at a point of
the axis reads the velocities as the value at the source point reads the lifts of the plane along
the slope which the share puts between that of the source plane and that of the profile.  So for
velocities along these lifts with the axis of the frame, whatever the value at the source, the data
along the axis are in the class when those of this value with a height whose form is that of the
time over a positive factor are, at the second derivatives of the profile over the factor.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.exists_hasMemberAxisData_sharedGraph_of_reference`: **the
  data along the axes.**
-/

open Matrix Set Function HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {p : Fin (n + 1)} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {kk kk' : Fin (k + (n + 1)) → ℕ} {j : ℕ}
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {w : Fin (l + 1) → ℝ} {J : ∀ a, IntSimplex (kk a) l}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk' l}

/-- **The data along the axis of a graph with values at a share**, from those of the value at the
source point on velocities over the plane along the slopes between that of the source plane and
those of the profile. -/
theorem IsStraightFrame.exists_hasMemberAxisData_sharedGraph_of_reference
    (h : IsStraightFrame R F) (hp : (p : ℕ) = i) (hn : 0 < n) (hax : (ax : ℕ) + 1 = k + n)
    (a₀ : ι) {s : ExtSimplex l}
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax w) J)
    (share : C(ExtSimplex l, unitInterval))
    (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex l, IsSourcePlane (F.plane u.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o u, u), ho u⟩)))
    {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    {T₀ : Coord (n + 1) →L[ℝ] (Fin (k + n) → ℝ)} (hinj : Injective T₀)
    (hplane : ∀ x, F.plane s.1 (T₀ x) = T₀ x) (hTp : ∀ x, T₀ x ax = x p)
    (hTe : ∃ r : ℝ, T₀ (Pi.single p 1) = r • F.lift s.1
      (straightPathAxis (F.rows s.1) (F.axis s.1) (pieceClock 1 (StraightFrame.moveTime w s.1))))
    {V : ℝ → Coord (n + 1) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hV : ∀ c x, V c x = slopeLift ax c *ᵥ T₀ x)
    {A : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ} {m : ℝ} (hm : 0 < m)
    (hA : ∀ x y, m * (A x y + A y x) = F.read s.1 (T₀ x) ⬝ᵥ
      F.formAt (StraightFrame.moveTime w s.1) s.1 *ᵥ F.read s.1 (T₀ y))
    (hbd : ∀ Y, (F.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily J →
      ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ F.profileAt (StraightFrame.moveTime w s.1) X s.1) Y),
        HasAxisValueAt p (IsPairClass g j) (ρ.label ⟨(o s, s), ho s⟩).1.1.2
          (V (a + (share s : ℝ) *
            (deriv (fun X ↦ F.profileAt (StraightFrame.moveTime w s.1) X s.1) Y - a)))
          (cubeFormHeight p A) 0 (c / m)) :
    ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (planeGraphLabelled h.isPlaneField h.contDiff_centre
          (h.contDiff_timedHeight ax w) hJ (markTwistAction k n) share ρ (sectionPoints _ o ho)
          fun q ↦ hU q.1.2).M s) dom φ G sh ∧
      HasMemberAxisData p (IsPairClass g j)
        (simplexMembers (planeGraphLabelled h.isPlaneField h.contDiff_centre
          (h.contDiff_timedHeight ax w) hJ (markTwistAction k n) share ρ (sectionPoints _ o ho)
          fun q ↦ hU q.1.2) s) dom φ G := by
  set τ := StraightFrame.moveTime w s.1
  obtain ⟨dom, φ, G, sh, T, hchart, hφ, hG, hT, hcoord, hd⟩ :=
    h.exists_chart_straightData hp hn hax a₀ hR w J
  refine ⟨dom, φ, G, sh, hchart, fun Y _ z hz M hM c hc ↦ ?_⟩
  rw [hφ] at hz
  have hne : F.lift s.1 (straightPathAxis (F.rows s.1) (F.axis s.1) (pieceClock 1 τ)) ax ≠ 0 := by
    rw [← hR (Fin.last i) ax (by simp; omega) (by simp; omega)]
    exact ((h.straightPath_mem _ s.1).1 a₀).2.1.ne'
  obtain ⟨hY, hwt, hdot, hcov⟩ := h.readings_label_planeGraphLabelled hne hJ share o ho hU hsrc hz
  obtain ⟨S, hS⟩ : ∃ S : Coord (n + 1) →L[ℝ] Coord (n + 1), ∀ x, T₀ (S x) = T x := by
    have hrange : LinearMap.range T₀.toLinearMap = LinearMap.range (F.plane s.1).toLinearMap :=
      Submodule.eq_of_le_of_finrank_eq
        (by rintro _ ⟨x, rfl⟩; exact ⟨_, hplane x⟩)
        (by rw [LinearMap.finrank_range_of_inj hinj, h.isPlaneField.finrank_range s,
          Module.finrank_fin_fun])
    refine ⟨(leftInverse T₀).comp T, fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ : T x ∈ LinearMap.range T₀.toLinearMap := hrange ▸ ⟨T x, (hT _).2 ⟨x, rfl⟩⟩
    show T₀ (leftInverse T₀ (T x)) = T x
    rw [← hy]
    exact congrArg T₀ (leftInverse_apply hinj y)
  have hSp : ∀ x, S x p = x p := fun x ↦ by rw [← hTp (S x), hS x, hcoord]
  have hVS : ∀ c u, V c (S u) = slopeLift ax c *ᵥ T u := fun c u ↦
    (hV c (S u)).trans (congrArg (slopeLift ax c *ᵥ ·) (hS u))
  have hA₀ : A (Pi.single p 1) (Pi.single p 1) = 0 := by
    obtain ⟨r, hr⟩ := hTe
    have e := hA (Pi.single p 1) (Pi.single p 1)
    rw [hr, map_smul, h.read_lift, mulVec_smul, (h.straightPath_mem τ s.1).2.1.kernel, smul_zero,
      dotProduct_zero, mul_eq_zero] at e
    linarith [e.resolve_left hm.ne']
  obtain ⟨x₀, hμ⟩ := h.exists_isInflectedProfile τ s.1
  have hG' : axisRestriction (fun x ↦ G (x, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) p =
      fun X ↦ F.profileAt τ X s.1 := funext hG
  rw [hG'] at hc
  have hd₂ : deriv (deriv fun t : ℝ ↦ t ^ 3) 0 = 0 := by
    have e : deriv (fun t : ℝ ↦ t ^ 3) = fun t ↦ 3 * t ^ 2 := funext fun t ↦ by simp
    rw [e]
    simp
  refine (hbd Y hY c hc).of_readings S hSp hwt (fun u v ↦ ?_) (fun b u ↦ ?_) (fun u ↦ ?_) hm
    (fun u v ↦ ?_) (fun b hb ↦ ?_) M hM
  · rw [(hd Y u 0).1, (hd Y v 0).1]
    exact (hdot _ _ ((hT _).2 ⟨u, rfl⟩) ((hT _).2 ⟨v, rfl⟩)).trans
      (congrArg₂ (weightedDot _) (hVS _ u).symm (hVS _ v).symm)
  · rw [(hd Y u 0).1]
    exact (hcov b _ ((hT _).2 ⟨u, rfl⟩)).trans (congrArg (_ ⬝ᵥ ·) (hVS _ u).symm)
  · rw [(hd Y u 0).1]
    refine Eq.trans ?_ (congrArg (horizontal k n) (hVS _ u)).symm
    rw [slopeLift_mulVec, map_add, map_add, map_smul, map_smul, horizontal_horizontalIncl,
      horizontal_lastUnit, smul_zero, smul_zero]
  · rw [(hd Y u v).2, hG', axisRestriction_cubeFormHeight hA₀, fderiv_fderiv_cubeFormHeight, hd₂,
      sub_zero, mul_add, hA, hS u, hS v]
    field_simp
    ring
  · rw [axisRestriction_cubeFormHeight hA₀, iteratedDeriv_three_cube] at hb
    rw [hG']
    exact mul_pos (pos_of_mul_pos_left hb (by norm_num)) (hμ.third Y)

end TangleGeneral.Higher

end
