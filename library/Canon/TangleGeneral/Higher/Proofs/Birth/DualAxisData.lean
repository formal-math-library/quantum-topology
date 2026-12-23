import Canon.TangleGeneral.Higher.Proofs.Birth.DualBound
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightAxisBound

/-!
# The data along the axes of the graphs of dual moves

While the rows run, the second derivatives of the profile are allowed over the factor at the start.
Once they have reached the rows of the reference slope, the row of the axis lies in their span and
the forms are between the multiples of the models at both scales, so second derivatives are allowed
with which the slopes allow these two.  So at all times the data along the axes of the graphs are in
the class, for source marks which read the velocities by the coordinates of the clock.

## Main results

* `TangleGeneral.Higher.IsDualEnds.mem_boundSet_endWeight`: **the second clock.**
* `TangleGeneral.Higher.IsDualEnds.exists_hasMemberAxisData_dualGraph`: **the data along the
  axes.**
-/

open Matrix Set HigherBord HigherTangle
open CobordismGeneral.Generation (rowDir)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {ι : Type} [Fintype ι]
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} {D : DualEnds k n i l}
  {ax : Fin (k + n)} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {ℓ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ} {s : ExtSimplex l}

omit [Fintype ι] in
/-- **Once the rows are those of the reference slope its rows lie in their span.** -/
theorem DualEnds.rowProjection_readSlopes [Fintype ι] (h : IsDualEnds R₀ a₀ D)
    {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ) {u : Fin (l + 1) → ℝ}
    (hc : DualEnds.rowClock τ u = 1) (b : Fin (i + 1)) :
    rowProjection ((D.fieldsAt τ R₀ a₀).readRows u) *ᵥ
        (D.fieldsAt τ R₀ a₀).readSlopes R₀ u a₀ b =
      (D.fieldsAt τ R₀ a₀).readSlopes R₀ u a₀ b := by
  set F := D.fieldsAt τ R₀ a₀
  have hu : IsUnit (R₀ a₀ * D.endFraming u).det := isUnit_det_mul_framing (h.pairing_end u a₀)
  have e : (R₀ a₀ * D.endFraming u) * F.readRows u = F.readSlopes R₀ u a₀ := by
    show _ * (rowsPath _ _ _ _ (DualEnds.rowClock τ u) * _) = _
    rw [hc, rowsPath_one, dualRows, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hu, Matrix.one_mul]
    rfl
  have hb : F.readSlopes R₀ u a₀ b = (F.readRows u)ᵀ *ᵥ (R₀ a₀ * D.endFraming u) b := by
    rw [← e, mulVec_transpose]
    rfl
  rw [hb, rowProjection_mulVec_transpose ((h.isDualFields_fieldsAt τ hτ).isUnit_det u)]

/-- **On the second clock**: with the factor at the start as weight, the second derivatives with
which the slopes allow the models at both scales are allowed. -/
theorem IsDualEnds.mem_boundSet_endWeight (h : IsDualEnds R₀ a₀ D) (hn : 0 < n) (hi : i ≤ n)
    (hax : (ax : ℕ) + 1 = k + n)
    (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (hslope : ∀ a y b, D.plane s.1 y = y → (R₀ a *ᵥ y) b =
      (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ y) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ) (rowDir b))
    {w : Fin (l + 1) → ℝ} (hc1 : DualEnds.rowClock (StraightFrame.moveTime w) s.1 = 1)
    (hrows : ∀ b : Fin (i + 1), rowProjection ((D.timedFrame R₀ a₀ w).rows s.1) *ᵥ
      ℓ s (b.castLE (Nat.succ_le_succ hi)) = (D.timedFrame R₀ a₀ w).rows s.1 b) {c : ℝ}
    (hend : c < 0 → ∀ b,
      let F := D.fieldsAt (StraightFrame.moveTime w) R₀ a₀
      let r := F.readSlopes R₀ s.1 a₀ (Fin.last i)
      let v := dualRow (F.readRows s.1) (Fin.last i)
      IsSlopeForm (F.readSlopes R₀ s.1 b) (F.readRows s.1)
          (D.startFactor s.1 • birthModelForm (F.scale s.1) (F.readRows s.1) v +
            c • vecMulVec r r) ∧
        IsSlopeForm (F.readSlopes R₀ s.1 b) (F.readRows s.1)
          (D.endFactor s.1 • birthModelForm (D.endScale s.1) (F.readRows s.1) v +
            c • vecMulVec r r)) :
    (s, c) ∈ ({ D.timedFrame R₀ a₀ w with weight := fun _ ↦ D.startFactor s.1 } :
      StraightFrame k n i l).boundSet ax g ℓ fun _ ↦ 0 := by
  set τ := StraightFrame.moveTime w
  set F := D.fieldsAt τ R₀ a₀
  have h₁ := h.isStraightFrame_timedFrame w
  have h₂ : IsStraightFrame (F.readSlopes R₀)
      ({ D.timedFrame R₀ a₀ w with weight := fun _ ↦ D.startFactor s.1 } :
        StraightFrame k n i l) :=
    { h₁ with
      contDiff_weight := contDiff_const
      weight_pos := fun _ ↦ h.startFactor_pos _ }
  refine h₂.mem_boundSet_of_isSlopeForm hi a₀ (fun x ↦ ?_) rfl
    (DualEnds.rowProjection_readSlopes h (DualEnds.contDiff_moveTime w) hc1 _) hrows
    (fun b x e hx ↦ ?_) fun hneg b ↦ ?_
  · rw [DualFields.readSlopes, ← mulVec_mulVec]
    exact (hR₀ (Fin.last i) ax (by simp; omega) (by simp; omega) _).symm
  · rw [DualFields.readSlopes, ← mulVec_mulVec]
    refine (hslope b _ e hx).trans ?_
    simp
  · obtain ⟨hs, he⟩ := hend hneg b
    refine ⟨?_, hs⟩
    have hcomb := convex_setOf_isSlopeForm (F.readSlopes R₀ s.1 b) (F.readRows s.1) hs he
      (sub_nonneg.2 (pieceClock_mem 1 (τ s.1)).2) (pieceClock_mem 1 (τ s.1)).1
      (sub_add_cancel 1 _)
    set r := F.readSlopes R₀ s.1 a₀ (Fin.last i)
    set v := dualRow (F.readRows s.1) (Fin.last i)
    show IsSlopeForm (F.readSlopes R₀ s.1 b) (F.readRows s.1)
      ((1 - pieceClock 1 (τ s.1)) • (D.startFactor s.1 • birthModelForm (F.scale s.1)
          (F.readRows s.1) v) + pieceClock 1 (τ s.1) • (D.endFactor s.1 •
          birthModelForm (D.endScale s.1) (F.readRows s.1) v) + c • vecMulVec r r)
    refine Eq.mp (congrArg (IsSlopeForm _ _) ?_) hcomb
    module

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {kk kk' : Fin (k + (n + 1)) → ℕ} {w : Fin (l + 1) → ℝ} {J : ∀ a, IntSimplex (kk a) l}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk' l}

/-- **The data along the axes of the graphs of a dual move**, for unweighted coordinates: the
second derivatives at the points of the axis in the box stay within a bound, up to which they are
allowed over the factor at the start while the rows run and the slopes allow both models with them
afterwards. -/
theorem IsDualEnds.exists_hasMemberAxisData_dualGraph (h : IsDualEnds R₀ a₀ D) {p : Fin (n + 1)}
    (hp : (p : ℕ) = i) (hn : 0 < n) (hax : (ax : ℕ) + 1 = k + n)
    (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (hslope : ∀ a y b, D.plane s.1 y = y → (R₀ a *ᵥ y) b =
      (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ y) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ) (rowDir b))
    (hJ : IsPlanePlaced (D.timedFrame R₀ a₀ w).centre (D.timedFrame R₀ a₀ w).plane
      ((D.timedFrame R₀ a₀ w).timedHeight ax fun _ ↦ 0) J)
    (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex l, IsSourcePlane (D.plane u.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o u, u), ho u⟩)))
    {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, D.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax a *ᵥ x) = v)
    (hprod : ∀ x x', D.plane s.1 x = x → D.plane s.1 x' = x' →
      weightedDot (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.1 (slopeLift ax a *ᵥ x)
        (slopeLift ax a *ᵥ x') =
          (D.timedFrame R₀ a₀ w).read s.1 x ⬝ᵥ (D.timedFrame R₀ a₀ w).read s.1 x')
    (hcov : ∀ b x, D.plane s.1 x = x →
      (ρ.label ⟨(o s, s), ho s⟩).1.1.2.1 b ⬝ᵥ (slopeLift ax a *ᵥ x) =
        ℓ s b ⬝ᵥ (D.timedFrame R₀ a₀ w).read s.1 x)
    (hwt : (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = 0)
    (hrows : ∀ b : Fin (i + 1), rowProjection ((D.timedFrame R₀ a₀ w).rows s.1) *ᵥ
      ℓ s (b.castLE (Nat.succ_le_succ (show i ≤ n by omega))) =
        (D.timedFrame R₀ a₀ w).rows s.1 b)
    {C : ℝ}
    (hbd : ∀ Y, ((D.timedFrame R₀ a₀ w).axisPoint ax 0 Y s.1, s) ∈ boxFamily J →
      |deriv (deriv fun X ↦ (D.timedFrame R₀ a₀ w).profile (X, s.1)) Y| ≤ C)
    (hlow : DualEnds.formClock (StraightFrame.moveTime w) s.1 = 0 → ∀ c, |c| ≤ C →
      (s, c / D.startFactor s.1) ∈ (D.unitFactor.timedFrame R₀ a₀ w).boundSet ax g ℓ fun _ ↦ 0)
    (hend : DualEnds.rowClock (StraightFrame.moveTime w) s.1 = 1 → ∀ c, |c| ≤ C → c < 0 → ∀ b,
      let F := D.fieldsAt (StraightFrame.moveTime w) R₀ a₀
      let r := F.readSlopes R₀ s.1 a₀ (Fin.last i)
      let v := dualRow (F.readRows s.1) (Fin.last i)
      IsSlopeForm (F.readSlopes R₀ s.1 b) (F.readRows s.1)
          (D.startFactor s.1 • birthModelForm (F.scale s.1) (F.readRows s.1) v +
            c • vecMulVec r r) ∧
        IsSlopeForm (F.readSlopes R₀ s.1 b) (F.readRows s.1)
          (D.endFactor s.1 • birthModelForm (D.endScale s.1) (F.readRows s.1) v +
            c • vecMulVec r r)) :
    ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (dualGraph h (markTwistAction k n) hJ ρ o ho hU).M s) dom φ G sh ∧
      HasMemberAxisData p (IsPairClass g i)
        (simplexMembers (dualGraph h (markTwistAction k n) hJ ρ o ho hU) s) dom φ G := by
  have h₁ := h.isStraightFrame_timedFrame w
  have hi : i ≤ n := by omega
  have hR : ∀ (b : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + b →
      (r : ℕ) = k + n + b - (i + 1) → ∀ x,
      ((D.fieldsAt (StraightFrame.moveTime w) R₀ a₀).readSlopes R₀ s.1 a₀ *ᵥ x) b =
        (D.timedFrame R₀ a₀ w).lift s.1 x r := fun b r hb hr x ↦ by
    rw [DualFields.readSlopes, ← mulVec_mulVec]
    exact hR₀ b r hb hr _
  have hτ0 : StraightFrame.moveTime (fun _ ↦ (0 : ℝ)) s.1 = 0 := by
    simp [StraightFrame.moveTime, acrossScale_zero]
  have hform0 : ∀ F' : StraightFrame k n i l,
      F'.formAt (StraightFrame.moveTime (fun _ ↦ (0 : ℝ)) s.1) s.1 = F'.form s.1 := fun F' ↦ by
    simp [hτ0, StraightFrame.formAt, pieceClock_zero, straightPathForm]
  have hbd' : ∀ Y, ((D.timedFrame R₀ a₀ w).axisPoint ax
      (StraightFrame.moveTime (fun _ ↦ (0 : ℝ)) s.1) Y s.1, s) ∈ boxFamily J →
      ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ (D.timedFrame R₀ a₀ w).profileAt
        (StraightFrame.moveTime (fun _ ↦ (0 : ℝ)) s.1) X s.1) Y), |c| ≤ C := fun Y hY c hc ↦ by
    have hprof : ∀ Y, (D.timedFrame R₀ a₀ w).profileAt 0 Y s.1 =
        (D.timedFrame R₀ a₀ w).profile (Y, s.1) := fun Y ↦ by
      simp [StraightFrame.profileAt, pieceClock_zero]
    rw [hτ0] at hY hc
    simp only [hprof] at hc
    exact le_trans (by simpa using abs_sub_left_of_mem_uIcc hc) (hbd Y hY)
  by_cases hσ : DualEnds.formClock (StraightFrame.moveTime w) s.1 = 0
  · refine (h.unitFactor.isStraightFrame_timedFrame w).exists_hasMemberAxisData_frameGraph h₁ hp
      hn hax a₀ (g := g) (ℓ := ℓ) (t := fun _ ↦ 0) hR (h.startFactor_pos s.1) rfl rfl rfl ?_
      hJ o ho hU hsrc hprod hcov hwt fun Y hY c hc ↦ hlow hσ c (hbd' Y hY c hc)
    rw [hform0, hform0]
    show (1 - DualEnds.formClock _ s.1) • _ + DualEnds.formClock _ s.1 • _ =
      D.startFactor s.1 • ((1 - DualEnds.formClock _ s.1) • _ + DualEnds.formClock _ s.1 • _)
    rw [hσ, sub_zero, one_smul, one_smul, zero_smul, zero_smul, add_zero, add_zero,
      show (D.unitFactor.fieldsAt (StraightFrame.moveTime w) R₀ a₀).factor s.1 = 1 from rfl,
      one_smul]
    rfl
  · have hc1 : DualEnds.rowClock (StraightFrame.moveTime w) s.1 = 1 :=
      (pieceClock_succ 0 (StraightFrame.moveTime w s.1)).resolve_left hσ
    refine IsStraightFrame.exists_hasMemberAxisData_frameGraph
      (F := { D.timedFrame R₀ a₀ w with weight := fun _ ↦ D.startFactor s.1 })
      { h₁ with contDiff_weight := contDiff_const, weight_pos := fun _ ↦ h.startFactor_pos _ }
      h₁ hp hn hax a₀ (g := g) (ℓ := ℓ) (t := fun _ ↦ 0) hR one_pos rfl rfl rfl ?_ hJ o ho hU hsrc
      hprod hcov hwt fun Y hY c hc ↦ ?_
    · rw [hform0, hform0, one_smul]
    · rw [div_one]
      exact h.mem_boundSet_endWeight hn hi hax hR₀ hslope hc1 hrows
        (hend hc1 c (hbd' Y hY c hc))

end TangleGeneral.Higher
