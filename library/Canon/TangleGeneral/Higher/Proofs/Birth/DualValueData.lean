import Canon.TangleGeneral.Higher.Proofs.Birth.DualAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.DualReadings
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.DualWalls

/-!
# The data along the axes of dual moves with moving values

For a source of labels whose values move with the framings, the covectors of the marks at the
source points on the lifts of the planes are continuous in the parameter and the time and natural.
With them the graphs of a dual move have their data along the axes in the class, where the marks
are unweighted and the factors allow the second derivatives of the profiles.

## Main definitions

* `TangleGeneral.Higher.DualEnds.sourceCovectors`: the covectors at parameters and times.

## Main results

* `TangleGeneral.Higher.IsDualEnds.continuous_sourceCovectors`: they are continuous.
* `TangleGeneral.Higher.DualEnds.sourceCovectors_spatial`: natural.
* `TangleGeneral.Higher.IsDualEnds.exists_hasMemberAxisData_valueMap`: **the data along the axes.**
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

variable {k n i l : ℕ}

/-- The point over a parameter with a time as new coordinate varies continuously. -/
theorem continuous_stretchPoint :
    Continuous fun q : (Fin (l + 1) → ℝ) × ℝ ↦ stretchPoint q.1 q.2 := by
  refine continuous_pi fun a ↦ ?_
  induction a using Fin.lastCases with
  | last => simpa [stretchPoint] using continuous_snd
  | cast a =>
    simp only [stretchPoint, Fin.snoc_castSucc]
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [Function.update_self]
      exact ((continuous_apply _).comp continuous_fst).sub continuous_snd
    · simpa [ha] using (continuous_apply a).comp' continuous_fst

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {kk kk' : Fin (k + (n + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk' l}
  {o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
  {ι : Type} [Fintype ι]

/-- **The covectors of the moving values** at a parameter and a time, on the lifts along given
slopes. -/
def DualEnds.sourceCovectors (D : DualEnds k n i l)
    (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (a₀ : ι) (ax : Fin (k + n))
    (ho : ∀ s, o s ∈ fibre ρ.M s) (m₁ : C(ExtSimplex l, Mark k n)) (a : ExtSimplex l → ℝ)
    (u : ExtSimplex l) (t : ℝ) : Fin (n + 1) → Fin (k + n) → ℝ :=
  D.liftCovectors R₀ a₀ (fun _ ↦ t) ax (a u) (sourcePlanes ho u) u.1
    (ρ.label ⟨(o u, u), ho u⟩).1.1.2 (m₁ u)

variable {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} {D : DualEnds k n i l}
  {ax : Fin (k + n)} (ho : ∀ s, o s ∈ fibre ρ.M s) (m₁ : C(ExtSimplex l, Mark k n))

/-- **They are continuous.** -/
theorem IsDualEnds.continuous_sourceCovectors (h : IsDualEnds R₀ a₀ D)
    (hv : ∀ s, (sourcePlanes ho s).1 (verticalVector k n) ≠ 0) {a : ExtSimplex l → ℝ}
    (ha : Continuous a) :
    Continuous fun q : ExtSimplex l × ℝ ↦ D.sourceCovectors R₀ a₀ ax ho m₁ a q.1 q.2 := by
  have hc := h.stretch.continuous_liftCovectors (ax := ax) (contDiff_apply ℝ ℝ (Fin.last (l + 1)))
    (Qs := fun q : ExtSimplex l × ℝ ↦ sourcePlanes ho q.1)
    (us := fun q ↦ stretchPoint q.1.1 q.2)
    (v₀ := fun q ↦ (ρ.label ⟨(o q.1, q.1), ho q.1⟩).1.1.2) (v₁ := fun q ↦ m₁ q.1)
    (as := fun q ↦ a q.1) ((sourcePlanes ho).continuous.comp continuous_fst)
    (continuous_stretchPoint.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp
      (ρ.label.continuous.comp (((o.continuous.comp continuous_fst).prodMk
        continuous_fst).subtype_mk _)))))
    (m₁.continuous.comp continuous_fst) (ha.comp continuous_fst) fun q ↦ hv q.1
  refine hc.congr fun q ↦ DualEnds.liftCovectors_congr D.stretch ?_ ?_
  · show D.fixed (ExtSimplex.pushforward (stretchVertex l) (stretchPoint q.1.1 q.2)) = _
    rw [pushforward_stretchPoint]
  · simp [stretchPoint]

/-- **They are natural.** -/
theorem DualEnds.sourceCovectors_spatial {m : ℕ} (φ : Fin (m + 1) → Fin (l + 1))
    {D' : DualEnds k n i m}
    {o' : C(ExtSimplex m, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    (ho' : ∀ s, o' s ∈ fibre (ρ.spatial φ).M s) {m₁' : C(ExtSimplex m, Mark k n)}
    {a : ExtSimplex l → ℝ} {a' : ExtSimplex m → ℝ}
    (hoo : ∀ s, o' s = o (ExtSimplex.map φ s))
    (hD : ∀ s : ExtSimplex m, D'.fixed s.1 = D.fixed (ExtSimplex.map φ s).1)
    (hm : ∀ s, m₁' s = m₁ (ExtSimplex.map φ s)) (ha : ∀ s, a' s = a (ExtSimplex.map φ s))
    (s : ExtSimplex m) :
    D'.sourceCovectors R₀ a₀ ax ho' m₁' a' s =
      D.sourceCovectors R₀ a₀ ax ho m₁ a (ExtSimplex.map φ s) := by
  funext t
  have hq : (ρ.spatial φ).label ⟨(o' s, s), ho' s⟩ =
      ρ.label ⟨(o (ExtSimplex.map φ s), ExtSimplex.map φ s), ho _⟩ :=
    congrArg ρ.label (Subtype.ext (Prod.ext (hoo s) rfl))
  have hQ : sourcePlanes ho' s = sourcePlanes ho (ExtSimplex.map φ s) :=
    congrArg (pathStart (markProj π (Mark k n))) hq
  have key : ∀ μ μ' : Mark k n, μ = μ' →
      D'.liftCovectors R₀ a₀ (fun _ ↦ t) ax (a' s) (sourcePlanes ho' s) s.1 μ (m₁' s) =
        D.liftCovectors R₀ a₀ (fun _ ↦ t) ax (a (ExtSimplex.map φ s))
          (sourcePlanes ho (ExtSimplex.map φ s)) (ExtSimplex.map φ s).1 μ'
          (m₁ (ExtSimplex.map φ s)) := fun μ μ' e ↦ by
    rw [e, hQ, hm, ha]
    exact DualEnds.liftCovectors_congr D' (hD s) rfl
  exact key _ _ (congrArg (fun z ↦ z.1.1.2) hq)

/-- **The data along the axes of the graphs with moving values**, where the marks at both ends are
unweighted: the second derivatives at the points of the axis in the box are within a bound up to
which they are allowed over the factor at the start while the rows run and with both models
afterwards. -/
theorem IsDualEnds.exists_hasMemberAxisData_valueMap (h : IsDualEnds R₀ a₀ D) {p : Fin (n + 1)}
    (hp : (p : ℕ) = i) (hn : 0 < n) (hax : (ax : ℕ) + 1 = k + n)
    {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (hv : ∀ s, (sourcePlanes ho s).1 (verticalVector k n) ≠ 0) {w : Fin (l + 1) → ℝ}
    {J : ∀ a, IntSimplex (kk a) l} {s : ExtSimplex l}
    (hslope : ∀ a y b, D.plane s.1 y = y → (R₀ a *ᵥ y) b =
      (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ y) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ) (rowDir b))
    (hJ : IsPlanePlaced (D.timedFrame R₀ a₀ w).centre (D.timedFrame R₀ a₀ w).plane
      ((D.timedFrame R₀ a₀ w).timedHeight ax fun _ ↦ 0) J)
    (hU : ∀ u : ExtSimplex l, IsSourcePlane (D.plane u.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o u, u), ho u⟩)))
    {a : ExtSimplex l → ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, D.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax (a s) *ᵥ x) = v)
    (hwt₀ : (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = 0) (hwt₁ : (m₁ s).2.2 = 0) {C : ℝ}
    (hbd : ∀ Y, ((D.timedFrame R₀ a₀ w).axisPoint ax 0 Y s.1, s) ∈ boxFamily J →
      |deriv (deriv fun X ↦ (D.timedFrame R₀ a₀ w).profile (X, s.1)) Y| ≤ C)
    (hlow : DualEnds.formClock (StraightFrame.moveTime w) s.1 = 0 → ∀ c, |c| ≤ C →
      (s, c / D.startFactor s.1) ∈ (D.unitFactor.timedFrame R₀ a₀ w).boundSet ax g
        (fun u ↦ D.sourceCovectors R₀ a₀ ax ho m₁ a u (StraightFrame.moveTime w u.1))
        fun _ ↦ 0)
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
        (memberOverPoint (dualGraph h (markTwistAction k n) hJ
          (changeValues (D.valueMap h ho hv m₁ w) ρ) o ho hU).M s) dom φ G sh ∧
      HasMemberAxisData p (IsPairClass g i)
        (simplexMembers (dualGraph h (markTwistAction k n) hJ
          (changeValues (D.valueMap h ho hv m₁ w) ρ) o ho hU) s) dom φ G := by
  set τ := StraightFrame.moveTime w
  have hτ : ContDiff ℝ ∞ τ := DualEnds.contDiff_moveTime w
  set v₀ := (ρ.label ⟨(o s, s), ho s⟩).1.1.2
  have hi : i ≤ n := by omega
  have hℓ : D.sourceCovectors R₀ a₀ ax ho m₁ a s (τ s.1) =
      D.liftCovectors R₀ a₀ τ ax (a s) (sourcePlanes ho s) s.1 v₀ (m₁ s) :=
    DualEnds.liftCovectors_congr D rfl rfl
  have hlab : ((changeValues (D.valueMap h ho hv m₁ w) ρ).label ⟨(o s, s), ho s⟩).1.1.2 =
      D.valueAt R₀ a₀ τ (sourcePlanes ho s) s.1 v₀ (m₁ s) := rfl
  let ρ' := changeValues (D.valueMap h ho hv m₁ w) ρ
  have hsrc' : ∀ v, (pathStart (markProj π (Mark k n)) (ρ'.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, D.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax (a s) *ᵥ x) = v := hsrc
  refine h.exists_hasMemberAxisData_dualGraph (ρ := ρ')
    (ℓ := fun u ↦ D.sourceCovectors R₀ a₀ ax ho m₁ a u (τ u.1)) hp hn hax hR₀ hslope hJ o ho hU
    (a := a s) hsrc' (fun x x' hx hx' ↦ ?_) (fun b x _ ↦ ?_) ?_ (fun b ↦ ?_) hbd hlow hend
  · simp only [ρ', hlab]
    exact h.weightedDot_valueAt_slopeLift hτ (hv s) hsrc hx hx'
  · simp only [ρ', hlab, hℓ]
    exact h.dotProduct_valueAt_slopeLift hτ s.1 b x
  · simp only [ρ', hlab]
    exact D.weights_valueAt_eq_zero s.1 hwt₀ hwt₁
  · simp only [hℓ]
    exact h.rowProjection_liftCovectors hτ hi hsrc b

end TangleGeneral.Higher
