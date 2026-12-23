import Canon.TangleGeneral.Higher.Proofs.Birth.DualBound
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.RestartWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StillAxisKeep

/-!
# Restarted frames keep the part at the births

A frame restarted at the start of a move of framings has a still axis and profile, and neither
reads the factor there.  So its graphs at all times and for all factors are in the new middle of
the part at the births together with its graph at the time zero for one factor, whatever the values,
as soon as the second derivatives along the axis in the box, over the forms, are allowed.  The
slopes read the rows as long as the projection keeps the reference one.

## Main results

* `TangleGeneral.Higher.DualEnds.formAt_restartFrame`: the forms are multiples.
* `TangleGeneral.Higher.DualFields.axisPoint_restartFrame`: the axis is still.
* `TangleGeneral.Higher.IsDualEnds.restartGraph_mem`: **the part is kept.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ}

/-- **The forms of the restarted frame are the factor at the start times those with the factors
one**, at every time. -/
theorem DualEnds.formAt_restartFrame {ι : Type*} [Fintype ι] {l : ℕ} (E : DualEnds k n i l)
    (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (a₀ : ι) (σ : (Fin (l + 1) → ℝ) → ℝ)
    (e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ) (τ : ℝ) (u : Fin (l + 1) → ℝ) :
    ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).formAt τ u = E.startFactor u •
      ((E.unitFactor.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).formAt τ u :=
  StraightFrame.formAt_of_smul
    (F := (E.unitFactor.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e)
    (F₁ := (E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e) rfl rfl rfl
    (congrArg (E.startFactor u • ·) (one_smul ℝ _).symm) (mul_one _).symm τ

/-- The profile at the restart is that of the start. -/
theorem DualEnds.profile_restartFrame {ι : Type*} [Fintype ι] {l : ℕ} (E : DualEnds k n i l)
    (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (a₀ : ι) (σ : (Fin (l + 1) → ℝ) → ℝ)
    (e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ) :
    ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).model = E.startProfile := by
  funext z
  simp [DualFields.restartFrame, DualFields.frame, DualEnds.fieldsAt, DualEnds.baseFields,
    DualEnds.formClock, pieceClock_zero]

/-- **The axis and the values along it are still.** -/
theorem DualFields.axisPoint_restartFrame {l : ℕ} (F : DualFields k n i l)
    (σ : (Fin (l + 1) → ℝ) → ℝ) (e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ) (ax : Fin (k + n))
    (τ Y : ℝ) (u : Fin (l + 1) → ℝ) :
    (F.restartFrame σ e).axisPoint ax τ Y u = (F.restartFrame σ e).axisPoint ax 1 Y u := by
  have e₁ : ∀ c : ℝ, straightPathAxis (F.readRows u) (dualRow (F.readRows u) (Fin.last i)) c =
      dualRow (F.readRows u) (Fin.last i) := fun c ↦ by
    rw [straightPathAxis]
    module
  have e₂ : ∀ τ', (F.restartFrame σ e).profileAt τ' Y u = F.profile (Y, u) := fun τ' ↦ by
    simp only [StraightFrame.profileAt, DualFields.restartFrame, DualFields.frame]
    ring
  simp only [StraightFrame.axisPoint, e₂]
  simp only [DualFields.restartFrame, DualFields.frame, e₁]

variable {p : Fin (n + 1)} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  {hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP)}
  {L : SimplexCategoryᵒᵖ} {E : DualEnds k n i L.unop.len}
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}
  {σ : (Fin (L.unop.len + 1) → ℝ) → ℝ} {e : (Fin (L.unop.len + 1) → ℝ) → Fin (i + 1) → ℝ}
  {Q : (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}

/-- **The graphs of restarted frames are in the part with that at the time zero for one factor**,
when the second derivatives along the axis in the box, over the factors of the forms, are allowed
for a frame with the forms. -/
theorem IsDualEnds.restartGraph_mem (hE : IsDualEnds R₀ a₀ E)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 0 < n) (hp : (p : ℕ) = i)
    (hax : (ax : ℕ) + 1 = k + n)
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
    (hle : memberwiseSub (HasBirthFormNear p (IsPairClass g i)) (fun g _ h ↦ h.restrict g) ≤ B)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (hR₀ : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    (hσ : ContDiff ℝ ∞ σ ∧ ∀ u, 0 < σ u) (he : ContDiff ℝ ∞ e ∧ ∀ u b, 0 < e u b)
    (hQ : ∀ u, Q u * Q u = Q u ∧ (Q u)ᵀ * E.startProduct u = E.startProduct u * Q u ∧
      E.startRows u * Q u = E.startRows u)
    (hsmall : ∀ u, σ u ≤ slopeScale
      (fun a ↦ diagonal (e u)⁻¹ * (R₀ a * Q u * orthoBasis (E.startProduct u)))
      (diagonal (e u) * (E.startRows u * orthoBasis (E.startProduct u))))
    (hkeep : ∀ s : ExtSimplex L.unop.len, R₀ a₀ * Q s.1 = R₀ a₀)
    {w : Fin (L.unop.len + 1) → ℝ} {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
    (hJ : IsPlanePlaced ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).centre
      ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).plane
      (((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).timedHeight ax w) J)
    {kk' : Fin (k + (n + 1)) → ℕ}
    {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk'
      L.unop.len}
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex L.unop.len,
      IsSourcePlane (((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).plane u.1) ax
        (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o u, u), ho u⟩)))
    {ρ₀ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun a ↦ (d.unop a).len) L.unop.len}
    {m₀ : (Fin (L.unop.len + 1) → ℝ) → ℝ} (hm₀ : ContDiff ℝ ∞ m₀ ∧ ∀ u, 0 < m₀ u)
    (hρ₀ : ρ₀ ∈ (birthPart π p (IsPairClass g i) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L)
    (hI : ρ₀.toPBordSimplex.I = J)
    (hM : let F := ((E.withStartFactor m₀).fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e
      ρ₀.toPBordSimplex.M = planeGraphSet F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
    {R' : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {H : StraightFrame k n i L.unop.len} (hH : IsStraightFrame R' H)
    (hsame : ∀ s : ExtSimplex L.unop.len,
      let F := (E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e
      F.plane s.1 = H.plane s.1 ∧ F.read s.1 = H.read s.1 ∧ F.lift s.1 = H.lift s.1)
    {m : ExtSimplex L.unop.len → ℝ} (hm : ∀ s, 0 < m s)
    (hform : ∀ s : ExtSimplex L.unop.len,
      ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).formAt (StraightFrame.moveTime w s.1) s.1 =
        m s • H.formAt (StraightFrame.moveTime w s.1) s.1)
    {a : ExtSimplex L.unop.len → ℝ} {ℓ : ExtSimplex L.unop.len → Fin (n + 1) → Fin (k + n) → ℝ}
    {t : ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ}
    (hsrc : ∀ (s : ExtSimplex L.unop.len) v,
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
        ∃ x, H.plane s.1 x = x ∧ euclidVectorL (k + (n + 1)) (slopeLift ax (a s) *ᵥ x) = v)
    (hprod : ∀ (s : ExtSimplex L.unop.len) x x', H.plane s.1 x = x → H.plane s.1 x' = x' →
      weightedDot (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.1 (slopeLift ax (a s) *ᵥ x)
        (slopeLift ax (a s) *ᵥ x') = H.read s.1 x ⬝ᵥ H.read s.1 x')
    (hcov : ∀ (s : ExtSimplex L.unop.len) b x, H.plane s.1 x = x →
      (ρ.label ⟨(o s, s), ho s⟩).1.1.2.1 b ⬝ᵥ (slopeLift ax (a s) *ᵥ x) =
        ℓ s b ⬝ᵥ H.read s.1 x)
    (hwt : ∀ s : ExtSimplex L.unop.len, (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = t s)
    (hbd : ∀ (s : ExtSimplex L.unop.len) Y,
      (((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).axisPoint ax 1 Y s.1, s) ∈ boxFamily J →
      ∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ E.startProfile (X, s.1)) Y),
        (s, c / m s) ∈ H.boundSet ax g ℓ t) :
    frameGraph (hE.isStraightFrame_restart hσ.1 hσ.2 he.1 he.2 hQ hsmall) hJ (markTwistAction k n)
        ρ o ho hU ∈
      (birthPart π p (IsPairClass g i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  set F := (E.fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e
  have hF := hE.isStraightFrame_restart hσ.1 hσ.2 he.1 he.2 hQ hsmall
  have hF₀ := (hE.withStartFactor hm₀.1 hm₀.2).isStraightFrame_restart hσ.1 hσ.2 he.1 he.2 hQ
    hsmall
  have hR : ∀ (s : ExtSimplex L.unop.len) (b : Fin (i + 1)) (r : Fin (k + n)),
      i + 1 ≤ n + b → (r : ℕ) = k + n + b - (i + 1) →
        ∀ x, ((E.fieldsAt (fun _ ↦ 0) R₀ a₀).restrictedSlopes R₀ Q s.1 a₀ *ᵥ x) b =
          F.lift s.1 x r := fun s b r hb hr x ↦ by
    show ((R₀ a₀ * Q s.1 * orthoBasis _) *ᵥ x) b = _
    rw [hkeep s, ← mulVec_mulVec]
    exact hR₀ b r hb hr _
  refine hF₀.mem_birthPart_inf_newPart_of_axis_eq hs hF hπ hn hp hax hBP hle hall a₀ hR hR
    (fun s Y ↦ ?_) hI hM rfl rfl hρ₀ fun s ↦ ?_
  · refine (DualFields.axisPoint_restartFrame _ σ e ax _ Y s.1).trans ?_
    exact (DualFields.axisPoint_restartFrame _ σ e ax _ Y s.1).symm
  obtain ⟨e₁, e₂, e₃⟩ := hsame s
  refine hH.exists_hasMemberAxisData_frameGraph hF hp hn hax a₀
    (fun b r hb hr x ↦ e₃ ▸ hR s b r hb hr x) (hm s) e₁ e₂ e₃ (hform s) hJ o ho hU (hsrc s)
    (hprod s) (hcov s) (hwt s) fun Y hY c hc ↦ ?_
  rw [DualFields.axisPoint_restartFrame] at hY
  refine hbd s Y hY c ?_
  rwa [show (fun X ↦ F.profileAt (StraightFrame.moveTime w s.1) X s.1) =
    fun X ↦ E.startProfile (X, s.1) from funext fun X ↦ ?_] at hc
  rw [← E.profile_restartFrame R₀ a₀ σ e]
  simp only [StraightFrame.profileAt, F, DualFields.restartFrame, DualFields.frame]
  ring

end TangleGeneral.Higher

end
