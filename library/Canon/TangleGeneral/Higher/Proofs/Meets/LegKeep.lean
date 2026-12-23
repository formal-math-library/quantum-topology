import Canon.TangleGeneral.Higher.Proofs.Birth.DualKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.DualInKeep
import Canon.TangleGeneral.Higher.Proofs.Meets.EndFactorKeep
import Canon.TangleGeneral.Higher.Proofs.Meets.LegNumbers

/-!
# The moves to the chosen maps of a meet keep the part

Where the factors at both ends are a weight which the margins of a move of framings to the chosen
maps allow for the bound over the window, its graphs over intervals within the window have their
data along the axes.  So between walls the move stays in the new part at the births, as do walls in
after it.

## Main results

* `TangleGeneral.Higher.exists_hasMemberAxisData_window`: **the data over the window.**
* `TangleGeneral.Higher.dualGraph_mem_window`: **the move stays in the part.**
* `TangleGeneral.Higher.dualGraph_mem_windowIn`: **walls in stay.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {a₀ : ι} (hp : (p : ℕ) ≤ m)
  (ha₀ : g a₀ = 1) {ax : Fin (k + (m + 1))} (hax : (ax : ℕ) + 1 = k + (m + 1))
  {d : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ} {Z : SSet.{0}} {S : SimplexData Z}

section Window

variable (G : InTargets (n := m + 1) S d) {κ : Type} [Fintype κ] {b₀ : κ} {i' : ℕ}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ}
  (T : StraightStarts S d a₀ R) (r : NaturalFunction Z)
  {E : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, Z.obj L → DualEnds k (m + 1) (p : ℕ) L.unop.len}
  (hE : ∀ ⦃L⦄ (x : Z.obj L), IsDualEnds (fun a ↦ slopeMatrix p (g a)) a₀ (E x))
  {ℓ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, Z.obj L →
    ExtSimplex L.unop.len → ℝ → Fin (m + 1 + 1) → Fin (k + (m + 1)) → ℝ}
  (hℓ : ∀ ⦃L⦄ (x : Z.obj L), Continuous fun q : ExtSimplex L.unop.len × ℝ ↦ ℓ x q.1 q.2)
  (hmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : Z.obj L) (s : ExtSimplex L'.unop.len),
    (E (Z.map f x)).fixed s.1 = (E x).fixed (ExtSimplex.map f.unop.toOrderHom s).1 ∧
      ℓ (Z.map f x) s = ℓ x (ExtSimplex.map f.unop.toOrderHom s))
  (hzero : ∀ ⦃L⦄ (x : Z.obj L) s, ∀ τ ∈ Icc (0 : ℝ) 1,
    ((s, τ), (0 : ℝ)) ∈ dualBoundSet (fun a ↦ slopeMatrix p (g a)) a₀ ax g E ℓ x)
  {Y : Type} [TopologicalSpace Y] {π : C(Y, Plane k (m + 1 + 1))}
  {L : SimplexCategoryᵒᵖ} (D : S.Data L)
  {z : (meetFrameSet p g : SSet.{0}).obj L}
  (he : ∀ s, IsMeetEndAt ⟨a₀, ha₀⟩ (E (S.toSimplex D)) z s)
  {ρ : LabelledSimplex (r := 0) (e := k) (n := m + 1 + 1)
    (pathStart (markProj π (Mark k (m + 1)))) (fun a ↦ (d.unop a).len) L.unop.len}
  {o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 1 + 1))))}
  (ho : ∀ s, o s ∈ fibre ρ.M s) (m₁ : C(ExtSimplex L.unop.len, Mark k (m + 1)))
  (hv : ∀ s, (sourcePlanes ho s).1 (verticalVector k (m + 1)) ≠ 0)
  (hU : ∀ t : ExtSimplex L.unop.len, IsSourcePlane ((E (S.toSimplex D)).plane t.1) ax
    (pathStart (markProj π (Mark k (m + 1))) (ρ.label ⟨(o t, t), ho t⟩)))
  {a : ExtSimplex L.unop.len → ℝ}
  (hsrc : ∀ (s : ExtSimplex L.unop.len) v,
    (pathStart (markProj π (Mark k (m + 1))) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ y, (E (S.toSimplex D)).plane s.1 y = y ∧
        euclidVectorL (k + (m + 1 + 1)) (slopeLift ax (a s) *ᵥ y) = v)
  (hwt₀ : ∀ s, (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = 0) (hwt₁ : ∀ s, (m₁ s).2.2 = 0)
  (hcov : ℓ (S.toSimplex D) =
    (E (S.toSimplex D)).sourceCovectors (fun a ↦ slopeMatrix p (g a)) a₀ ax ho m₁ a)
  (hΛ : ∀ s : ExtSimplex L.unop.len,
    let bd := G.endsBound T r ax E hE fun _ _ f x s ↦ (hmap f x s).1
    (dualMargins E ℓ hE hℓ hmap hzero bd).Allows (S.toSimplex D) s
        ((E (S.toSimplex D)).startFactor s.1 - 1) ∧
      (dualEndMargins E hE (fun _ _ f x s ↦ (hmap f x s).1) bd).Allows (S.toSimplex D) s
        ((E (S.toSimplex D)).startFactor s.1 - 1))
  (hbound : ∀ s : ExtSimplex L.unop.len,
    (G.endsBound T r ax E hE fun _ _ f x s ↦ (hmap f x s).1).value (S.toSimplex D) s *
        axisEntry (meetMap p ⟨a₀, ha₀⟩ (startDir (smoothPoint z s).1)) ^ 2 ≤
      meetConeBound * (E (S.toSimplex D)).endFactor s.1)

include hp hax he hsrc hwt₀ hwt₁ hcov hΛ hbound in
/-- **The data along the axes over intervals within the window** in the direction of the axis. -/
theorem exists_hasMemberAxisData_window {w : Fin (L.unop.len + 1) → ℝ}
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
    (hJ : IsPlanePlaced
      ((E (S.toSimplex D)).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ w).centre
      ((E (S.toSimplex D)).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ w).plane
      (((E (S.toSimplex D)).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ w).timedHeight ax
        fun _ ↦ 0) J)
    (s : ExtSimplex L.unop.len) (hlo : (G.window T r ax D).left s ≤ (J ax.castSucc).a 0 s)
    (hhi : (J ax.castSucc).b (Fin.last _) s ≤ (G.window T r ax D).right s) :
    ∃ dom φ F sh, IsBirthChart (l := 0) p
        (memberOverPoint (dualGraph (hE _) (markTwistAction k (m + 1)) hJ
          (changeValues ((E (S.toSimplex D)).valueMap (hE _) ho hv m₁ w) ρ) o ho hU).M s)
        dom φ F sh ∧
      HasMemberAxisData p (IsPairClass g (p : ℕ))
        (simplexMembers (dualGraph (hE _) (markTwistAction k (m + 1)) hJ
          (changeValues ((E (S.toSimplex D)).valueMap (hE _) ho hv m₁ w) ρ) o ho hU) s) dom φ F :=
  (he s).exists_hasMemberAxisData hp ha₀ hE hℓ hmap hzero _ ho m₁ hax hv hJ hU (hsrc s) (hwt₀ s)
    (hwt₁ s) hcov (hΛ s).1 (hΛ s).2 (by linarith [(hE (S.toSimplex D)).startFactor_pos s.1])
    (by ring)
    (fun Y hY ↦ G.abs_le_endsBound T r ax E hE _
      ((hE _).isStraightFrame_timedFrame w) (Nat.succ_pos m) hax a₀ D
      (fun b q hb hq ↦ IsDualEnds.readSlopes_apply _ (slopeMatrix_one_reads hp ha₀ b q hb hq) s.1)
      hY hlo hhi (pieceClock_mem 1 (StraightFrame.moveTime w s.1)) right_mem_uIcc)
    (hbound s)

variable {B : Sub (markedTangles π (Mark k (m + 1)))}
  {P : ∀ {K : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k (m + 1) ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (m + 1))).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) π)
  (hle : memberwiseSub (HasBirthFormNear p (IsPairClass g (p : ℕ))) (fun g _ h ↦ h.restrict g) ≤ B)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (m + 1 + 1))
  {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
  {side : ∀ a, Fin ((d.unop a).len + 1) → Bool}

include hp hax he hsrc hwt₀ hwt₁ hcov hΛ hbound hs hBP hall hle hπ in
/-- **The move stays in the new part at the births** between walls within the window, where the
profile at the start descends. -/
theorem dualGraph_mem_window (hends : ∀ a, side a 0 = false ∧ side a (Fin.last _) = true)
    (hwalls : ∀ (t : ExtSimplex L.unop.len) (τ : I), ∃ W : WallBudget,
      IsWalled p side W (((hE (S.toSimplex D)).saddlePath hax (Nat.succ_pos m)
        (slopeMatrix_one_reads hp ha₀)).member (t, τ) (fun a b ↦ (J a).a b t)
          fun a b ↦ (J a).b b t) ∧
      IsWalledFold side (((hE (S.toSimplex D)).saddlePath hax (Nat.succ_pos m)
        (slopeMatrix_one_reads hp ha₀)).member (t, τ) (fun a b ↦ (J a).a b t)
          fun a b ↦ (J a).b b t))
    (hdesc : ∀ t : ExtSimplex L.unop.len,
      ∃ X, deriv (fun X ↦ (E (S.toSimplex D)).startProfile (X, t.1)) X < 0)
    (hwin : ∀ s, (G.window T r ax D).left s ≤ (J ax.castSucc).a 0 s ∧
      (J ax.castSucc).b (Fin.last _) s ≤ (G.window T r ax D).right s)
    (w : Fin (L.unop.len + 1) → ℝ)
    (hJ : IsPlanePlaced
      ((E (S.toSimplex D)).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ w).centre
      ((E (S.toSimplex D)).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ w).plane
      (((E (S.toSimplex D)).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ w).timedHeight ax
        fun _ ↦ 0) J) :
    dualGraph (hE _) (markTwistAction k (m + 1)) hJ
        (changeValues ((E (S.toSimplex D)).valueMap (hE _) ho hv m₁ w) ρ) o ho hU ∈
      (birthPart π p (IsPairClass g (p : ℕ)) B IsStarMember d ⊓
          newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex).obj L := by
  have hdata := fun s ↦ exists_hasMemberAxisData_window hp ha₀ hax G T r hE hℓ hmap hzero D he ho
    m₁ hv hU hsrc hwt₀ hwt₁ hcov hΛ hbound hJ s (hwin s).1 (hwin s).2
  refine (hE _).dualGraph_mem_inf_newPart hs hBP hall hπ (Nat.succ_pos m) rfl hax
    (slopeMatrix_one_reads hp ha₀)
    (fun t ↦ ⟨hdesc t, (he t).exists_deriv_endProfile_neg⟩) hends
    (fun t ↦
      let τ : I := ⟨StraightFrame.moveTime w t.1, by
        have h := acrossScale_mem w t.1
        exact ⟨by simp only [StraightFrame.moveTime]; linarith [h.2],
          by simp only [StraightFrame.moveTime]; linarith [h.1]⟩⟩
      let ⟨W, h₁, h₂⟩ := hwalls t τ
      ⟨τ, W, rfl, h₁, h₂⟩) hJ (hle _ fun s ↦ ?_) hdata
  obtain ⟨dom, φ, F, sh, hb, hd⟩ := hdata s
  exact hasBirthFormNear_of_memberChart hπ hb hd

include hp hax he hsrc hwt₀ hwt₁ hcov hΛ hbound hs hBP hall hle hπ in
/-- **Walls in after the move stay in the new part at the births** between walls at the corners,
from intervals within the window to such ones, when the graph at the time one is in it. -/
theorem dualGraph_mem_windowIn {J₁ : ∀ a, IntSimplex (d.unop a).len L.unop.len}
    {w : Fin (L.unop.len + 1) → ℝ}
    (hin : IsWalledIn p ((hE (S.toSimplex D)).saddlePath hax (Nat.succ_pos m)
      (slopeMatrix_one_reads hp ha₀)) 1 side J J₁)
    (hwin : ∀ s, (G.window T r ax D).left s ≤ (J ax.castSucc).a 0 s ∧
      (J ax.castSucc).b (Fin.last _) s ≤ (G.window T r ax D).right s)
    (hwin₁ : ∀ s, (G.window T r ax D).left s ≤ (J₁ ax.castSucc).a 0 s ∧
      (J₁ ax.castSucc).b (Fin.last _) s ≤ (G.window T r ax D).right s)
    (hJ₀ : IsPlanePlaced
      ((E (S.toSimplex D)).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).centre
      ((E (S.toSimplex D)).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).plane
      (((E (S.toSimplex D)).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).timedHeight ax
        fun _ ↦ 0) J)
    (hmem₀ : dualGraph (hE _) (markTwistAction k (m + 1)) hJ₀
        (changeValues ((E (S.toSimplex D)).valueMap (hE _) ho hv m₁ fun _ ↦ 1) ρ) o ho hU ∈
      (birthPart π p (IsPairClass g (p : ℕ)) B IsStarMember d ⊓
          newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex).obj L)
    (hJ : IsPlanePlaced
      ((E (S.toSimplex D)).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).centre
      ((E (S.toSimplex D)).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).plane
      (((E (S.toSimplex D)).timedFrame (fun a ↦ slopeMatrix p (g a)) a₀ fun _ ↦ 1).timedHeight ax
        fun _ ↦ 0) (inIntervals p J J₁ w)) :
    dualGraph (hE _) (markTwistAction k (m + 1)) hJ
        (changeValues ((E (S.toSimplex D)).valueMap (hE _) ho hv m₁ fun _ ↦ 1) ρ) o ho hU ∈
      (birthPart π p (IsPairClass g (p : ℕ)) B IsStarMember d ⊓
          newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex).obj L := by
  have hspan : ∀ s, (G.window T r ax D).left s ≤ (inIntervals p J J₁ w ax.castSucc).a 0 s ∧
      (inIntervals p J J₁ w ax.castSucc).b (Fin.last _) s ≤ (G.window T r ax D).right s := fun s ↦ by
    obtain ⟨θ, hθ, e⟩ := inIntervals_apply (p := p) (J₀ := J) (J₁ := J₁) (w := w) ax.castSucc s
    rw [(e 0).1, (e (Fin.last _)).2]
    constructor
    · linarith [mul_le_mul_of_nonneg_left (hwin s).1 (sub_nonneg.2 hθ.2),
        mul_le_mul_of_nonneg_left (hwin₁ s).1 hθ.1]
    · linarith [mul_le_mul_of_nonneg_left (hwin s).2 (sub_nonneg.2 hθ.2),
        mul_le_mul_of_nonneg_left (hwin₁ s).2 hθ.1]
  have hdata := fun s ↦ exists_hasMemberAxisData_window hp ha₀ hax G T r hE hℓ hmap hzero D he ho
    m₁ hv hU hsrc hwt₀ hwt₁ hcov hΛ hbound hJ s (hspan s).1 (hspan s).2
  have hR₀ := slopeMatrix_one_reads (g := g) hp ha₀
  have hin' : IsWalledIn p (((hE (S.toSimplex D)).isDualFields_fieldsAt
      (StraightFrame.moveTime fun _ ↦ 1)
      (DualEnds.contDiff_moveTime _)).isStraightFrame_frame.saddlePath hax (Nat.succ_pos m)
    (fun s b q hb hq ↦ IsDualEnds.readSlopes_apply _ (hR₀ b q hb hq) s.1)
    (IsDualEnds.continuous_readSlopes ((hE (S.toSimplex D)).isDualFields_fieldsAt _
      (DualEnds.contDiff_moveTime _)))) 0 side J J₁ :=
    ⟨hin.ends, fun t ↦ by
      simpa only [(hE (S.toSimplex D)).saddlePath_member_one hax (Nat.succ_pos m) hR₀] using
        hin.corners t⟩
  refine ((hE (S.toSimplex D)).isStraightFrame_timedFrame fun _ ↦ 1).mem_inf_newPart_wallsIn hs hBP
    hall hπ (Nat.succ_pos m) rfl hax _ _ hin' hJ₀ hmem₀ hJ (hle _ fun s ↦ ?_) hdata
  · obtain ⟨dom, φ, F, sh, hb, hd⟩ := hdata s
    exact hasBirthFormNear_of_memberChart hπ hb hd

end Window

end TangleGeneral.Higher

end
