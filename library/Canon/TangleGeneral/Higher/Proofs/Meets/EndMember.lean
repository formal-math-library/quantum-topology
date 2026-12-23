import Canon.TangleGeneral.Higher.Proofs.Meets.EndJet
import Canon.TangleGeneral.Higher.Proofs.Meets.EndTilt
import Canon.TangleGeneral.Higher.Proofs.Meets.JetMember

/-!
# At the end of straightening in a meet is a family of jets

When at the centres the paths of the labels are the planes of given paths of frames and the marks
end at those of the jets, the last stage of straightening a saddle in a meet is the saddle of the
jets of the end, labelled over the paths of frames which keep the shrunk tilt: the shear of the
stage is that onto the tangent planes of this saddle, less the rest of the tilt at the centre.

## Main results

* `TangleGeneral.Higher.SaddleGraph.stageShear_upTo_five_of_tangent`: the shears of the last stage.
* `TangleGeneral.Higher.SaddleGraph.straightenSaddle_upTo_five_eq_labelled`: **the last stage.**
* `TangleGeneral.Higher.SaddleGraph.straightenSaddle_zoomPath_eq_member`: over the selected
  intervals it is the family of a slot of these jets.
-/

open CategoryTheory Opposite Matrix Set Function HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart baseMap)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- The shears fading along a path compose when the first one's image is killed by the second. -/
theorem shear_mul_shear_of_mul_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N M : E →L[ℝ] E} (h : N * M = 0) (a : ℝ) :
    (1 + a • N) * (1 + (-a) • M) = 1 + a • (N - M) := by
  rw [mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm, h, smul_zero, add_zero, smul_sub,
    neg_smul]
  abel

/-- Families with equal labels of equal graphs are equal. -/
theorem Graph.labelled_congr_of_eq {k n l : ℕ} {q : Fin (k + n) → ℕ} {I : ∀ i, IntSimplex (q i) l}
    {A : Type} [TopologicalSpace A] {a : C(A, Plane k n)} {g g' : Graph k n l} (eg : g = g')
    (hI : g.IsPlacedIn I) (L : C(g.Points I, A))
    (hL : ∀ p, (a (L p)).toSubmodule = ((euclidVectorL (k + n)).comp (g.tangentAt p)).rangeᗮ)
    (hI' : g'.IsPlacedIn I) (L' : C(g'.Points I, A))
    (hL' : ∀ p, (a (L' p)).toSubmodule = ((euclidVectorL (k + n)).comp (g'.tangentAt p)).rangeᗮ)
    (h : ∀ p hp hp', L ⟨p, hp⟩ = L' ⟨p, hp'⟩) :
    g.labelled hI L hL = g'.labelled hI' L' hL' := by
  subst eg
  obtain rfl : L = L' := ContinuousMap.ext fun p ↦ h p.1 p.2 p.2
  rfl

namespace SaddleGraph

section Stage

variable {k n j l : ℕ} {Γ : SaddleGraph k n j l} {ι : Type*} {hj : j ≤ n}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (P : Γ.StraightPath) (z : JetFamily hj g l)
  (hone : ∃ i, g i = 1) (hz : z.saddle hone = Γ.staged P (Progress.upTo l 5))
  (e : C(ExtSimplex l, ℝ)) (htan : ∀ s, z.tangent s = Γ.frame s + e s • Γ.restSlope 0 s)

include hz

/-- The companions of the planes of the jets are the planes of the saddle. -/
theorem frame_eq_of_saddle_eq_staged (s : ExtSimplex l) : z.frame s = Γ.frame s :=
  congrArg (fun Γ' : SaddleGraph k n j l ↦ Γ'.frame s) hz

include htan in
/-- **The shears of the last stage**: onto the tangent planes of the saddle of the jets, less the
rest of the tilt. -/
theorem stageShear_upTo_five_of_tangent (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    Γ.stageShear P (Progress.upTo l 5) v s =
      euclidShift (z.shift v s) - euclidShift ((1 - e s) • Γ.centreTilt s) := by
  have hf := frame_eq_of_saddle_eq_staged P z hone hz s
  have h₁ : (1 - (Progress.upTo l 5).step 1 s) • v = 0 := by simp [Progress.upTo]
  rw [stageShear, ← hz, JetFamily.restSlope_saddle, JetFamily.tilt, hf, htan, add_sub_cancel_left,
    h₁, JetFamily.shift, hf]
  simp only [euclidShift, centreTilt, ← ContinuousLinearMap.comp_sub]
  refine ContinuousLinearMap.ext fun w ↦ congrArg (euclidVectorL (k + (n + 1))) ?_
  simp
  module

variable {K : Fin (k + (n + 1)) → ℕ}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n))) K l}
  {ρ : ExtSimplex l → ℝ} {near : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
  (h : Γ.IsLift σ.toPBordSimplex ρ near) {I : ∀ i, IntSimplex (K i) l}
  (hs : ∀ s w, ((Γ.staged P (Progress.upTo l 5)).point w s, s) ∈ boxFamily I →
    ‖(1 - (Progress.upTo l 5).step 1 s) • w‖ < ρ s)
  (act : C(ExtSimplex l × Mark k n, Mark k n)) {x : C(ExtSimplex l, CapFrames k n)}
  (hx : Γ.IsCentreFrames x)
  (hpath : ∀ s hc' τ, (σ.label ⟨(euclidVectorL _ (Γ.centre s), s), hc'⟩).1.2 τ =
    (CapFrames.plane (x s)).1 τ)

include htan hpath in
/-- **The paths of the labels of the last stage** are those of the paths which keep the shrunk
tilt, pushed onto the tangent planes of the saddle of the jets. -/
theorem path_stagedLabel_keptFrames (p : (Γ.staged P (Progress.upTo l 5)).toGraph.Points I)
    (τ : unitInterval) :
    ∃ hh, (stagedLabel P (Progress.upTo l 5) h hs act p).1.2 τ =
      pushPlane (z.push (Γ.stagedCoord P (Progress.upTo l 5) p) p.1.2 τ)
        ((CapFrames.plane (Γ.keptFrames e hx p.1.2)).1 τ) hh := by
  have hf := frame_eq_of_saddle_eq_staged P z hone hz p.1.2
  have hN : euclidShift (z.shift (Γ.stagedCoord P (Progress.upTo l 5) p) p.1.2) *
      euclidShift ((1 - e p.1.2) • Γ.centreTilt p.1.2) = 0 := ContinuousLinearMap.ext fun w ↦ by
    show euclidShift (z.shift (Γ.stagedCoord P (Progress.upTo l 5) p) p.1.2)
      (euclidShift ((1 - e p.1.2) • Γ.centreTilt p.1.2) w) = 0
    rw [show euclidShift ((1 - e p.1.2) • Γ.centreTilt p.1.2) w = euclidVectorL _
      ((1 - e p.1.2) • Γ.centreTilt p.1.2 (boxCoords _ w)) from rfl, euclidShift_euclidVectorL,
      JetFamily.shift, hf, centreTilt]
    simp [Γ.leftInverse_restSlope]
  have hprod : z.push (Γ.stagedCoord P (Progress.upTo l 5) p) p.1.2 τ *
      (1 + (-(1 - (τ : ℝ))) • euclidShift ((1 - e p.1.2) • Γ.centreTilt p.1.2)) =
      Γ.stagePush P (Progress.upTo l 5) (Γ.stagedCoord P (Progress.upTo l 5) p) p.1.2 τ := by
    simp only [JetFamily.push, stagePush, ContinuousMap.coe_mk]
    rw [shear_mul_shear_of_mul_eq_zero hN, stageShear_upTo_five_of_tangent P z hone hz e htan]
  have hlab : (σ.label (contractedPoint P (Progress.upTo l 5) h hs p)).1.2 τ =
      (CapFrames.plane (x p.1.2)).1 τ := by
    refine Eq.trans ?_ (hpath p.1.2 (euclidVectorL_mem_fibre (IsLift.centre_mem Γ h p.1.2)) τ)
    refine congrArg (fun z : PathSpace (markProj (baseMap 0 k (n + 1)) (Mark k n)) ↦ z.1.2 τ)
      (σ.label_congr (Prod.ext ?_ rfl))
    show euclidVectorL _ (Γ.point ((1 - (Progress.upTo l 5).step 1 p.1.2) •
      Γ.stagedCoord P (Progress.upTo l 5) p) p.1.2) = _
    rw [show (1 - (Progress.upTo l 5).step 1 p.1.2) • Γ.stagedCoord P (Progress.upTo l 5) p = 0
      from by simp [Progress.upTo], point_zero]
  refine ⟨fun w _ ↦ z.push_injective hone _ _ τ w, ?_⟩
  refine (path_stagedLabel P _ h hs act p τ).trans ?_
  simp only [hlab, Γ.plane_keptFrames e hx p.1.2 τ]
  rw [pushPlane_pushPlane _ _ ((injective_iff_map_eq_zero _).2 fun w ↦
    z.push_injective hone _ _ τ w) fun w _ hw ↦
      Γ.stagePush_injective P _ _ _ τ w ((DFunLike.congr_fun hprod w).symm.trans hw)]
  simp only [hprod]

variable (hI : (Γ.staged P (Progress.upTo l 5)).toGraph.IsPlacedIn I) [Finite ι]
  (hact : ∀ s w, act (s, w) = z.mark hone s) {x' : C(ExtSimplex l, CapFrames k n)}
  (ex : ∀ s, x' s = Γ.keptFrames e hx s) (hx' : ∀ s, (x' s).1 0 = z.tangent s)
  (hI' : (z.saddle hone).toGraph.IsPlacedIn I)

include htan hpath hact ex in
/-- **The last stage of straightening is the saddle of the jets**, labelled over the paths of
frames which keep part of the tilt. -/
theorem straightenSaddle_upTo_five_eq_labelled :
    straightenSaddle P (Progress.upTo l 5) h hs act hI =
      (z.saddle hone).toGraph.labelled hI' (z.label hone x')
        (z.toSubmodule_label hone x' hx') := by
  rw [straightenSaddle]
  refine Graph.labelled_congr_of_eq (congrArg SaddleGraph.toGraph hz.symm) _ _ _ _ _ _
    fun q hq hq' ↦ ?_
  refine Subtype.ext (Prod.ext (Prod.ext (Subsingleton.elim _ _) ?_)
    (ContinuousMap.ext fun τ ↦ ?_))
  · exact (mark_stagedLabel P _ h hs act ⟨q, hq⟩).trans (hact _ _)
  obtain ⟨hh, e₁⟩ :=
    path_stagedLabel_keptFrames P z hone hz e htan h hs act hx hpath ⟨q, hq⟩ τ
  have hv : Γ.stagedCoord P (Progress.upTo l 5) ⟨q, hq⟩ = z.pointCoord hone (J := I) ⟨q, hq'⟩ :=
    congrArg (fun Γ' : SaddleGraph k n j l ↦ Γ'.coord (fun i ↦ q.1 (Sum.inr i)) q.2) hz.symm
  refine e₁.trans (Eq.trans ?_ (z.path_label hone x' ⟨q, hq'⟩ τ).symm)
  simp only [hv, ← ex]

end Stage

section Member

variable {k n j : ℕ} {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {a : Finset ℕ} {hj : j ≤ n}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J)
  (Γ : SaddleGraph k n j L.unop.len) {c ε : ExtSimplex L.unop.len → ℝ}
  {u : ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ}
  (hT : ∀ s z, z ∈ Γ.others s → Γ.restSlope 0 s z = 0)
  (hc : ExtSimplex.IsSmooth c) (hε : ExtSimplex.IsSmooth ε)
  (hend : ∀ s, Γ.IsMeetEnd s (c s, ε s)) (hu : ∀ s b, 0 < u s b) (hus : ExtSimplex.IsSmooth u)
  (hm : ∀ s, ∃ β, ∀ i : a, IsMatchedForm (scaledMeetRows hj (g i)
    (fun b ↦ 2 * Real.log (u s b)) (Γ.planeMatrix s + Γ.tiltMatrix s)) β (Γ.hessianMatrix s))
  (hone : ∃ i : a, g i = 1)

/-- **Over the selected standard intervals the last stage is the family of the slot** of the jets
of the end over the paths of frames which keep the shrunk tilt. -/
theorem straightenSaddle_zoomPath_eq_member
    {σ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)))
      (fun i ↦ (J.unop i).len) L.unop.len}
    {ρ : ExtSimplex L.unop.len → ℝ}
    {near : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex L.unop.len)}
    (h : Γ.IsLift σ.toPBordSimplex ρ near) {I : ∀ i, IntSimplex (J.unop i).len L.unop.len}
    (eI : I = JetFamily.slotIntervals t.1 L.unop.len)
    (hs : ∀ s w, ((Γ.staged (Γ.zoomPath hj hT hc hε hend)
      (Progress.upTo L.unop.len 5)).point w s, s) ∈ boxFamily I →
        ‖(1 - (Progress.upTo L.unop.len 5).step 1 s) • w‖ < ρ s)
    {act : C(ExtSimplex L.unop.len × Mark k n, Mark k n)}
    (hact : ∀ s w, act (s, w) =
      (Γ.endFamily (g := fun i : a ↦ g i) hT hc hε hend hu hus hm).mark hone s)
    (hI : (Γ.staged (Γ.zoomPath hj hT hc hε hend)
      (Progress.upTo L.unop.len 5)).toGraph.IsPlacedIn I)
    {x : C(ExtSimplex L.unop.len, CapFrames k n)} (hx : Γ.IsCentreFrames x)
    (hpath : ∀ s hc' τ, (σ.label ⟨(euclidVectorL _ (Γ.centre s), s), hc'⟩).1.2 τ =
      (CapFrames.plane (x s)).1 τ)
    (e : C(ExtSimplex L.unop.len, ℝ)) (he : ∀ s, e s = ε s)
    {x' : C(ExtSimplex L.unop.len, CapFrames k n)} (ex : ∀ s, x' s = Γ.keptFrames e hx s)
    (hx' : ∀ s, (x' s).1 0 =
      (Γ.endFamily (g := fun i : a ↦ g i) hT hc hε hend hu hus hm).tangent s) :
    (straightenSaddle (Γ.zoomPath hj hT hc hε hend) (Progress.upTo L.unop.len 5) h hs act hI :
        ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj J).obj L) =
      (Γ.endFamily (g := fun i : a ↦ g i) hT hc hε hend hu hus hm).member t hone x' hx' := by
  subst eI
  exact straightenSaddle_upTo_five_eq_labelled _ _ hone
    (Γ.saddle_endFamily hT hc hε hend hu hus hm hone) e
    (fun s ↦ by rw [tangent_endFamily, he]) h hs act hx hpath hI hact ex hx' _

end Member

end SaddleGraph

end TangleGeneral.Higher

end
