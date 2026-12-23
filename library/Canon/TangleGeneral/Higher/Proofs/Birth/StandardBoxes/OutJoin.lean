import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStage

/-!
# Walls out before the straight move

Frames of straight moves over walls, with sides, numbers and start intervals which are natural in
the data, move their intervals out from the start intervals.  This deformation ends where the
straight move starts.

## Main definitions

* `TangleGeneral.Higher.FrameChoice.wallsOut`: **walls out as a move of the intervals.**

## Main results

* `TangleGeneral.Higher.outIntervals_outPlaces_spatial`: the intervals on the way commute.
* `TangleGeneral.Higher.FrameChoice.wallsOut_stage_one`: **it ends at the straight move.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Spatial

variable {k n l m : ℕ} {kk : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)}
  {c : Fin (k + (n + 1)) → ExtSimplex l → ℝ} {J : ∀ i, IntSimplex (kk i) l}
  {N M : ExtSimplex l → ℝ} (hN : ExtSimplex.IsSmooth N) (hM : ExtSimplex.IsSmooth M)
  (hN₀ : ∀ s, 0 ≤ N s) (hM₀ : ∀ s, 0 ≤ M s)

/-- **The intervals on the way out commute with maps of vertices.** -/
theorem outIntervals_outPlaces_spatial (h : IsSurrounded c J) (f : Fin (m + 1) → Fin (l + 1))
    (w : Fin (l + 1) → ℝ) :
    outIntervals p (outPlaces p (fun i s ↦ c i (ExtSimplex.map f s)) (fun i ↦ (J i).spatial f)
        (hN.comp_map f) (hM.comp_map f) (fun _ ↦ hN₀ _) fun _ ↦ hM₀ _)
        (fun i ↦ (J i).spatial f) (w ∘ f) =
      fun i ↦ (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J w i).spatial f := by
  rw [← outIntervals_spatial]
  funext i
  rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
  · simp [outIntervals]
  have e := outPlaces_spatial (p := p) hN hM hN₀ hM₀ h f hi
  have er : ∀ s, outRadius p (fun s ↦ N (ExtSimplex.map f s))
      (fun s ↦ M (ExtSimplex.map f s)) i s = outRadius p N M i (ExtSimplex.map f s) := fun s ↦ rfl
  ext j s
  · rw [(outIntervals_apply _ _ _ _ hi j s).1, (outIntervals_apply _ _ _ _ hi j s).1, e]
    rfl
  · rw [(outIntervals_apply _ _ _ _ hi j s).2, (outIntervals_apply _ _ _ _ hi j s).2, e]
    rfl

end Spatial

variable {k n i : ℕ} {p : Fin (n + 1)}

section Move

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {ι : Type} [Fintype ι] {S : SimplexData (Z : SSet)} {ax : Fin (k + n)}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} (C : FrameChoice S ax R)

/-- **Walls out as a move of the intervals** of the frames at the time zero. -/
def FrameChoice.wallsOut (hn : 0 < n) (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n) (a₀ : ι)
    (hR : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)),
      i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
        ∀ x, (R D t.1 a₀ *ᵥ x) a = (C.frame D).lift t.1 x r)
    (hRc : ∀ {L} (D : S.Data L) a b,
      Continuous fun t : ExtSimplex L.unop.len ↦ R D t.1 a₀ a b)
    (c : ∀ {L}, S.Data L → Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ)
    (J : ∀ {L}, S.Data L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
    (N M : ∀ {L}, S.Data L → ExtSimplex L.unop.len → ℝ)
    (hN : ∀ {L} (D : S.Data L), ExtSimplex.IsSmooth (N D))
    (hM : ∀ {L} (D : S.Data L), ExtSimplex.IsSmooth (M D))
    (hN₀ : ∀ {L} (D : S.Data L) s, 0 ≤ N D s) (hM₀ : ∀ {L} (D : S.Data L) s, 0 ≤ M D s)
    (hs : ∀ {L} (D : S.Data L), IsSurrounded (c D) (J D))
    (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
      c D = c D' ∧ J D = J D' ∧ N D = N D' ∧ M D = M D')
    (hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
      c (S.comap f D) = (fun a s ↦ c D a (ExtSimplex.map f.unop.toOrderHom s)) ∧
        J (S.comap f D) = (fun a ↦ (J D a).spatial f.unop.toOrderHom) ∧
        N (S.comap f D) = (fun s ↦ N D (ExtSimplex.map f.unop.toOrderHom s)) ∧
        M (S.comap f D) = fun s ↦ M D (ExtSimplex.map f.unop.toOrderHom s))
    (W : ∀ {L}, S.Data L → AxisWindow (ExtSimplex L.unop.len))
    (hC : ∀ {L} (D : S.Data L), CoversBox p (J D) (W D) (N D) (M D))
    (hfar : ∀ {L} (D : S.Data L) t, IsFar p (straightRestSign n i)
      ((C.isStraightFrame D).saddlePath hax hn (hR D) (hRc D)) (W D) t (N D t))
    (hstart : ∀ {L} (D : S.Data L) t,
      let M₀ := ((C.isStraightFrame D).saddlePath hax hn (hR D) (hRc D)).member (t, 0)
        (fun a b ↦ (J D a).a b t) fun a b ↦ (J D a).b b t
      IsWalledFold (outPlaces p (c D) (J D) (hN D) (hM D) (hN₀ D) (hM₀ D)).side M₀ ∧
        ∃ B₀, IsWalled p (outPlaces p (c D) (J D) (hN D) (hM D) (hN₀ D) (hM₀ D)).side B₀ M₀ ∧
          (W D).left t ≤ B₀.left ∧ B₀.right ≤ (W D).right t)
    (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
      (hJ : IsPlanePlaced (C.frame D).centre (C.frame D).plane
        ((C.frame D).timedHeight ax fun _ ↦ 0)
        (outIntervals p (outPlaces p (c D) (J D) (hN D) (hM D) (hN₀ D) (hM₀ D)) (J D) w)),
      frameGraph (C.isStraightFrame D) hJ C.action (C.source D) (C.point D) (C.point_mem D)
        (C.isSource D) ∈ Z.obj L) :
    IntervalMove C.toGraphChoice where
  intervals w D := outIntervals p (outPlaces p (c D) (J D) (hN D) (hM D) (hN₀ D) (hM₀ D)) (J D) w
  placed w D := (C.isStraightFrame D).isPlanePlaced_wallsOut (hN D) (hM D) (hN₀ D) (hM₀ D) w hn hp
    hax a₀ (hR D) (hRc D) (hC D) (hs D) (hfar D) (hstart D)
  mem w D := hmem w D _
  congr w D D' h := by
    obtain ⟨ec, eJ, eN, eM⟩ := hcongr h
    have key : ∀ {c' J' N' M'} (hN' : ExtSimplex.IsSmooth N') (hM' : ExtSimplex.IsSmooth M')
        (hN₀' : ∀ s, 0 ≤ N' s) (hM₀' : ∀ s, 0 ≤ M' s),
        c D = c' → J D = J' → N D = N' → M D = M' →
        outIntervals p (outPlaces p (c D) (J D) (hN D) (hM D) (hN₀ D) (hM₀ D)) (J D) w =
          outIntervals p (outPlaces p c' J' hN' hM' hN₀' hM₀') J' w := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl
      rfl
    exact key (hN D') (hM D') (hN₀ D') (hM₀ D') ec eJ eN eM
  natural f w D := by
    obtain ⟨ec, eJ, eN, eM⟩ := hnat f D
    have key : ∀ {c' J' N' M'} (hN' : ExtSimplex.IsSmooth N') (hM' : ExtSimplex.IsSmooth M')
        (hN₀' : ∀ s, 0 ≤ N' s) (hM₀' : ∀ s, 0 ≤ M' s),
        c' = (fun a s ↦ c D a (ExtSimplex.map f.unop.toOrderHom s)) →
        J' = (fun a ↦ (J D a).spatial f.unop.toOrderHom) →
        N' = (fun s ↦ N D (ExtSimplex.map f.unop.toOrderHom s)) →
        M' = (fun s ↦ M D (ExtSimplex.map f.unop.toOrderHom s)) →
        outIntervals p (outPlaces p c' J' hN' hM' hN₀' hM₀') J' (w ∘ f.unop.toOrderHom) =
          fun a ↦ (outIntervals p (outPlaces p (c D) (J D) (hN D) (hM D) (hN₀ D) (hM₀ D))
            (J D) w a).spatial f.unop.toOrderHom := by
      rintro _ _ _ _ hN' hM' hN₀' hM₀' rfl rfl rfl rfl
      exact outIntervals_outPlaces_spatial (hN D) (hM D) (hN₀ D) (hM₀ D) (hs D) _ w
    exact key _ _ _ _ ec eJ eN eM

variable {C} (M : IntervalMove C.toGraphChoice)

/-- **It ends where the straight move starts**, when it ends at the intervals of the frames. -/
theorem FrameChoice.wallsOut_stage_one {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (h : M.intervals (fun _ ↦ 1) D = C.intervals D) :
    S.toSimplex (M.toGraphChoice.stage.deform (fun _ ↦ 1) D) =
      S.toSimplex (C.straightStage.deform (fun _ ↦ 0) D) :=
  (M.toSimplex_stage_one D h).trans (C.toGraphChoice.toSimplex_stage _ D).symm

end Move

end TangleGeneral.Higher
