import Canon.TangleGeneral.Higher.Proofs.Birth.Restart
import Canon.TangleGeneral.Higher.Proofs.Pairs.Cells

/-!
# Members moved by linear maps of the horizontal coordinates

A path of invertible linear maps of the horizontal coordinates which begins at the identity
carries a member at any stage in `[0, 1]` to one over the image plane with the same height in the
coordinates of the plane: the turn first runs the path back and then follows the old turn.  At
the stage zero nothing changes, so over the parameters times an edge this joins a family to its
image.

## Main definitions

* `TangleGeneral.Higher.horizontalLift A`: a map of the horizontal coordinates keeping the last.
* `TangleGeneral.Higher.Member.linearImage`: **the moved member at a stage.**
* `TangleGeneral.Higher.MemberFamily.linearImage`: **the moved family at natural stages.**

## Main results

* `TangleGeneral.Higher.Member.path_linearImage`: its points are the images of the points.
* `TangleGeneral.Higher.Member.linearImage_sameOn`: at the stage zero it is the member.
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **A map of the horizontal coordinates, keeping the last coordinate.** -/
def horizontalLift (A : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (horizontalIncl k n).comp (A.comp (horizontal k n)) +
    (ContinuousLinearMap.proj (Fin.last (k + n))).smulRight (lastUnit k n)

/-- The horizontal coordinates are moved by the map. -/
@[simp]
theorem horizontalLift_castSucc (A : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (y : Fin (k + (n + 1)) → ℝ) (r : Fin (k + n)) :
    horizontalLift A y r.castSucc = A (horizontal k n y) r := by
  simp [horizontalLift, horizontalIncl, lastUnit, Fin.castSucc_ne_last]

/-- The last coordinate stays. -/
@[simp]
theorem horizontalLift_last (A : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (y : Fin (k + (n + 1)) → ℝ) :
    horizontalLift A y (Fin.last (k + n)) = y (Fin.last (k + n)) := by
  simp [horizontalLift, horizontalIncl, lastUnit]

/-- Lifting composites gives composites. -/
theorem horizontalLift_mul (A B : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) :
    horizontalLift (A * B) = horizontalLift A * horizontalLift B := by
  refine ContinuousLinearMap.ext fun y ↦ funext (Fin.lastCases ?_ fun r ↦ ?_)
  · simp
  · simp only [horizontalLift_castSucc, mul_apply_eq_comp]
    exact congrArg (fun v ↦ A v r) (funext fun i ↦ by simp [horizontal])

/-- The identity lifts to the identity. -/
theorem horizontalLift_one :
    horizontalLift (1 : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) = 1 := by
  refine ContinuousLinearMap.ext fun y ↦ funext (Fin.lastCases ?_ fun r ↦ ?_)
  · simp
  · simp [horizontal]

/-- Invertible maps have invertible lifts. -/
theorem isUnit_horizontalLift {A : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (h : IsUnit A) :
    IsUnit (horizontalLift A) :=
  h.map ({ toFun := horizontalLift, map_one' := horizontalLift_one,
           map_mul' := horizontalLift_mul } : _ →* _)

namespace Member

open StartChange (backTime onwardTime)

variable {l : ℕ} (M : Member k n l)
  (A : (Fin (l + 1) → ℝ) × ℝ → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
  {u : (Fin (l + 1) → ℝ) → ℝ} (hI : ∀ y, u y ∈ Icc (0 : ℝ) 1)

/-- The turn of a moved member: back along the path, then the turn of the member. -/
def imageTurn (q : ExtSimplex l × I) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  M.turn (q.1, onwardTime ⟨u q.1.1, hI _⟩ q.2) +
    (horizontalIncl k n).comp
      ((A (q.1.1, (backTime ⟨u q.1.1, hI _⟩ q.2 : ℝ)) - 1).comp (M.dir q.1.1))

/-- The turn, in two halves. -/
theorem imageTurn_eq (h₀ : ∀ y, A (y, 0) = 1) (s : ExtSimplex l) (t : I) :
    M.imageTurn A hI (s, t) = if 2 * (t : ℝ) ≤ u s.1 then
      (horizontalIncl k n).comp ((A (s.1, (backTime ⟨u s.1, hI _⟩ t : ℝ))).comp (M.dir s.1))
      else M.turn (s, onwardTime ⟨u s.1, hI _⟩ t) := by
  have h1 := (hI s.1).2
  split_ifs with h
  · have e : onwardTime ⟨u s.1, hI _⟩ t = 0 :=
      projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by simp only; linarith)
        (by simp only; linarith))
    simp [imageTurn, e, M.turn_zero, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.one_def]
  · have e : backTime ⟨u s.1, hI _⟩ t = 0 :=
      projIcc_of_le_left _ (by simp only; linarith [not_le.1 h])
    simp [imageTurn, e, h₀]

variable (hA : ContDiff ℝ ∞ A) (hu : ∀ w, IsUnit (A w)) (h₀ : ∀ y, A (y, 0) = 1)
  (hc : ContDiff ℝ ∞ u)

/-- **The member moved to a stage of a path of linear maps** of the horizontal coordinates. -/
def linearImage : Member k n l where
  dir y := (A (y, u y)).comp (M.dir y)
  along y := (M.along y).comp (Ring.inverse (A (y, u y)))
  height := M.height
  turn := M.imageTurn A hI
  smooth_dir := (hA.comp (contDiff_id.prodMk hc)).clm_comp M.smooth_dir
  continuous_along := M.continuous_along.clm_comp <| continuous_iff_continuousAt.2 fun y ↦ by
    refine ContinuousAt.comp (g := Ring.inverse) (f := fun y ↦ A (y, u y)) ?_
      (hA.continuous.comp (continuous_id.prodMk hc.continuous)).continuousAt
    rw [← (hu (y, u y)).unit_spec]
    exact NormedRing.inverse_continuousAt _
  along_dir s v := by
    show M.along s.1 ((Ring.inverse (A (s.1, u s.1)) * A (s.1, u s.1)) (M.dir s.1 v)) = v
    rw [Ring.inverse_mul_cancel _ (hu _)]
    exact M.along_dir s v
  smooth_height := M.smooth_height
  continuous_turn := by
    have hs : Continuous fun q : ExtSimplex l × I ↦ q.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have hv : Continuous fun q : ExtSimplex l × I ↦ (⟨u q.1.1, hI _⟩ : I) :=
      (hc.continuous.comp hs).subtype_mk _
    have ht₁ : Continuous fun q : ExtSimplex l × I ↦ onwardTime ⟨u q.1.1, hI _⟩ q.2 := by
      refine continuous_projIcc.comp (Continuous.div (by fun_prop) (by fun_prop) fun q ↦ ?_)
      have := (hI q.1.1).2
      exact ne_of_gt (show (0 : ℝ) < 1 - u q.1.1 / 2 by linarith)
    have ht₂ : Continuous fun q : ExtSimplex l × I ↦
        (backTime ⟨u q.1.1, hI _⟩ q.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
    exact (M.continuous_turn.comp (continuous_fst.prodMk ht₁)).add (continuous_const.clm_comp
      (((hA.continuous.comp (hs.prodMk ht₂)).sub continuous_const).clm_comp
        (M.smooth_dir.continuous.comp hs)))
  injective_turn := fun ⟨s, t⟩ ↦ by
    rw [M.imageTurn_eq A hI h₀]
    split_ifs
    · have hd : Injective (M.dir s.1) := LeftInverse.injective (g := M.along s.1) (M.along_dir s)
      have hi : Injective (horizontalIncl k n) :=
        LeftInverse.injective (g := horizontal k n) horizontal_horizontalIncl
      exact hi.comp ((ContinuousLinearMap.isUnit_iff_bijective.1 (hu _)).1.comp hd)
    · exact M.injective_turn _
  turn_zero s := by
    rw [M.imageTurn_eq A hI h₀, if_pos (by simpa using (hI s.1).1)]
    simp [backTime, projIcc_of_mem _ (hI s.1)]
  turn_one s := by
    have h1 := (hI s.1).2
    rw [M.imageTurn_eq A hI h₀, if_neg (by simp only [Set.Icc.coe_one]; linarith),
      show onwardTime ⟨u s.1, hI _⟩ 1 = 1 from projIcc_of_right_le _
        ((one_le_div (by simp only; linarith)).2 le_rfl),
      M.turn_one]

/-- **Its points are the images of the points.** -/
theorem path_linearImage (τ : Fin (n + 1) → ℝ) (y : Fin (l + 1) → ℝ) :
    (M.linearImage A hI hA hu h₀ hc).sheet.path (τ, y) =
      horizontalLift (A (y, u y)) (M.sheet.path (τ, y)) := by
  refine funext (Fin.lastCases ?_ fun r ↦ ?_)
  · refine Eq.trans ?_ (horizontalLift_last _ _).symm
    show (horizontalIncl k n _ + _) (Fin.last (k + n)) =
      (horizontalIncl k n _ + _) (Fin.last (k + n))
    simp [horizontalIncl, linearImage]
  · refine Eq.trans ?_ (horizontalLift_castSucc _ _ _).symm
    show horizontal k n ((M.linearImage A hI hA hu h₀ hc).point (τ, y)) r =
      A (y, u y) (horizontal k n (M.point (τ, y))) r
    rw [horizontal_point, horizontal_point]
    rfl

/-- **At the stage zero it is the member.** -/
theorem linearImage_sameOn (h : ∀ s : ExtSimplex l, u s.1 = 0) :
    (M.linearImage A hI hA hu h₀ hc).SameOn M where
  dir s := by simp [linearImage, h s, h₀, ContinuousLinearMap.one_def]
  along s := by
    show (M.along s.1).comp (Ring.inverse (A (s.1, u s.1))) = M.along s.1
    rw [h s, h₀, Ring.inverse_one]
    exact ContinuousLinearMap.comp_id _
  height _ _ := rfl
  turn := funext fun ⟨s, t⟩ ↦ by
    show M.imageTurn A hI (s, t) = M.turn (s, t)
    have e : (⟨u s.1, hI _⟩ : I) = 0 := Subtype.ext (h s)
    rw [M.imageTurn_eq A hI h₀, e]
    split_ifs with ht
    · have h0 : t = 0 := Subtype.ext (le_antisymm (by linarith [h s] : (t : ℝ) ≤ 0) t.2.1)
      subst h0
      rw [M.turn_zero]
      simp [backTime, h₀, ContinuousLinearMap.one_def]
    · exact congrArg M.turn (Prod.ext rfl (by simp [onwardTime]))

/-- **Moved members agree** when the members, the maps and the stages do on the simplex. -/
theorem linearImage_congr {M' : Member k n l}
    {A' : (Fin (l + 1) → ℝ) × ℝ → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {u' : (Fin (l + 1) → ℝ) → ℝ} {hI' : ∀ y, u' y ∈ Icc (0 : ℝ) 1} {hA' : ContDiff ℝ ∞ A'}
    {hu' : ∀ w, IsUnit (A' w)} {h₀' : ∀ y, A' (y, 0) = 1} {hc' : ContDiff ℝ ∞ u'}
    (hM : M.SameOn M') (he : ∀ (s : ExtSimplex l) t, A (s.1, t) = A' (s.1, t))
    (hs : ∀ s : ExtSimplex l, u s.1 = u' s.1) :
    (M.linearImage A hI hA hu h₀ hc).SameOn (M'.linearImage A' hI' hA' hu' h₀' hc') where
  dir s := by simp [linearImage, he, hs, hM.dir]
  along s := by simp [linearImage, he, hs, hM.along]
  height := hM.height
  turn := funext fun ⟨s, t⟩ ↦ by
    simp [linearImage, imageTurn, hM.turn, hM.dir, he, hs]

/-- **Moves commute with maps of vertices.** -/
theorem linearImage_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    (M.linearImage A hI hA hu h₀ hc).spatial f =
      (M.spatial f).linearImage (fun w ↦ A (ExtSimplex.pushforward f w.1, w.2))
        (u := fun y ↦ u (ExtSimplex.pushforward f y)) (fun _ ↦ hI _)
        (hA.comp (((ExtSimplex.pushforward f).contDiff.comp contDiff_fst).prodMk contDiff_snd))
        (fun _ ↦ hu _) (fun _ ↦ h₀ _) (hc.comp (ExtSimplex.pushforward f).contDiff) :=
  rfl

end Member

namespace MemberFamily

variable {S : SSet.{0}} (E : MemberFamily k n S)
  (A : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) × ℝ →
    (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
  (hA : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (A z))
  (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) w, IsUnit (A z w))
  (h₀ : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y, A z (y, 0) = 1)
  (hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len) (t : ℝ),
    A (S.map φ z) (s.1, t) = A z ((ExtSimplex.map φ.unop.toOrderHom s).1, t))
  (u : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hI : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y, u z y ∈ Icc (0 : ℝ) 1)
  (hc : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (u z))
  (humap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len), u (S.map φ z) s.1 = u z (ExtSimplex.map φ.unop.toOrderHom s).1)

/-- **The family moved to natural stages of natural paths of linear maps.** -/
def linearImage : MemberFamily k n S where
  member z := (E.member z).linearImage (A z) (hI z) (hA z) (hu z) (h₀ z) (hc z)
  member_map φ z := by
    rw [Member.linearImage_spatial]
    exact Member.linearImage_congr _ _ _ _ _ _ _ (E.member_map φ z) (fun s t ↦ hAmap φ z s t)
      fun s ↦ humap φ z s

end MemberFamily

end TangleGeneral.Higher
