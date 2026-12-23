import Canon.TangleGeneral.Higher.Proofs.Meets.Cells
import Canon.TangleGeneral.Higher.Proofs.Meets.EndForm
import Canon.TangleGeneral.Higher.Proofs.Pairs.StartEnd

/-!
# The ends which are starts of the long boxes of a meet

The squeezed map carries the sheared plane of a frame of a meet to the plane of the frame scaled
by the diagonal factors.  So the start of a moved long box is the graph over these planes of the
model of the end in the product, framing and rows of the map, with the squeezed marks and the
labels of the paths back along the squeeze and then along the sheared paths, sheared by the
differential of this height after the moved orthogonal projection.  A tangle with these points,
marks and labels is this start.

## Main definitions

* `TangleGeneral.Higher.meetStartMap`, `meetStartProjection`: the planes and their projections.
* `TangleGeneral.Higher.meetStartHeight`: the height of the start.
* `TangleGeneral.Higher.meetStartTurn`: the paths of planes of its turns.

## Main results

* `TangleGeneral.Higher.mem_range_meetStartMap_iff`: **the planes.**
* `TangleGeneral.Higher.meetStartHeight_eq`: **the height is the model of the end.**
* `TangleGeneral.Higher.eq_boxStart_movingMark_app`: **the tangles which are these starts.**
* `TangleGeneral.Higher.eq_boxStart_meetBend_app`: those of the long boxes of a meet.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix HigherBord HigherTangle
open CobordismGeneral
open CobordismGeneral.Generation (cubeIndex)
open TangleGeneral.Labels (baseMap LabelledSimplex)
open TangleGeneral.Continuous
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

open StartChange (backTime onwardTime)

section Map

variable {k n : ℕ} {p : Fin (n + 2)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  (hp : (p : ℕ) ≤ n) (hone : ∃ i, g i = 1)

variable (p) in
/-- The map of the planes of the starts. -/
abbrev meetStartMap (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (squeezeLinear p (meetMap p hone D)).comp (D + (1 : ℝ) • shearOf p D)

variable (p) in
/-- The moved orthogonal projection onto the plane. -/
def meetStartProjection (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (meetStartMap p hone D).comp ((leftInverse (D + (1 : ℝ) • shearOf p D)).comp
    (Ring.inverse (squeezeLinear p (meetMap p hone D))))

/-- **The planes of the starts** are those of the frames scaled by the diagonal factors. -/
theorem mem_range_meetStartMap_iff {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hD : D ∈ meetFrames p g) (hinj : Function.Injective D) (y : Fin (k + (n + 1)) → ℝ) :
    y ∈ LinearMap.range (meetStartMap p hone D).toLinearMap ↔
      (fun r ↦ y r / squeezeScale p (meetMap p hone D) r) ∈ LinearMap.range D.toLinearMap := by
  set A := meetMap p hone D
  set D' := D + (1 : ℝ) • shearOf p D
  set W : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) := A.comp (axisShift A)
  obtain ⟨δ, hA⟩ := exists_isRowPositive_meetMap hone hD
  have hscale := fun r ↦ (hA.squeezeScale_pos r).ne'
  have hinj' : Function.Injective D' := injective_add_smul_shearOf hinj 1
  have hax : HasRowAxes p D' := by
    show HasRowAxes p (D + (1 : ℝ) • shearOf p D)
    rw [one_smul]
    exact hasRowAxes_add_shearOf hD.1
  have hWinj : Function.Injective (W.comp D') := by
    have hS : Function.Injective (squeezeLinear p A) := by
      simpa [zero_smul] using injective_segment_squeezeLinear hA (u := 1) ⟨zero_le_one, le_rfl⟩
    refine fun a b e ↦ hinj' (hS (funext fun r ↦ ?_))
    rw [squeezeLinear_apply, squeezeLinear_apply]
    exact congrArg (fun v : Fin (k + (n + 1)) → ℝ ↦ squeezeScale p A r * v r) e
  have hsingle : ∀ (i : Fin (k + (n + 1))) (c : ℝ), IsRow p i →
      (c • Pi.single i 1 : Fin (k + (n + 1)) → ℝ) ∈ LinearMap.range D'.toLinearMap :=
    fun i c hi ↦ Submodule.smul_mem _ c (hax i hi)
  -- the map and the shear carry the sheared plane into the plane
  have hle : LinearMap.range (W.comp D').toLinearMap ≤ LinearMap.range D.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    set w := axisShift A (D' v)
    have hw : w ∈ LinearMap.range D'.toLinearMap := by
      refine Submodule.add_mem _ ⟨v, rfl⟩ ?_
      exact hsingle _ _ (isRow_last p)
    have hoff : offRowPart p w ∈ LinearMap.range D'.toLinearMap := by
      have e : offRowPart p w = w - ∑ i, if IsRow p i then w i • Pi.single i (1 : ℝ) else 0 := by
        funext i
        rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single i (fun r _ hr ↦ ?_) (by simp)]
        · rw [offRowPart_apply]
          split_ifs <;> simp
        · split_ifs
          · simp [Pi.single_eq_of_ne hr.symm]
          · rfl
      rw [e]
      refine Submodule.sub_mem _ hw (Submodule.sum_mem _ fun i _ ↦ ?_)
      split_ifs with hi
      exacts [hsingle i _ hi, Submodule.zero_mem _]
    obtain ⟨u, hu⟩ := hoff
    have hrows : readRows p (D u) = 0 := by
      rw [← readRows_add_smul_shearOf (1 : ℝ) u]
      refine funext fun a ↦ ?_
      by_cases ha : HasRow p a
      · have hlt : k + (n + 1) + a - (p + 1) < k + (n + 1) := by
          have := Fin.le_def.1 ha.1
          omega
        have hr : IsRow p (⟨_, hlt⟩ : Fin (k + (n + 1))) := by
          have := Fin.le_def.1 ha.1
          have := ha.2
          exact ⟨by simp; omega, by simp; omega⟩
        rw [readRows_apply ha _ ⟨_, hlt⟩ (by have := Fin.le_def.1 ha.1; have := ha.2; simp; omega),
          show D' u = offRowPart p w from hu, offRowPart_apply, if_pos hr]
        rfl
      · exact readRows_of_not_hasRow ha _
    have hu' : D u = offRowPart p w := by
      rw [← hu]
      simp [D', shearOf, hrows]
    show A w ∈ _
    rw [show A w = D (meetFraming hone D (slopeCoords p w)) +
      meetMapFactor p hone D • offRowPart p w from rfl, ← hu']
    exact Submodule.add_mem _ ⟨_, rfl⟩ (Submodule.smul_mem _ _ ⟨u, rfl⟩)
  have heq : LinearMap.range (W.comp D').toLinearMap = LinearMap.range D.toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq hle (by
      rw [LinearMap.finrank_range_of_inj (f := (W.comp D').toLinearMap) hWinj,
        LinearMap.finrank_range_of_inj (f := D.toLinearMap) hinj])
  rw [← heq]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v, funext fun r ↦ ?_⟩
    show A (axisShift A (D' v)) r = squeezeLinear p A (D' v) r / _
    rw [squeezeLinear_apply, mul_div_cancel_left₀ _ (hscale r)]
  · rintro ⟨v, hv⟩
    refine ⟨v, funext fun r ↦ ?_⟩
    show squeezeLinear p A (D' v) r = _
    rw [squeezeLinear_apply, show A (axisShift A (D' v)) r = y r / squeezeScale p A r from
      congrFun hv r, mul_div_cancel₀ _ (hscale r)]

variable {L : SimplexCategoryᵒᵖ} (z : (meetFrameSet p g : SSet.{0}).obj L)

/-- **The height of the start**: the flat height before the squeezed map. -/
def meetStartHeight (q : (Fin (k + (n + 1)) → ℝ) × (Fin (L.unop.len + 1) → ℝ)) : ℝ :=
  flatHeight p (pairAxisProfile true fun _ ↦ 0)
    (Ring.inverse (squeezeLinear p (meetValue hone z q.2)) q.1, q.2)

/-- The squeezed map over the parameters is invertible. -/
theorem isUnit_squeezeLinear_meetValue (y : Fin (L.unop.len + 1) → ℝ) :
    IsUnit (squeezeLinear p (meetValue hone z y)) := by
  rw [← squeezePath_one]
  exact isUnit_squeezePath (exists_isRowPositive_meetValue hone z y).choose_spec 1

/-- It is smooth. -/
theorem contDiff_meetStartHeight : ContDiff ℝ ∞ (meetStartHeight hone z) := by
  have hS : ContDiff ℝ ∞ fun y ↦ squeezeLinear p (meetValue hone z y) :=
    contDiff_iff_contDiffAt.2 fun y ↦
      ContDiffAt.comp (g := squeezeLinear p) (f := meetValue hone z) y
        (contDiffAt_squeezeLinear (exists_isRowPositive_meetValue hone z y).choose_spec)
        (contDiff_meetValue hone z).contDiffAt
  have hinv : ContDiff ℝ ∞ fun y ↦ Ring.inverse (squeezeLinear p (meetValue hone z y)) :=
    contDiff_iff_contDiffAt.2 fun y ↦ by
      refine ContDiffAt.comp (g := Ring.inverse) y ?_ hS.contDiffAt
      rw [← (isUnit_squeezeLinear_meetValue hone z y).unit_spec]
      exact contDiffAt_ringInverse ℝ _
  exact (contDiff_flatHeight (contDiff_pairAxisProfile true contDiff_const)).comp
    (((hinv.comp contDiff_snd).clm_apply contDiff_fst).prodMk contDiff_snd)

omit [Finite ι] hone z in
include hp in
/-- The flat height before a squeezed map of a framing is the model of its end. -/
theorem flatHeight_inverse_squeezeLinear {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δ : ℝ}
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) p 1 D L z) (hδ : 0 < δ) {l : ℕ}
    (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ) (x : Fin (k + (n + 1)) → ℝ) (u : Fin (l + 1) → ℝ) :
    let x' : Fin (k + (n + 1)) → ℝ := fun r ↦ x r / squeezeScale p (meetLinear p D L δ) r
    let P := meetEndFraming D L
    let B := dualRows (slopeMatrix p 1) P
    let w := x' - (P * B) *ᵥ x'
    flatHeight p μ (Ring.inverse (squeezeLinear p (meetLinear p D L δ)) x, u) =
      μ (x (Fin.last (k + n)), u) + 6 * ((n : ℝ) + 2) / 2 *
        (w ⬝ᵥ meetEndProduct D L δ *ᵥ w - (3 * ((n : ℝ) + 2))⁻¹ *
          (B *ᵥ x' ⬝ᵥ B *ᵥ x' -
            (B *ᵥ x') (Fin.last (p : ℕ)) * (B *ᵥ x') (Fin.last (p : ℕ)))) := by
  intro x' P B w
  have hA := isRowPositive_meetLinear h1 hδ
  have hS : IsUnit (squeezeLinear p (meetLinear p D L δ)) := by
    rw [← squeezePath_one]
    exact isUnit_squeezePath hA 1
  set y := Ring.inverse (squeezeLinear p (meetLinear p D L δ)) x
  have hy : squeezeLinear p (meetLinear p D L δ) y = x :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hS) x
  have hx : shearedMap D L δ y = x' := funext fun r ↦ by
    have e := squeezeLinear_apply (p := p) (A := meetLinear p D L δ) y r
    rw [hy] at e
    show meetLinear p D L δ (axisShift (meetLinear p D L δ) y) r = x r / _
    rw [e, mul_div_cancel_left₀ _ (hA.squeezeScale_pos r).ne']
  have hlast : y (Fin.last (k + n)) = x (Fin.last (k + n)) := by
    rw [← hy, squeezeLinear_last hA]
  have key := meetEndForm_eq_flatHeight hp h1 hδ μ y u
  simp only [hx] at key
  rw [← hlast]
  exact key

include hp in
/-- **The height is the model of the end**: the profile at the axis and the form of the framing,
rows and product of the map, before the diagonal factors. -/
theorem meetStartHeight_eq (s : ExtSimplex L.unop.len) (x : Fin (k + (n + 1)) → ℝ) :
    let D := startDir (smoothPoint z s).1
    let x' : Fin (k + (n + 1)) → ℝ := fun r ↦ x r / squeezeScale p (meetMap p hone D) r
    let P := meetEndFraming D (meetFraming hone D)
    let B := dualRows (slopeMatrix p 1) P
    let w := x' - (P * B) *ᵥ x'
    meetStartHeight hone z (x, s.1) = pairAxisProfile true (fun _ ↦ 0)
        (x (Fin.last (k + n)), s.1) + 6 * ((n : ℝ) + 2) / 2 *
      (w ⬝ᵥ meetEndProduct D (meetFraming (p := p) hone D) (meetMapFactor p hone D) *ᵥ w -
        (3 * ((n : ℝ) + 2))⁻¹ *
          (B *ᵥ x' ⬝ᵥ B *ᵥ x' -
            (B *ᵥ x') (Fin.last (p : ℕ)) * (B *ᵥ x') (Fin.last (p : ℕ)))) := by
  intro D x' P B w
  obtain ⟨hL, hδ, -⟩ := meetMap_spec hone (smoothPoint z s).2
  obtain ⟨a, ha⟩ := id hone
  refine Eq.trans ?_ (flatHeight_inverse_squeezeLinear hp (ha ▸ hL a) hδ _ x s.1)
  rw [meetStartHeight, meetValue_eq]
  rfl

/-- **The paths of planes of the turns**: back along the squeeze, then along the sheared path. -/
def meetStartTurn (f : {f : CapFrames k (n + 1) // startDir f ∈ meetFrames p g}) (t : I) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 2)) → ℝ) :=
  if 2 * (t : ℝ) ≤ 1 then
    (horizontalIncl k (n + 1)).comp
      ((squeezePath p (meetMap p hone (startDir f.1)) (backTime 1 t : ℝ)).comp
        (startDir f.1 + (1 : ℝ) • shearOf p (startDir f.1)))
  else (rowShear p).restartFrame ((1, ⟨f.1, f.2.1⟩), onwardTime 1 t)

/-- The member which a start is. -/
abbrev meetStartMember : Member k (n + 1) L.unop.len :=
  (meetMovingFamily p hone).member
    ((SSet.ι₀ : (meetFrameSet p g : SSet.{0}) ⟶ (meetFrameSet p g : SSet.{0}) ⊗ Δ[1]).app L z)

omit [Finite ι] in
/-- The plane of the flat member which is moved. -/
theorem dir_flatStartMember (s : ExtSimplex L.unop.len) :
    ((movingFamily (meetInclusion p g) true).member
        ((SSet.ι₀ : (meetFrameSet p g : SSet.{0}) ⟶ (meetFrameSet p g : SSet.{0}) ⊗ Δ[1]).app L
          z)).dir s.1 =
      startDir (smoothPoint z s).1 + (1 : ℝ) • shearOf p (startDir (smoothPoint z s).1) := by
  show frameDir ((shearedFrames p).app L ((meetInclusion p g).app L z)).1 s.1 = _
  unfold frameDir
  rw [toSimplex_val]
  exact ((rowShear p).startDir_map _ s).trans rfl

/-- Its planes are those of the starts. -/
theorem dir_meetStartMember (s : ExtSimplex L.unop.len) :
    (meetStartMember hone z).dir s.1 = meetStartMap p hone (startDir (smoothPoint z s).1) := by
  refine Eq.trans ?_ (congrArg
    ((squeezeLinear p (meetMap p hone (startDir (smoothPoint z s).1))).comp ·)
    (dir_flatStartMember z s))
  rw [← squeezePath_one (p := p) (meetMap p hone _), ← meetValue_eq]
  rfl

/-- Its height is that of the start. -/
theorem height_meetStartMember (x : Fin (n + 2) → ℝ) (s : ExtSimplex L.unop.len) :
    (meetStartMember hone z).height (x, s.1) =
      meetStartHeight hone z ((meetStartMember hone z).dir s.1 x, s.1) := by
  set M₀ := (movingFamily (meetInclusion p g) true).member
    ((SSet.ι₀ : (meetFrameSet p g : SSet.{0}) ⟶ (meetFrameSet p g : SSet.{0}) ⊗ Δ[1]).app L z)
  have e : Ring.inverse (squeezeLinear p (meetValue hone z s.1))
      (squeezePath p (meetValue hone z s.1) 1 (M₀.dir s.1 x)) = M₀.dir s.1 x := by
    rw [squeezePath_one]
    exact DFunLike.congr_fun
      (Ring.inverse_mul_cancel _ (isUnit_squeezeLinear_meetValue hone z s.1)) _
  have hT : bendTime ((SSet.ι₀ : (meetFrameSet p g : SSet.{0}) ⟶
      (meetFrameSet p g : SSet.{0}) ⊗ Δ[1]).app L z) s.1 = 0 :=
    (bendTime_of_const (y := (SSet.ι₀ : (meetFrameSet p g : SSet.{0}) ⟶
      (meetFrameSet p g : SSet.{0}) ⊗ Δ[1]).app L z) (e := 0) (fun _ ↦ rfl) s).trans (by simp)
  have hh : (meetStartMember hone z).height = M₀.height := rfl
  have hd : (meetStartMember hone z).dir s.1 =
      (squeezePath p (meetValue hone z s.1) 1).comp (M₀.dir s.1) := rfl
  rw [hh, hd, (isFlatBirth_movingFamily (meetInclusion p g) true _).height_eq x s, meetStartHeight,
    ContinuousLinearMap.comp_apply, e]
  simp only [flatHeight, pairAxisProfile]
  exact congrArg (fun T ↦ CobordismLow.Sites.pairProfile T _ + _) hT

/-- Its projections are those of the starts. -/
theorem dir_comp_along_meetStartMember (s : ExtSimplex L.unop.len) :
    ((meetStartMember hone z).dir s.1).comp ((meetStartMember hone z).along s.1) =
      meetStartProjection p hone (startDir (smoothPoint z s).1) := by
  have h : (meetStartMember hone z).along s.1 =
      (leftInverse (((movingFamily (meetInclusion p g) true).member
        ((SSet.ι₀ : (meetFrameSet p g : SSet.{0}) ⟶ (meetFrameSet p g : SSet.{0}) ⊗ Δ[1]).app L
          z)).dir (toSimplex s.1).1)).comp
        (Ring.inverse (squeezePath p (meetValue hone z s.1) 1)) := rfl
  rw [dir_meetStartMember, h, toSimplex_val, dir_flatStartMember, squeezePath_one, meetValue_eq]
  rfl

set_option maxRecDepth 1000 in
/-- Its turns are those of the starts. -/
theorem turn_meetStartMember (s : ExtSimplex L.unop.len) (t : I) :
    (meetStartMember hone z).turn (s, t) = meetStartTurn hone (smoothPoint z s) t := by
  set M₀ := (movingFamily (meetInclusion p g) true).member
    ((SSet.ι₀ : (meetFrameSet p g : SSet.{0}) ⟶ (meetFrameSet p g : SSet.{0}) ⊗ Δ[1]).app L z)
  have h : (meetStartMember hone z).turn =
      M₀.imageTurn (fun q ↦ squeezePath p (meetValue hone z q.1) q.2)
        (u := fun _ ↦ 1) fun _ ↦ ⟨zero_le_one, le_rfl⟩ := rfl
  rw [h]
  refine (M₀.imageTurn_eq _ _ (fun _ ↦ squeezePath_zero _) s t).trans ?_
  rw [meetStartTurn]
  refine ite_congr rfl (fun _ ↦ ?_) fun _ ↦ rfl
  rw [dir_flatStartMember, meetValue_eq]
  rfl

end Map

section Start

variable {k m : ℕ} {p : Fin (m + 2)}
  {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The value at a slot of the start of long boxes with moving marks: the member at time zero over
the intervals of the start. -/
theorem exists_boxStart_movingMark_app_eq {T : SSet.{0}}
    (E : MemberFamily k (m + 1) (T ⊗ Δ[1] : SSet.{0}))
    (hE : E.IsPlacedOver (fun l ↦ longIntervals (k + m) l)
      (𝟙 (HigherCat.representable.{0} (cubeIndex (k + m + 2)))))
    (γ : (T ⊗ Δ[1] : SSet.{0}) ⟶
      ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop (Mark k (m + 1)))
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) ⋙
      tensorRight T).obj K).obj L) :
    ∃ h : (E.member ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L z.2)).sheet.IsPlaced
        (startIntervals z.1.down),
      ((boxStart (movingMark (k := k) (n := m + 2)
          (E.toTang (fun f i ↦ longIntervals_spatial f i) hE) γ)).app K).app L z =
        movingValue (γ.app L ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L z.2))
          (((Labels.ofTang 0 k (m + 2)).app K).app L
            ((E.member ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L z.2)).sheet.tangle h)) := by
  let e : HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)) = cubeIndex (k + m + 2) :=
    cellIndex_eq_cubeIndex (k + m + 2)
  let z' := ((Functor.whiskerRight (eqToHom (congrArg HigherCat.representable.{0} e))
    (tensorRight T)).app K).app L z
  have hI : (fun i ↦ (longIntervals (k + m) L.unop.len i).reindex (z'.1.down i).toOrderHom) =
      startIntervals z.1.down := funext fun i ↦ by rw [eqToHom_app_fst e z i]
  have hu : z'.2 = z.2 := eqToHom_app_snd e z
  have key : ∀ u, u = z.2 → ∀ (J : ∀ i, IntSimplex (K.unop i).len L.unop.len),
      J = startIntervals z.1.down →
      ∀ h₁ : (E.member ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L u)).sheet.IsPlaced J,
      ∃ h : (E.member ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L z.2)).sheet.IsPlaced
          (startIntervals z.1.down),
        movingValue (γ.app L ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L u))
            (((Labels.ofTang 0 k (m + 2)).app K).app L
              ((E.member ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L u)).sheet.tangle h₁)) =
          movingValue (γ.app L ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L z.2))
            (((Labels.ofTang 0 k (m + 2)).app K).app L
              ((E.member ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L z.2)).sheet.tangle h)) := by
    rintro u rfl J rfl h₁
    exact ⟨h₁, rfl⟩
  obtain ⟨h, hh⟩ := key _ hu _ hI (hE z'.1 ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L z'.2))
  exact ⟨h, Eq.trans rfl hh⟩

section Family

variable {ι : Type*} [Finite ι] {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hp : (p : ℕ) ≤ m) (hone : ∃ a, g a = 1) {T : SSet.{0}} (π : T ⟶ (meetFrameSet p g : SSet.{0}))
  {E : MemberFamily k (m + 1) (T ⊗ Δ[1] : SSet.{0})}
  (hE : E.IsPlacedOver (fun l ↦ longIntervals (k + m) l)
    (𝟙 (HigherCat.representable.{0} (cubeIndex (k + m + 2)))))
  (hmember : ∀ {L : SimplexCategoryᵒᵖ} (u : T.obj L),
    E.member ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L u) = meetStartMember hone (π.app L u))
  (γ : (T ⊗ Δ[1] : SSet.{0}) ⟶
    ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop (Mark k (m + 1)))

include hmember in
/-- **The tangles which are starts of long boxes over the parameters of a meet**, when these are
those of the meet at time zero: those with the intervals of the start, the points of the graph of
its height over its planes, the given marks and the sheared planes of its turns. -/
theorem eq_boxStart_movingMark_app
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) ⋙
      tensorRight T).obj K).obj L)
    (τ : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj K).obj L)
    (hI : τ.I = startIntervals z.1.down)
    (hM : ∀ x : Total 0 (k + (m + 2)) L.unop.len, x ∈ τ.M ↔ x.2 ∈ boxFamily τ.I ∧
      (fun r ↦ horizontal k (m + 1) x.2.1 r /
          squeezeScale p (meetMap p hone (startDir (smoothPoint (π.app L z.2) x.2.2).1)) r) ∈
        LinearMap.range (startDir (smoothPoint (π.app L z.2) x.2.2).1).toLinearMap ∧
      x.2.1 (Fin.last (k + (m + 1))) =
        meetStartHeight hone (π.app L z.2) (horizontal k (m + 1) x.2.1, x.2.2.1))
    (hmark : ∀ q, (τ.label q).1.1.2 = (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from
      γ.app L ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L z.2)) q.1.2)
    (hturn : ∀ q (t : I),
      let y : Fin (k + (m + 1)) → ℝ := horizontal k (m + 1) fun i ↦ q.1.1 (Sum.inr i)
      ((τ.label q).1.2 t).toSubmodule = (LinearMap.range ((euclidVectorL (k + (m + 2))).comp
        ((lineShear (fderiv ℝ (fun y ↦ meetStartHeight hone (π.app L z.2) (y, q.1.2.1)) y)
          (meetStartProjection p hone (startDir (smoothPoint (π.app L z.2) q.1.2).1)) t).comp
            (meetStartTurn hone (smoothPoint (π.app L z.2) q.1.2) t))).toLinearMap)ᗮ) :
    τ = ((boxStart (movingMark (k := k) (n := m + 2)
      (E.toTang (fun f i ↦ longIntervals_spatial f i) hE) γ)).app K).app L z := by
  obtain ⟨hplaced, hval⟩ := exists_boxStart_movingMark_app_eq E hE γ z
  refine Eq.trans ?_ hval.symm
  obtain ⟨hplaced', e⟩ : ∃ h : (meetStartMember hone (π.app L z.2)).sheet.IsPlaced
      (startIntervals z.1.down),
      (E.member ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L z.2)).sheet.tangle hplaced =
        (meetStartMember hone (π.app L z.2)).sheet.tangle h := by
    generalize hM' : E.member ((SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app L z.2) = M at hplaced
    obtain rfl := hM'.symm.trans (hmember z.2)
    exact ⟨hplaced, rfl⟩
  rw [e]
  refine (meetStartMember hone (π.app L z.2)).eq_movingValue_tangle hplaced' _
    (contDiff_meetStartHeight hone (π.app L z.2)) (height_meetStartMember hone (π.app L z.2))
    (dir_comp_along_meetStartMember hone (π.app L z.2))
    (fun s ↦ congrArg (fun A ↦ LinearMap.range (ContinuousLinearMap.toLinearMap A))
      (dir_meetStartMember hone (π.app L z.2) s))
    (fun s t ↦ congrArg (fun A ↦ LinearMap.range (ContinuousLinearMap.toLinearMap A))
      (turn_meetStartMember hone (π.app L z.2) s t)) τ hI (fun x ↦ ?_) hmark hturn
  rw [hM, mem_range_meetStartMap_iff hone (smoothPoint (π.app L z.2) x.2.2).2
    (injective_of_horizontalIncl
      (horizontalIncl_comp_startDir (smoothPoint (π.app L z.2) x.2.2).1 ▸
        (smoothPoint (π.app L z.2) x.2.2).1.2.1 0))]

end Family

variable {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {S : Finset ℕ}
  (hp : (p : ℕ) ≤ m) (hone : ∃ i : S, g i = 1) (v : Mark k (m + 1))

/-- **The tangles which are starts of the long boxes of a meet**: those with the intervals of the
start, the points of the graph of its height over its planes, the squeezed marks and the sheared
planes of its turns. -/
theorem eq_boxStart_meetBend_app
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) ⋙
      tensorRight (meetParameters p g S)).obj K).obj L)
    (τ : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj K).obj L)
    (hI : τ.I = startIntervals z.1.down)
    (hM : ∀ x : Total 0 (k + (m + 2)) L.unop.len, x ∈ τ.M ↔ x.2 ∈ boxFamily τ.I ∧
      (fun r ↦ horizontal k (m + 1) x.2.1 r /
          squeezeScale p (meetMap p hone (startDir (smoothPoint z.2 x.2.2).1)) r) ∈
        LinearMap.range (startDir (smoothPoint z.2 x.2.2).1).toLinearMap ∧
      x.2.1 (Fin.last (k + (m + 1))) =
        meetStartHeight hone z.2 (horizontal k (m + 1) x.2.1, x.2.2.1))
    (hmark : ∀ q, (τ.label q).1.1.2 =
      squeezeMark p (meetMap p hone (startDir (smoothPoint z.2 q.1.2).1)) v)
    (hturn : ∀ q (t : I),
      let y : Fin (k + (m + 1)) → ℝ := horizontal k (m + 1) fun i ↦ q.1.1 (Sum.inr i)
      ((τ.label q).1.2 t).toSubmodule = (LinearMap.range ((euclidVectorL (k + (m + 2))).comp
        ((lineShear (fderiv ℝ (fun y ↦ meetStartHeight hone z.2 (y, q.1.2.1)) y)
          (meetStartProjection p hone (startDir (smoothPoint z.2 q.1.2).1)) t).comp
            (meetStartTurn hone (smoothPoint z.2 q.1.2) t))).toLinearMap)ᗮ) :
    τ = ((boxStart (meetBend hone v)).app K).app L z :=
  eq_boxStart_movingMark_app hone (𝟙 _) (isPlacedOver_meetMovingFamily hone)
    (fun _ ↦ rfl) (CartesianMonoidalCategory.fst _ _ ≫ meetMarks hone v) z τ hI hM
    (fun q ↦ (hmark q).trans (meetMarks_apply hone z.2 v q.1.2).symm) hturn

end Start

end TangleGeneral.Higher
