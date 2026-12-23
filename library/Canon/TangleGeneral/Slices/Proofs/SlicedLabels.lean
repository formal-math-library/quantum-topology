import Canon.TangleGeneral.Slices.Proofs.Planes
import Canon.TangleGeneral.Labels.Proofs.PathsTo

/-!
# Labels of sliced tangles

The slice of a framed tangle without critical points of the last time carries at every point the
normal plane `Q` of the slice and a path from `Q`, read in the space one dimension up, to the base
plane: this is its label, lying over `Q`.  A framing gives such a label by first following the
track of straightening from the straightened plane and then the framing.

## Main definitions

* `TangleGeneral.Slices.SlicedLabels ι B`, `slicedPlane`: the labels and their planes.
* `TangleGeneral.Slices.prependTrack`: paths with a part of a track before them.
* `TangleGeneral.Slices.sliceLabel`: the label of a framing path with regular start.
* `TangleGeneral.Slices.delayLabel`: the homotopy over the planes from waiting to nothing.

## Main results

* `TangleGeneral.Slices.sliceLabel_include`: the label of a product is the waiting label.
-/

open Module ContinuousLinearMap HigherTangle unitInterval

noncomputable section

namespace TangleGeneral.Slices

section Prepend

variable {X : Type*} [TopologicalSpace X] {G : Type*} [TopologicalSpace G]

/-- The path that follows a track from the time `1 - u` to `1` and then the path. -/
def prependTrack (γ : C(X × I, G)) (S : C(X × I, G)) (h : ∀ x, S (x, 1) = γ (x, 0)) :
    C((I × X) × I, G) where
  toFun w :=
    if (w.2 : ℝ) ≤ (w.1.1 : ℝ) / 2 then
      S (w.1.2, Set.projIcc 0 1 zero_le_one (1 - w.1.1 + 2 * w.2))
    else γ (w.1.2, Set.projIcc 0 1 zero_le_one ((2 * w.2 - w.1.1) / (2 - w.1.1)))
  continuous_toFun := by
    have hX : Continuous fun w : (I × X) × I ↦ w.1.2 := continuous_snd.comp continuous_fst
    have hu : Continuous fun w : (I × X) × I ↦ (w.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have ht : Continuous fun w : (I × X) × I ↦ (w.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine Continuous.if_le (S.continuous.comp (hX.prodMk ?_)) (γ.continuous.comp (hX.prodMk ?_))
      ht (hu.div_const 2) fun w hw ↦ ?_
    · exact continuous_projIcc.comp ((continuous_const.sub hu).add (continuous_const.mul ht))
    · refine continuous_projIcc.comp (((continuous_const.mul ht).sub hu).div
        (continuous_const.sub hu) fun w ↦ ?_)
      have := w.1.1.2.2
      linarith
    · have h1 : (1 : ℝ) - w.1.1 + 2 * w.2 = 1 := by rw [hw]; ring
      have h0 : 2 * (w.2 : ℝ) - w.1.1 = 0 := by rw [hw]; ring
      change S (w.1.2, Set.projIcc 0 1 zero_le_one (1 - w.1.1 + 2 * w.2)) =
        γ (w.1.2, Set.projIcc 0 1 zero_le_one ((2 * w.2 - w.1.1) / (2 - w.1.1)))
      rw [h1, h0, zero_div, Set.projIcc_right, Set.projIcc_left]
      exact h _

variable {γ : C(X × I, G)} {S : C(X × I, G)} (h : ∀ x, S (x, 1) = γ (x, 0))

/-- The new path starts at the track. -/
theorem prependTrack_start (u : I) (x : X) : prependTrack γ S h ((u, x), 0) = S (x, σ u) := by
  have hu : ((0 : I) : ℝ) ≤ (u : ℝ) / 2 := by
    rw [Set.Icc.coe_zero]
    linarith [u.2.1]
  refine (if_pos hu).trans (congrArg (fun t ↦ S (x, t)) ?_)
  rw [Set.Icc.coe_zero, mul_zero, add_zero, ← coe_symm_eq, Set.projIcc_val]

/-- The new path ends as the path. -/
theorem prependTrack_end (u : I) (x : X) : prependTrack γ S h ((u, x), 1) = γ (x, 1) := by
  have hu : ¬((1 : I) : ℝ) ≤ (u : ℝ) / 2 := by
    rw [Set.Icc.coe_one]
    linarith [u.2.2]
  refine (if_neg hu).trans (congrArg (fun t ↦ γ (x, t)) ?_)
  rw [Set.Icc.coe_one, mul_one, div_self (by linarith [u.2.2]), Set.projIcc_right]
  rfl

/-- With no track before it the path is itself. -/
theorem prependTrack_zero (x : X) (t : I) : prependTrack γ S h ((0, x), t) = γ (x, t) := by
  change (if _ then _ else _) = _
  split_ifs with ht
  · obtain rfl : t = 0 := Subtype.ext (le_antisymm (by simpa using ht) t.2.1)
    simp [h]
  · simp

end Prepend

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ}

/-- The labels of sliced tangles: a plane of the hyperplane and a path of planes from it to the
base plane `B`. -/
abbrev SlicedLabels (ι : F →ₗᵢ[ℝ] E) (B : RealGrassmannian d E) : Type _ :=
  {z : RealGrassmannian d F × C(I, RealGrassmannian d E) //
    z.2 0 = includePlane ι z.1 ∧ z.2 1 = B}

/-- A label lies over its plane. -/
def slicedPlane (ι : F →ₗᵢ[ℝ] E) (B : RealGrassmannian d E) :
    C(SlicedLabels ι B, RealGrassmannian d F) where
  toFun z := z.1.1
  continuous_toFun := continuous_fst.comp continuous_subtype_val

/-- The label with the constant path. -/
def baseLabel (ι : F →ₗᵢ[ℝ] E) {B : RealGrassmannian d E} (Q : RealGrassmannian d F)
    (hQ : includePlane ι Q = B) : SlicedLabels ι B :=
  ⟨(Q, ContinuousMap.const I B), hQ.symm, rfl⟩

variable {ι : F →ₗᵢ[ℝ] E} {u : E} {B : RealGrassmannian d E}

/-- Paths of planes to the base plane with a regular start, with their start remembered. -/
abbrev RegularPaths (u : E) (B : RealGrassmannian d E) : Type _ :=
  {z : RegularPlane d u × C(I, RealGrassmannian d E) // z.2 0 = z.1.1 ∧ z.2 1 = B}

/-- The paths of regular paths, as one map. -/
def regularPath (u : E) (B : RealGrassmannian d E) :
    C(RegularPaths u B × I, RealGrassmannian d E) where
  toFun p := p.1.1.2 p.2
  continuous_toFun :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).eval continuous_snd

/-- The tracks of straightening of the starts of regular paths. -/
def startTrack (u : E) (B : RealGrassmannian d E) :
    C(RegularPaths u B × I, RealGrassmannian d E) :=
  (straightTrack u).comp ⟨fun p ↦ (p.1.1.1, p.2),
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩

/-- The track of the start ends where the path starts. -/
theorem startTrack_one (z : RegularPaths u B) : startTrack u B (z, 1) = regularPath u B (z, 0) :=
  (straightTrack_one u z.1.1).trans z.2.1.symm

/-- The framing path of a tangle straightened by the factor `1 - v`. -/
def straightPath (u : E) (B : RealGrassmannian d E) :
    C((I × RegularPaths u B) × I, RealGrassmannian d E) :=
  prependTrack (regularPath u B) (startTrack u B) startTrack_one

/-- The straightened path starts at the plane of the straightened tangle. -/
theorem straightPath_start (v : I) (z : RegularPaths u B) :
    straightPath u B ((v, z), 0) = straightTrack u (z.1.1, σ v) :=
  prependTrack_start _ v z

/-- The straightened path ends at the base plane. -/
theorem straightPath_end (v : I) (z : RegularPaths u B) : straightPath u B ((v, z), 1) = B :=
  (prependTrack_end _ v z).trans z.2.2

/-- Without straightening it is the path. -/
theorem straightPath_zero (z : RegularPaths u B) (t : I) :
    straightPath u B ((0, z), t) = z.1.2 t :=
  prependTrack_zero _ z t

/-- **The label of a framing path with regular start**: the normal plane of the slice and the
path of the straightened tangle. -/
def sliceLabel (hι : Set.range ι = {x | inner ℝ u x = 0}) (hn : ‖u‖ = 1) :
    C(RegularPaths u B, SlicedLabels ι B) where
  toFun z := ⟨(levelPlane hι hn z.1.1, ((straightPath u B).curry (1, z))), by
    refine ⟨?_, straightPath_end 1 z⟩
    change straightPath u B ((1, z), 0) = _
    rw [straightPath_start, symm_one, straightTrack_zero, includePlane_levelPlane hι hn]⟩
  continuous_toFun := continuous_induced_rng.2 (((levelPlane hι hn).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      ((straightPath u B).curry.continuous.comp
        (continuous_const.prodMk continuous_id)))

/-- The paths of labels, as one map. -/
def labelPath (ι : F →ₗᵢ[ℝ] E) (B : RealGrassmannian d E) :
    C(SlicedLabels ι B × I, RealGrassmannian d E) where
  toFun p := p.1.1.2 p.2
  continuous_toFun :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).eval continuous_snd

/-- Waiting at the start: the constant track at the start of a label. -/
def waitTrack (ι : F →ₗᵢ[ℝ] E) (B : RealGrassmannian d E) :
    C(SlicedLabels ι B × I, RealGrassmannian d E) :=
  (labelPath ι B).comp ⟨fun p ↦ (p.1, 0), continuous_fst.prodMk continuous_const⟩

/-- The waiting track ends where the label starts. -/
theorem waitTrack_one (ι : F →ₗᵢ[ℝ] E) (B : RealGrassmannian d E) (z : SlicedLabels ι B) :
    waitTrack ι B (z, 1) = labelPath ι B (z, 0) :=
  rfl

/-- The homotopy over the planes from a label waiting for half the time at its start to the
label. -/
def delayLabel (ι : F →ₗᵢ[ℝ] E) (B : RealGrassmannian d E) :
    C(I × SlicedLabels ι B, SlicedLabels ι B) where
  toFun w := ⟨(w.2.1.1,
      (prependTrack (labelPath ι B) (waitTrack ι B) (waitTrack_one ι B)).curry (σ w.1, w.2)),
    (prependTrack_start (waitTrack_one ι B) _ _).trans w.2.2.1,
    (prependTrack_end (waitTrack_one ι B) _ _).trans w.2.2.2⟩
  continuous_toFun := continuous_induced_rng.2
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
    ((prependTrack (labelPath ι B) (waitTrack ι B) (waitTrack_one ι B)).curry.continuous.comp
      ((continuous_symm.comp continuous_fst).prodMk continuous_snd)))

/-- Waiting keeps the plane. -/
@[simp]
theorem slicedPlane_delayLabel (v : I) (z : SlicedLabels ι B) :
    slicedPlane ι B (delayLabel ι B (v, z)) = slicedPlane ι B z :=
  rfl

/-- At the end of the homotopy nothing waits. -/
theorem delayLabel_one (z : SlicedLabels ι B) : delayLabel ι B (1, z) = z := by
  refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_))
  change prependTrack (labelPath ι B) (waitTrack ι B) (waitTrack_one ι B) ((σ 1, z), t) = _
  rw [symm_one, prependTrack_zero]
  rfl

/-- A label as a regular path: the path of the product with the slice. -/
def toRegularPath (hι : Set.range ι = {x | inner ℝ u x = 0}) (hn : ‖u‖ = 1) :
    C(SlicedLabels ι B, RegularPaths u B) where
  toFun z := ⟨(⟨includePlane ι z.1.1,
    apply_ne_self_of_apply_eq_zero hn (includePlane_apply_normal hι _)⟩, z.1.2), z.2⟩
  continuous_toFun := continuous_induced_rng.2 (Continuous.prodMk
    (continuous_induced_rng.2 ((includePlane ι).continuous.comp
      (continuous_fst.comp continuous_subtype_val)))
    (continuous_snd.comp continuous_subtype_val))

/-- **The label of the product with a slice is the label waiting for half the time**, so it is
homotopic to the label over the planes. -/
theorem sliceLabel_include (hι : Set.range ι = {x | inner ℝ u x = 0}) (hn : ‖u‖ = 1)
    (z : SlicedLabels ι B) :
    sliceLabel hι hn (toRegularPath hι hn z) = delayLabel ι B (0, z) := by
  refine Subtype.ext (Prod.ext (levelPlane_includePlane hι hn _) (ContinuousMap.ext fun t ↦ ?_))
  change straightPath u B ((1, toRegularPath hι hn z), t) =
    prependTrack (labelPath ι B) (waitTrack ι B) (waitTrack_one ι B) ((σ 0, z), t)
  rw [symm_zero]
  change (if _ then _ else _) = (if _ then _ else _)
  split_ifs
  · exact (slidePlane_of_apply_eq_zero _ (includePlane_apply_normal hι _) _).trans z.2.1.symm
  · rfl

end TangleGeneral.Slices
