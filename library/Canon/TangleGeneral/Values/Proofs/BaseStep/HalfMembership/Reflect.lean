import Canon.TangleGeneral.Labels.Proofs.Reflect
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandTriangle
import Canon.TangleGeneral.Values.Proofs.Mirror.Shapes

/-!
# The halves of the boundary sphere exchanged by the last reflection

The reflection in the last coordinate of the sphere carries the tangles labelled in the half below
to those labelled in the half above, read backwards in that direction.  It carries the lower half
of the split sphere to the upper one and keeps the triangle in the band, as the equation of the
sphere is even and its windows are symmetric.

## Main definitions

* `TangleGeneral.Values.poleReflect`: the reflection of the labels.
* `TangleGeneral.Values.halfReflect`, `bandReflect`: the maps of tangles.

## Main results

* `TangleGeneral.Values.reflect_sphereSimplex`: spheres go to spheres.
* `TangleGeneral.Values.halfReflect_lowerElement`, `bandReflect_triangleElement`: the values.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle TangleGeneral.Labels
open TangleGeneral.Local
open CobordismLow.DimensionTwo (DualPart.cellIndex)

noncomputable section

namespace TangleGeneral.Values

variable (c m : ℕ)

/-- The last coordinate of the sphere in the boxes. -/
abbrev lastAxis : Fin (c + 1 + m) :=
  sphereAxis c (Fin.last m)

/-- The reflection of the sphere in its last coordinate. -/
def reflectPole : C(RadiusSphere m, RadiusSphere m) where
  toFun v := ⟨reflectCoord (Fin.last m) v.1, mem_sphere_zero_iff_norm.2
    (((reflectCoord (Fin.last m)).norm_map v.1).trans (norm_eq_of_mem_sphere v))⟩
  continuous_toFun :=
    ((reflectCoord (Fin.last m)).continuous.comp continuous_subtype_val).subtype_mk _

variable {c m}

/-- The space of the sphere is kept by the reflection. -/
theorem reflectCoord_radiusEmbed (v : EuclideanSpace ℝ (Fin (m + 1))) :
    reflectCoord (Sum.inr (lastAxis c m)) (radiusEmbed c m v) =
      radiusEmbed c m (reflectCoord (Fin.last m) v) := by
  refine PiLp.ext fun x ↦ ?_
  rcases x with i | j
  · exact i.elim0
  rw [reflectCoord_apply]
  rcases lt_or_ge (j : ℕ) c with h | h
  · simp [radiusEmbed_of_lt c m _ j h]
  · obtain ⟨k, rfl⟩ := exists_sphereAxis h
    have hk : (Sum.inr (sphereAxis c k) : Fin 0 ⊕ Fin (c + 1 + m)) = Sum.inr (lastAxis c m) ↔
        k = Fin.last m := by simp [sphereAxis, Fin.ext_iff]
    rw [show Sum.inr (sphereAxis c k) = radiusIndex c m k from rfl, radiusEmbed_radiusIndex,
      radiusEmbed_radiusIndex, reflectCoord_apply]
    exact if_congr hk rfl rfl

/-- So are the planes at its points. -/
theorem spherePlane_reflectPole (v : RadiusSphere m) :
    spherePlane c m (reflectPole m v) = reflectPlane (lastAxis c m) (spherePlane c m v) := by
  refine RealGrassmannian.eq_of_toSubmodule_eq ?_
  rw [toSubmodule_reflectPlane, toSubmodule_spherePlane, toSubmodule_spherePlane,
    Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine congrArg₂ (· ⊔ ·) (le_antisymm (fun w hw ↦ ?_) ?_)
    (congrArg (fun u ↦ ℝ ∙ u) (reflectCoord_radiusEmbed v.1).symm)
  · refine ⟨reflectCoord (Sum.inr (lastAxis c m)) w, fun k ↦ ?_, reflectCoord_reflectCoord _ w⟩
    rw [reflectCoord_apply]
    simp [hw k]
  · rintro _ ⟨w, hw, rfl⟩ k
    change reflectCoord (Sum.inr (lastAxis c m)) w (radiusIndex c m k) = 0
    rw [reflectCoord_apply]
    simp [hw k]

variable (c m)

/-- **The labels reflected.** -/
def poleReflect : C(PathSpace (spherePlane c m), PathSpace (spherePlane c m)) :=
  pathTransport (reflectPlane (lastAxis c m)) (reflectPole m) spherePlane_reflectPole

/-- It reflects the starts of the paths. -/
theorem pathStart_poleReflect (z : PathSpace (spherePlane c m)) :
    pathStart (spherePlane c m) (poleReflect c m z) =
      reflectPlane (lastAxis c m) (pathStart (spherePlane c m) z) :=
  rfl

variable {c m}

/-- The reflection carries the upper pole to the lower one. -/
theorem reflectCoord_northPole :
    reflectCoord (Fin.last m) (northPole m).1 = (southPole m).1 :=
  PiLp.ext fun j ↦ by by_cases h : j = Fin.last m <;> simp [northPole, southPole, h]

/-- **It carries the labels of the half below to those of the half above.** -/
theorem mapsTo_poleReflect_south :
    Set.MapsTo (poleReflect c m) (halfLabels c m (southPole m)) (halfLabels c m (northPole m)) :=
  fun z hz e ↦ hz (show z.1.1.1 = -(southPole m).1 by
    have := congrArg (reflectCoord (Fin.last m))
      (e : reflectCoord (Fin.last m) z.1.1.1 = -(northPole m).1)
    change reflectCoord _ (reflectCoord (Fin.last m) z.1.1.1) = _ at this
    rwa [reflectCoord_reflectCoord, map_neg, reflectCoord_northPole] at this)

/-- And those of the half above to those of the half below. -/
theorem mapsTo_poleReflect_north :
    Set.MapsTo (poleReflect c m) (halfLabels c m (northPole m)) (halfLabels c m (southPole m)) :=
  fun z hz e ↦ hz (show z.1.1.1 = -(northPole m).1 by
    have := congrArg (reflectCoord (Fin.last m))
      (e : reflectCoord (Fin.last m) z.1.1.1 = -(southPole m).1)
    change reflectCoord _ (reflectCoord (Fin.last m) z.1.1.1) = _ at this
    rwa [reflectCoord_reflectCoord, map_neg, ← reflectCoord_northPole,
      reflectCoord_reflectCoord] at this)

variable (c m)

/-- **The tangles of the half below, reflected.** -/
def halfReflect : (halfSub c m (southPole m)).toDiagram ⟶
    Values.reverse (lastAxis c m) (halfSub c m (northPole m)).toDiagram :=
  Labelled.reflectSub (lastAxis c m) (poleReflect c m) (pathStart_poleReflect c m)
    mapsTo_poleReflect_south

/-- The tangles of the band, reflected. -/
def bandReflect : (labelSub (pathStart (spherePlane c m)) (bandLabels c m)).toDiagram ⟶
    Values.reverse (lastAxis c m)
      (labelSub (pathStart (spherePlane c m)) (bandLabels c m)).toDiagram :=
  Labelled.reflectSub (lastAxis c m) (poleReflect c m) (pathStart_poleReflect c m)
    fun _ h ↦ ⟨mapsTo_poleReflect_north h.2, mapsTo_poleReflect_south h.1⟩

section Sphere

variable {c m} {l : ℕ} {K : Fin (c + 1 + m) → ℕ} {I : ∀ i, IntSimplex (K i) l}

/-- Reflected windows place the sphere. -/
theorem IsPlacedSphere.reflect (hI : IsPlacedSphere I) :
    IsPlacedSphere (reflectWindows (lastAxis c m) I) := by
  intro i t s
  unfold reflectWindows
  split_ifs with h
  · simp only [negIntervals]
    have hi : (i : ℕ) = c + m := by simp [h, lastAxis, sphereAxis]
    rcases hI i t.rev s with h' | h' | ⟨-, h₁, h₂⟩ | ⟨h₁, -⟩
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inl ⟨hi, by linarith, by linarith⟩))
    · omega
  · refine (hI i t s).imp_right (·.imp_right (·.imp_right
      fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, fun j hj ↦ ?_⟩))
    obtain ⟨h₆, h₇⟩ := h₅ j hj
    rw [if_pos (Fin.ext (by simpa [lastAxis, sphereAxis] using hj))]
    simp only [negIntervals, Fin.rev_zero, Fin.rev_last]
    exact ⟨by linarith, by linarith⟩

/-- **A reflected sphere is the sphere over the reflected windows.** -/
theorem reflect_sphereSimplex (hI : IsPlacedSphere I) :
    (sphereSimplex I hI).reflect (lastAxis c m) (poleReflect c m) (pathStart_poleReflect c m) =
      sphereSimplex _ hI.reflect := by
  refine LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_)) fun q hq hq' ↦ ?_
  · change IsZero I (sphereEqn c) (flipCoordinate (lastAxis c m) x.2.1, x.2.2) ↔
      IsZero (reflectWindows (lastAxis c m) I) (sphereEqn c) x.2
    refine and_congr ?_ (and_congr ?_ (mem_boxFamily_reflectWindows _ I x.2).symm)
    · refine forall_congr' fun a ↦ ?_
      change flipCoordinate (lastAxis c m) x.2.1 (fixedAxis a) = 0 ↔ _
      rw [flipCoordinate_apply, if_neg (Fin.ne_of_val_ne (by simp [sphereAxis]; omega))]
    · simp only [sphereEqn, flipCoordinate_apply]
      simp only [apply_ite (· ^ 2), neg_sq, ite_self]
  · have key : ∀ v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + m)),
        reflectCoord (Fin.last m) (sphereDirection (reflectCoord (Sum.inr (lastAxis c m)) v)) =
          sphereDirection v := fun v ↦ by
      refine PiLp.ext fun k ↦ ?_
      simp only [reflectCoord_apply, sphereDirection]
      by_cases hk : k = Fin.last m
      · rw [if_pos hk, if_pos (hk ▸ rfl : radiusIndex c m k = Sum.inr (lastAxis c m))]
        ring
      · have hne : radiusIndex c m k ≠ Sum.inr (lastAxis c m) := fun e ↦
          hk (radiusIndex_injective c m (e : radiusIndex c m k = radiusIndex c m (Fin.last m)))
        rw [if_neg hk, if_neg hne]
    refine Subtype.ext (Prod.ext (Subtype.ext (key q.1)) (ContinuousMap.ext fun t ↦ ?_))
    exact (spherePlane_reflectPole _).symm.trans
      (congrArg (spherePlane c m) (Subtype.ext (key q.1)))

end Sphere

/-- **The lower half of the split sphere goes to the upper one.** -/
theorem halfReflect_lowerElement :
    ((halfReflect c (m + 1)).app (sliceCell c m 1)).app (op ⦋0⦌) (lowerElement c m) =
      upperElement c m := by
  refine Subtype.ext ?_
  change (splitPart c m (a := 1) (b := 0) (by omega)).reflect (lastAxis c (m + 1))
    (poleReflect c (m + 1)) (pathStart_poleReflect c (m + 1)) =
      splitPart c m (a := 1) (b := 1) (by omega)
  rw [splitPart, splitPart, reindex_splitSphere, reindex_splitSphere, reflect_sphereSimplex]
  congr 1
  funext i
  let g := splitSelect (c := c) (m := m + 1) 0 (sliceCell_fits c m (a := 1) (b := 0) (by omega)) i
  let g' := splitSelect (c := c) (m := m + 1) 1 (sliceCell_fits c m (a := 1) (b := 1) (by omega)) i
  have hmark : ∀ t, splitMark c (m + 1) i (g' t) = if i = lastAxis c (m + 1)
      then -splitMark c (m + 1) i (g t.rev) else splitMark c (m + 1) i (g t) := fun t ↦ by
    have hk := (sliceCell_len c m 1 i).trans (ite_self _)
    have ht : (t : ℕ) < 1 + 1 := lt_of_lt_of_eq t.is_lt (congrArg (· + 1) hk)
    have hi : (i : ℕ) = c + (m + 1) ↔ i = lastAxis c (m + 1) := by
      simp [sphereAxis, Fin.ext_iff]
    have e₁ : (g' t : ℕ) = (t : ℕ) + if (i : ℕ) = c + (m + 1) then 1 else 0 := rfl
    have e₀ : ∀ u, (g u : ℕ) = (u : ℕ) + if (i : ℕ) = c + (m + 1) then 0 else 0 := fun _ ↦ rfl
    have er : (t.rev : ℕ) = 1 - (t : ℕ) := by rw [Fin.val_rev]; omega
    by_cases h : i = lastAxis c (m + 1)
    · simp only [if_pos (hi.2 h)] at e₁ e₀
      rw [if_pos h, splitMark, splitMark, e₁, e₀, er, splitCount, if_pos (hi.2 h)]
      obtain h' | h' : (t : ℕ) = 0 ∨ (t : ℕ) = 1 := by omega
      all_goals norm_num [h']
    · simp only [if_neg (mt hi.1 h)] at e₁ e₀
      rw [if_neg h, splitMark, splitMark, e₁, e₀, splitCount, if_neg (mt hi.1 h)]
  unfold reflectWindows
  refine IntSimplex.ext (funext fun t ↦ funext fun s ↦ ?_) (funext fun t ↦ funext fun s ↦ ?_)
  · change (if i = _ then _ else _ : IntSimplex _ _).a t s = splitMark c (m + 1) i (g' t) - 1 / 4
    rw [hmark]
    split_ifs
    · change -(splitMark c (m + 1) i (g t.rev) + 1 / 4) = _
      ring
    · rfl
  · change (if i = _ then _ else _ : IntSimplex _ _).b t s = splitMark c (m + 1) i (g' t) + 1 / 4
    rw [hmark]
    split_ifs
    · change -(splitMark c (m + 1) i (g t.rev) - 1 / 4) = _
      ring
    · rfl

/-- **The triangle of the band is kept.** -/
theorem bandReflect_triangleElement :
    ((bandReflect c (m + 1 + 1)).app (op ((planeIndex (c + 1 + m)).obj
      (DualPart.cellIndex 2 0)))).app (op ⦋0⦌) (triangleElement c m) = triangleElement c m := by
  refine Subtype.ext ((reflect_sphereSimplex _).trans ?_)
  change _ = sphereSimplex (centredIntervals (triangleCount c m) 0) _
  congr 1
  funext i
  unfold reflectWindows
  split_ifs with h
  · have hk : triangleCount c m i = 0 := by
      rw [isTriangleCount_succ c m i, h]
      simp [lastAxis, sphereAxis]
    refine IntSimplex.ext (funext fun t ↦ funext fun s ↦ ?_) (funext fun t ↦ funext fun s ↦ ?_)
    all_goals
      have ht : (t.rev : ℕ) < 0 + 1 := lt_of_lt_of_eq t.rev.is_lt (congrArg (· + 1) hk)
      have ht' : (t : ℕ) < 0 + 1 := lt_of_lt_of_eq t.is_lt (congrArg (· + 1) hk)
      simp only [negIntervals, centredIntervals, centredMark, hk]
      rw [show ((t.rev : ℕ) : ℝ) = 0 by exact_mod_cast (show (t.rev : ℕ) = 0 by omega),
        show ((t : ℕ) : ℝ) = 0 by exact_mod_cast (show (t : ℕ) = 0 by omega)]
      norm_num
  · rfl

end TangleGeneral.Values
