import Canon.TangleGeneral.Labels.Proofs.PathsTo

/-!
# Paths sorted by their starting points

Moving the start of a path along a homotopy of starting points, with the track put before the
path, is continuous. So if a set `B` of starting points deforms into a subset `A`, inside `B` and
keeping `A`, the paths starting in `A` are a homotopy equivalent part of those starting in `B`.
The simplices of the latter inside all paths are the simplices of the space of these paths.

## Main definitions

* `TangleGeneral.PathsTo.StartsAt e B`: the paths to `e` that start in `B`.
* `TangleGeneral.PathsTo.startsAtHomotopyEquiv`: the inclusion of starts in `A` into starts in `B`.
* `TangleGeneral.PathsTo.startsInIso`: the simplices starting in `B` as a space of paths.

## Main results

* `TangleGeneral.PathsTo.isWeakEquivalence_startsAtIncl`
-/

open CategoryTheory HigherCat CobordismLow unitInterval

noncomputable section

namespace TangleGeneral.PathsTo

variable {S : Type} [TopologicalSpace S] {e : S} {A B : Set S}

/-- The paths to `e` that start in `B`. -/
abbrev StartsAt (e : S) (B : Set S) : Type :=
  {γ : PathsTo e // γ.start ∈ B}

/-- Paths starting in a smaller set start in a larger one. -/
def startsAtIncl (h : A ⊆ B) : C(StartsAt e A, StartsAt e B) where
  toFun γ := ⟨γ.1, h γ.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- A homotopy of the starting points in `B`, as a map to all paths. -/
abbrev StartTrack (B : Set S) : Type :=
  {r : C(I × B, S) // ∀ x : B, r (0, x) = x}

/-- The track of the start backwards up to the time zero, then the path. -/
def trackThenPath (r : StartTrack B) : C(StartsAt e B × ℝ, S) where
  toFun w := if w.2 ≤ 0 then r.1 (Set.projIcc 0 1 zero_le_one (-w.2), ⟨w.1.1.start, w.1.2⟩)
    else w.1.1.1 (Set.projIcc 0 1 zero_le_one w.2)
  continuous_toFun := by
    refine Continuous.if_le
      (r.1.continuous.comp ((continuous_projIcc.comp continuous_snd.neg).prodMk
      ((continuous_start.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _)))
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).eval
        (continuous_projIcc.comp continuous_snd)) continuous_snd continuous_const fun w hw => ?_
    simp only [hw, neg_zero, Set.projIcc_left]
    exact r.2 _

/-- The paths moved along the track up to the time `u`. -/
def moveStart (r : StartTrack B) : C(I × StartsAt e B, PathsTo e) where
  toFun w := ⟨⟨fun t => trackThenPath r (w.2, -(w.1 : ℝ) + (1 + w.1) * t), by fun_prop⟩, by
    change (if _ then _ else _) = e
    have h : -(w.1 : ℝ) + (1 + w.1) * ((1 : I) : ℝ) = 1 := by simp
    rw [h, if_neg (by norm_num), Set.projIcc_right]
    exact w.2.1.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    change Continuous fun q : (I × StartsAt e B) × I =>
      trackThenPath r (q.1.2, -(q.1.1 : ℝ) + (1 + q.1.1) * q.2)
    fun_prop

/-- The moved path starts on the track. -/
@[simp]
theorem start_moveStart (r : StartTrack B) (u : I) (γ : StartsAt e B) :
    (moveStart r (u, γ)).start = r.1 (u, ⟨γ.1.start, γ.2⟩) := by
  change (if _ then _ else _) = _
  rw [Set.Icc.coe_zero, mul_zero, add_zero, if_pos (by simpa using u.2.1), neg_neg,
    Set.projIcc_val]

/-- At the time zero nothing moves. -/
@[simp]
theorem moveStart_zero (r : StartTrack B) (γ : StartsAt e B) : moveStart r (0, γ) = γ.1 := by
  refine Subtype.ext (ContinuousMap.ext fun t => ?_)
  change (if _ then _ else _) = γ.1.1 t
  simp only [Set.Icc.coe_zero, neg_zero, add_zero, one_mul, zero_add]
  split_ifs with ht
  · obtain rfl : t = 0 := Subtype.ext (le_antisymm ht t.2.1)
    rw [Set.Icc.coe_zero, neg_zero, Set.projIcc_left]
    exact r.2 _
  · rw [Set.projIcc_val]

/-- **Starts deforming into a subset**: the inclusion of the paths starting in `A` into those
starting in `B` is a homotopy equivalence when `B` deforms into `A` inside `B`, keeping `A`. -/
def startsAtHomotopyEquiv (h : A ⊆ B) (r : StartTrack B) (hB : ∀ u x, r.1 (u, x) ∈ B)
    (h₁ : ∀ x, r.1 (1, x) ∈ A) (hA : ∀ u (x : B), x.1 ∈ A → r.1 (u, x) ∈ A) :
    ContinuousMap.HomotopyEquiv (StartsAt e A) (StartsAt e B) where
  toFun := startsAtIncl h
  invFun := ⟨fun γ => ⟨moveStart r (1, γ), (congrArg (· ∈ A) (start_moveStart r 1 γ)).mpr (h₁ _)⟩,
    ((moveStart r).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  left_inv := ⟨(ContinuousMap.Homotopy.mk
    ⟨fun w => ⟨moveStart r (w.1, startsAtIncl h w.2),
      (congrArg (· ∈ A) (start_moveStart r w.1 (startsAtIncl h w.2))).mpr (hA _ _ w.2.2)⟩,
      ((moveStart r).continuous.comp (continuous_fst.prodMk
        ((startsAtIncl h).continuous.comp continuous_snd))).subtype_mk _⟩
    (fun _ => Subtype.ext (moveStart_zero r _)) fun _ => rfl).symm⟩
  right_inv := ⟨(ContinuousMap.Homotopy.mk
    ⟨fun w => ⟨moveStart r w, (congrArg (· ∈ B) (start_moveStart r w.1 w.2)).mpr (hB _ _)⟩,
      (moveStart r).continuous.subtype_mk _⟩
    (fun _ => Subtype.ext (moveStart_zero r _)) fun _ => rfl).symm⟩

/-- **The inclusion of starts deforming into a subset is a weak equivalence.** -/
theorem isWeakEquivalence_startsAtIncl (h : A ⊆ B) (r : StartTrack B)
    (hB : ∀ u x, r.1 (u, x) ∈ B) (h₁ : ∀ x, r.1 (1, x) ∈ A)
    (hA : ∀ u (x : B), x.1 ∈ A → r.1 (u, x) ∈ A) :
    HigherCat.IsWeakEquivalence (extSing.map (startsAtIncl (e := e) h)) :=
  isWeakEquivalence_extSing_map (startsAtHomotopyEquiv h r hB h₁ hA)

/-- The simplices of paths starting in `B` are the simplices of the space of these paths. -/
def startsInIso (e : S) (B : Set S) : extComplex (StartsAt e B) ≅ (startsIn e B).toSSet where
  hom :=
    { app := fun c => ↾fun ρ => ⟨(⟨Subtype.val, continuous_subtype_val⟩ :
        C(StartsAt e B, PathsTo e)).comp ρ, fun s =>
          ((show C(HigherBord.ExtSimplex c.unop.len, StartsAt e B) from ρ) s).2⟩ }
  inv :=
    { app := fun c => ↾fun ρ => (⟨fun s =>
        ⟨(show C(HigherBord.ExtSimplex c.unop.len, PathsTo e) from ρ.1) s, ρ.2 s⟩,
          (show C(HigherBord.ExtSimplex c.unop.len, PathsTo e) from ρ.1).continuous.subtype_mk _⟩ :
            C(HigherBord.ExtSimplex c.unop.len, StartsAt e B)) }

end TangleGeneral.PathsTo
