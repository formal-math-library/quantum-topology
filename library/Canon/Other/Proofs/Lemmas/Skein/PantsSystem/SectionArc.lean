import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Values

/-!
# Arcs of the plane that give closed curves of the standard surface

A level arc of the closed planar region with its two ends on the boundary circles, transverse to
them, lifts to the upper and to the lower sheet, and the two lifts form a closed curve. The items
along the axis of the standard surface with chosen points on the upper rim are the holes and, to
their right, the points; the abscissae cutting between consecutive items are fixed here.

## Main definitions

* `Canon.StandardSurface.IsSectionArc`: an arc of the planar region with ends on the boundary.
* `Canon.StandardSurface.markAbscissa`: the abscissa of a chosen point.
* `Canon.StandardSurface.cutAbscissa`: an abscissa between consecutive items.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile

variable (g p : ℕ)

/-- The profile as a function of the horizontal coordinates. -/
def planeProfile (q : ℝ × ℝ) : ℝ := profile g !₂[q.1, q.2, 0]

/-- An arc of the planar region: a compact connected part of a regular level in an open set,
meeting the boundary circles exactly in two ends, transversely. -/
structure IsSectionArc (h : ℝ × ℝ → ℝ) (O S : Set (ℝ × ℝ)) (e e' : ℝ × ℝ) : Prop where
  isOpen : IsOpen O
  contDiffOn : ContDiffOn ℝ ∞ h O
  eq_level : S = {q | q ∈ O ∧ InRegion g q ∧ h q = 0}
  isCompact : IsCompact S
  isPreconnected : IsPreconnected S
  ne_ends : e ≠ e'
  zero_iff : ∀ q, q ∈ S ∧ planeProfile g q = 0 ↔ q = e ∨ q = e'
  regular : ∀ q ∈ S, fderiv ℝ h q ≠ 0
  transverse : ∀ q, q = e ∨ q = e' → ∀ v, fderiv ℝ h q v = 0 →
    fderiv ℝ (planeProfile g) q v = 0 → v = 0

/-- The abscissa of a chosen point of the rim, right of the holes. -/
def markAbscissa (j : Fin p) : ℝ :=
  3 * (g : ℝ) + 3 / 2 + (((j : ℕ) : ℝ) + 1) / (2 * ((p : ℝ) + 1))

/-- The number of items, holes and chosen points, left of an abscissa. -/
def itemsBelow (x : ℝ) : ℕ := leftCount g x + countBelow (markAbscissa g p) x

/-- An abscissa with exactly `k` items to its left. -/
def cutAbscissa (k : ℕ) : ℝ :=
  if k ≤ g then 3 * (k : ℝ) + 3 / 2
  else 3 * (g : ℝ) + 3 / 2 + (2 * ((k - g : ℕ) : ℝ) + 1) / (4 * ((p : ℝ) + 1))

/-- The full vertical section at a cut. -/
def cutSection (k : ℕ) : Set (ℝ × ℝ) := {q | q.1 = cutAbscissa g p k ∧ InRegion g q}

/-- The vertical section over the centre of a hole on a side of the axis. -/
def holeSection (i : ℕ) (s : Bool) : Set (ℝ × ℝ) :=
  {q | q.1 = 3 * ((i : ℝ) + 1) ∧ InRegion g q ∧ 0 < sign s * q.2}

variable {g p}

/-- The chosen abscissae lie right of the holes, inside the rim. -/
theorem markAbscissa_mem (j : Fin p) :
    markAbscissa g p j ∈ Ioo (3 * (g : ℝ) + 3 / 2) (3 * (g : ℝ) + 2) := by
  have h : ((j : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast j.2
  have hpos : (0 : ℝ) < (((j : ℕ) : ℝ) + 1) / (2 * ((p : ℝ) + 1)) := by positivity
  have hlt : (((j : ℕ) : ℝ) + 1) / (2 * ((p : ℝ) + 1)) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  constructor <;> simp only [markAbscissa] <;> linarith

/-- The chosen points are distinct. -/
theorem injective_markAbscissa : Function.Injective (markAbscissa g p) := fun i j h => by
  simp only [markAbscissa, add_right_inj] at h
  rw [div_left_inj' (by positivity)] at h
  exact Fin.ext (by exact_mod_cast add_right_cancel h)

end Canon.StandardSurface

end
