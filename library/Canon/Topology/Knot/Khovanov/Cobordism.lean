import Canon.Topology.Knot.Khovanov.LeeSpectralSequence
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Analysis.Calculus.TangentCone.Defs

open Set
open scoped ContDiff

noncomputable section

namespace Khovanov

def levelSet (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) (t : ℝ) : Set ((ℝ × ℝ) × ℝ) := {x | (x, t) ∈ S}

def PlaneDiagram.link (D : PlaneDiagram) : Set ((ℝ × ℝ) × ℝ) := ⋃ i, range (D.toFun i)

/-- Where both links pass the point `x` of space, they run in the same direction. -/
def PlaneDiagram.SameDirectionAt (D D' : PlaneDiagram) (x : (ℝ × ℝ) × ℝ) : Prop :=
  ∀ i j s t, D.toFun i s = x → D'.toFun j t = x →
    ∃ r : ℝ, 0 < r ∧ D'.velocity j t = r • D.velocity i s

/-- The picture in `K` consists of two disjoint arcs from rim to rim, the arc `k` running from the
point `p k` of the link to the point `q k`. -/
def PlaneDiagram.HasTwoArcsIn (D : PlaneDiagram) (K : Set (ℝ × ℝ)) (p q : Fin 2 → (ℝ × ℝ) × ℝ) :
    Prop :=
  (D.image ∩ frontier K).ncard = 4 ∧ ∃ (c : Fin 2 → Fin D.n) (a b : Fin 2 → ℝ),
    D.image ∩ K = ⋃ k, (fun t => (D.toFun (c k) t).1) '' Icc (a k) (b k) ∧
    ∀ k, D.IsArcIn K (c k) (a k) (b k) ∧ D.toFun (c k) (a k) = p k ∧ D.toFun (c k) (b k) = q k

/-- A handle of index `h` is attached over the closed disc `K`.  There neither diagram has a
crossing, and off the interior of `K` both are the same link with the same directions.  Over `K` a
circle appears in `D'` for `h = 0`, and a circle of `D` is gone for `h = 2`.  For `h = 1` two arcs
across `K` are joined up the other way: those of `D'` start where those of `D` do and end where the
other one ends. -/
def PlaneDiagram.IsMorseMove (h : Fin 3) (K : Set (ℝ × ℝ)) (D D' : PlaneDiagram) : Prop :=
  CurveDiagram.IsClosedDisc (ℝ × ℝ) K ∧ D.crossings ∩ K = ∅ ∧ D'.crossings ∩ K = ∅ ∧
    {x ∈ D.link | x.1 ∉ interior K ∧ D.SameDirectionAt D' x} = {x ∈ D'.link | x.1 ∉ interior K} ∧
    match h.val with
    | 0 => D.image ∩ K = ∅ ∧ D'.image ∩ frontier K = ∅ ∧ IsConnected (D'.image ∩ K)
    | 1 => ∃ p q, D.HasTwoArcsIn K p q ∧ D'.HasTwoArcsIn K p (q ∘ Fin.rev)
    | _ => D'.image ∩ K = ∅ ∧ D.image ∩ frontier K = ∅ ∧ IsConnected (D.image ∩ K)

def PlaneDiagram.IsMoveIn (K : Set (ℝ × ℝ)) (D D' : PlaneDiagram) : Prop :=
  D.IsCurlMove 1 K D' ∨ D'.IsCurlMove 1 K D ∨ D.IsCurlMove (-1) K D' ∨ D'.IsCurlMove (-1) K D ∨
    D.IsTangencyMove K D' ∨ D'.IsTangencyMove K D ∨ D.IsTriangleMove K D'

def PlaneDiagram.IsElementaryMove :
    Option (Fin 3) → Set (ℝ × ℝ) → PlaneDiagram → PlaneDiagram → Prop
  | none, K, D, D' => D.IsMoveIn K D'
  | some h, K, D, D' => D.IsMorseMove h K D'

def standardHandle (h : Fin 3) (t w : ℝ) : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  {p | p.1.2 = 0 ∧ p.1.1.1 ^ 2 + p.1.1.2 ^ 2 < 4 ∧ p.2 ∈ Icc (t - w) (t + w) ∧
    p.1.1.1 ^ 2 + (if h.val = 1 then -1 else 1) * p.1.1.2 ^ 2 =
      (if h.val = 2 then -1 else 1) * ((p.2 - t) / w)}

def IsElementaryTrace (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) (e : Option (Fin 3)) (K : Set (ℝ × ℝ))
    (D : PlaneDiagram) (t w : ℝ) : Prop :=
  ∃ Θ : ℝ → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ),
    Continuous (fun p : ℝ × ((ℝ × ℝ) × ℝ) => Θ p.1 p.2) ∧ ∀ s ∈ Icc (t - w) (t + w),
      {x ∈ levelSet S s | x.1 ∉ interior K} = {x ∈ D.link | x.1 ∉ interior K} ∧
      {x ∈ levelSet S s | x.1 ∈ interior K} = Θ s '' e.elim {x ∈ D.link | x.1 ∈ interior K}
        (fun h => levelSet (standardHandle h t w) s) ∧
      closure {x ∈ levelSet S s | x.1 ∈ interior K} ⊆ levelSet S s ∧
      (e = none → ∀ y, y.1 ∉ interior K → Θ s y = y)

@[ext] structure SurfaceOrientation (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) where
  toFun : S → Fin 4 → Fin 4 → ℝ
  continuous_toFun : Continuous toFun
  exists_frame : ∀ p : S, ∃ u v : ((ℝ × ℝ) × ℝ) × ℝ,
    Submodule.span ℝ {u, v} = Submodule.span ℝ (tangentConeAt ℝ S p) ∧
    toFun p = (fun i j => ![u.1.1.1, u.1.1.2, u.1.2, u.2] i * ![v.1.1.1, v.1.1.2, v.1.2, v.2] j -
      ![u.1.1.1, u.1.1.2, u.1.2, u.2] j * ![v.1.1.1, v.1.1.2, v.1.2, v.2] i) ∧
    ∑ i, ∑ j, toFun p i j ^ 2 = 2
  locally_graph : ∀ p : S, ∀ᶠ q : S × S in nhds (p, p),
    (∀ j, ∑ i, (![q.1.1.1.1.1, q.1.1.1.1.2, q.1.1.1.2, q.1.1.2] i -
      ![q.2.1.1.1.1, q.2.1.1.1.2, q.2.1.1.2, q.2.1.2] i) * toFun p i j = 0) → q.1 = q.2

/-- An isotopy of the plane that carries the levels of a surface `still` to those of the surface `S`
in `ℝ³ × [0, 1]`.  The diffeomorphisms `motion t` of space depend smoothly on the time `t`, and they
carry vertical lines upwards onto vertical lines, so that they project to an isotopy of the plane. -/
structure PlaneMotion (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) where
  /-- The surface at rest, from which the isotopy of the plane has been taken out. -/
  still : Set (((ℝ × ℝ) × ℝ) × ℝ) := S
  /-- The isotopy. -/
  motion : ℝ → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) := fun _ => Homeomorph.refl _
  motion_zero : motion 0 = Homeomorph.refl _ := by exact rfl
  contDiff_motion : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => motion p.1 p.2 := by
    exact contDiff_snd
  contDiff_motion_symm : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ) × ℝ) => (motion p.1).symm p.2 := by
    exact contDiff_snd
  /-- Vertical lines go upwards onto vertical lines. -/
  motion_vertical : ∀ t y y', ((motion t y).1 = (motion t y').1 ↔ y.1 = y'.1) ∧
      (y.1 = y'.1 → y.2 < y'.2 → (motion t y).2 < (motion t y').2) := by
    exact fun _ _ _ => ⟨Iff.rfl, fun _ h => h⟩
  mem_still_iff : ∀ p, p ∈ still ↔ (motion p.2 p.1, p.2) ∈ S := by
    exact fun _ => Iff.rfl

namespace AtRest

/-- The moves of a surface whose diagrams stand still: `k` moves at the times `time 1`, …, `time k`,
with the diagrams `frame j` between them.  A move changes the diagram over its disc, in the time of
length `2 * width` around its own; `index j` is `none` for a Reidemeister move and the index of the
handle for a Morse move.  Between the moves the link may leave its frame, by `isotopy j`, and come
back. -/
structure MoviePresentation (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) where
  k : ℕ
  time : Fin (k + 2) → ℝ
  strictMono : StrictMono time
  time_zero : time 0 = 0
  time_last : time (Fin.last _) = 1
  frame : Fin (k + 1) → PlaneDiagram
  index : Fin k → Option (Fin 3)
  disc : Fin k → Set (ℝ × ℝ)
  move : ∀ j, PlaneDiagram.IsElementaryMove (index j) (disc j) (frame j.castSucc) (frame j.succ)
  subset : S ⊆ {p | p.2 ∈ Icc 0 1}
  width : ℝ
  width_pos : 0 < width
  lt_time : ∀ j : Fin (k + 1), time j.castSucc + 4 * width < time j.succ
  isotopy : Fin (k + 1) → ℝ → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)
  continuous_isotopy : ∀ j, Continuous fun p : ℝ × ((ℝ × ℝ) × ℝ) => isotopy j p.1 p.2
  isotopy_eq_refl : ∀ j s, s ≤ time j.castSucc + 2 * width ∨ time j.succ - 2 * width ≤ s →
    isotopy j s = Homeomorph.refl _
  levelSet_eq : ∀ (j : Fin (k + 1)) (s : ℝ), s ∈ Icc (time j.castSucc) (time j.succ) →
    (j.val ≠ 0 → time j.castSucc + width ≤ s) → (j.val ≠ k → s ≤ time j.succ - width) →
    levelSet S s = isotopy j s '' (frame j).link
  trace : ∀ j : Fin k,
    IsElementaryTrace S (index j) (disc j) (frame j.castSucc) (time j.castSucc.succ) width
  orientation : SurfaceOrientation S
  orientation_frame : ∀ (j : Fin (k + 1)) (i : Fin (frame j).n) (u s : ℝ)
    (hp : ((frame j).toFun i u, s) ∈ S),
    s ∈ Ioo (time j.castSucc + width) (time j.castSucc + 2 * width) ∪
      Ioo (time j.succ - 2 * width) (time j.succ - width) →
    let v := deriv ((frame j).toFun i) u
    let a : Fin 4 → ℝ := ![v.1.1, v.1.2, v.2, 0]
    ∃ c > 0, orientation.toFun ⟨_, hp⟩ =
      fun b b' => c * (a b * (if b' = 3 then 1 else 0) - a b' * (if b = 3 then 1 else 0))

end AtRest

/-- A **movie presentation** of the surface `S` in `ℝ³ × [0, 1]`: the finite sequence of oriented
plane diagrams that the levels of `S` show as the time runs from `0` to `1`, with the local move, a
Reidemeister move or a Morse move, by which each diagram becomes the next one.

Between the moves a diagram keeps its type up to isotopy of the plane, but it need not stand still.
So the surface is described in two steps: an isotopy of the plane carries a surface `still` to `S`,
and the levels of `still` are the links of the diagrams, at all times except those close to a move,
when they change over the disc of the move alone.  A surface with a sliding diagram has the surface
at rest as `still` and the slide as `motion`.

See more: standard textbooks
See more: rasmussen-slice-genus p.9
Convention: diagrams are taken up to isotopy of the plane, the one at the time `t` being the image of a frame under `motion t`; the orientation is that of the surface at rest, and `motion` carries it to `S`. -/
structure MoviePresentation (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) extends
    PlaneMotion S, AtRest.MoviePresentation still where
  /-- While the link is away from its frame, its diagram undergoes an isotopy of the plane. -/
  isotopy_vertical : ∀ j t y y', ((isotopy j t y).1 = (isotopy j t y').1 ↔ y.1 = y'.1) ∧
      (y.1 = y'.1 → y.2 < y'.2 → (isotopy j t y).2 < (isotopy j t y').2) := by
    exact fun _ _ _ _ => ⟨Iff.rfl, fun _ h => h⟩

def sliceBelow (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) (t : ℝ) : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  S ∩ {p | p.2 ≤ t}

def IsFirstTypeAt (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) (t : ℝ) (p : ((ℝ × ℝ) × ℝ) × ℝ) : Prop :=
  ∃ q ∈ connectedComponentIn (sliceBelow S t) p, q.2 = 0

def IsSecondTypeAt (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) (t : ℝ) (p : ((ℝ × ℝ) × ℝ) × ℝ) : Prop :=
  p ∈ sliceBelow S t ∧ ¬ IsFirstTypeAt S t p

def IsWeaklyConnected (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) : Prop :=
  ∀ p ∈ S, ∃ q ∈ connectedComponentIn S p, q.2 = 0

def SurfaceOrientation.IsPermissible {S : Set (((ℝ × ℝ) × ℝ) × ℝ)} (σ : SurfaceOrientation S)
    (t : ℝ) (o : SurfaceOrientation (sliceBelow S t)) : Prop :=
  ∀ p : sliceBelow S t, IsFirstTypeAt S t p → o.toFun p = σ.toFun ⟨p.1, p.2.1⟩

def PlaneDiagram.IsPositive (D : PlaneDiagram) : Prop := ∀ x ∈ D.crossings, D.HasSign x 1

def IsPositiveKnot (K : Quot fun D D' : PlaneDiagram => D.IsotopicIn univ D') : Prop :=
  ∃ D : PlaneDiagram, Quot.mk _ D = K ∧ D.n = 1 ∧ D.IsPositive

end Khovanov
