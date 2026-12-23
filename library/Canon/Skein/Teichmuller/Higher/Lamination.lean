import Canon.Skein.Teichmuller.Higher.Completion
import Canon.Skein.QuantumTorus.ChekhovFockTriangulated
import Canon.Topology.Surface.MarkedSurface.Triangulation
import Canon.Topology.Isotopy

/-!
# Finite laminations with ends at the holes of a surface, and their coordinates

A finite `X`-lamination is a finite family of disjoint simple curves on a surface with holes, closed
or joining two holes, with positive weights and with an orientation of the holes.  Here the holes
are the punctures of a `PuncturedSurface`.  To find its coordinates one winds the curves around the
holes, lets them run through the triangles of an ideal triangulation without turning back, and
counts with signs and weights how often they cross an edge with different turns before and after it.

A `PuncturedSurface` has no orientation of its own.  An ideal triangulation gives it one, for which
the sides `0`, `1`, `2` of every triangle follow each other counterclockwise.  Turns to the left and
to the right, and the signs of the holes, refer to this orientation.

## Main definitions

* `PuncturedSurface.FiniteXLamination`: a finite family of curves with weights and signs.
* `PuncturedSurface.FiniteRealXLamination`: these families up to `FiniteXLamination.Move`.
* `PuncturedSurface.WoundPath`: a curve that is wound around the holes and runs through triangles.
* `PuncturedSurface.FiniteXLamination.xCoordinate`: the coordinates.
-/

noncomputable section

open Set Filter Topology

local notation "D²" => Metric.closedBall (0 : ℂ) 1

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace CombinatorialTriangulation

variable (Δ : CombinatorialTriangulation)

/-- The side by which a path leaves the triangle that it has entered by the side `p`, if it turns to
the left or to the right. -/
def exitSide (p : Δ.Face × Fin 3) (left : Bool) : Δ.Face × Fin 3 :=
  (p.1, p.2 + if left then 2 else 1)

/-- The signed number of times that a path crosses the edge `e` diagonally: `1` for a turn to the
left before the edge and to the right after it, `-1` for a turn to the right before and to the left
after it.  The path enters its `k`th triangle by the side `entry k` and turns to the left there if
`turn k` holds.  It is closed and runs through `N` triangles, or `N` is zero and it is infinite at
both ends. -/
def diagonalCount (N : ℕ) (entry : ℤ → Δ.Face × Fin 3) (turn : ℤ → Bool) (e : Δ.Edge) : ℤ :=
  ∑ᶠ (k : ℤ) (_ : N = 0 ∨ (0 ≤ k ∧ k < N)),
    if Δ.side (Δ.exitSide (entry k) (turn k)).1 (Δ.exitSide (entry k) (turn k)).2 = e then
      (if turn k then 1 else 0) - (if turn (k + 1) then 1 else 0) else 0

end CombinatorialTriangulation

namespace PuncturedSurface

variable (Sp : PuncturedSurface 𝓜 F)

/-- The curve `C` is a simple arc that joins two holes, or a hole with itself. -/
def IsHoleArc (C : Set Sp.carrier) : Prop :=
  ∃ a : C(unitInterval, F), (∀ t, a t ∈ Sp.punctures ↔ t = 0 ∨ t = 1) ∧
    (∀ s t, a s = a t → s = t ∨ a s ∈ Sp.punctures) ∧
    Subtype.val '' C = range a \ (Sp.punctures : Set F)

/-- The curve `C` can be retracted to a hole or to a point: it bounds a disc with at most one
puncture.  If `C` is an arc from a hole to itself, this puncture lies on the boundary of the disc.

See more: fock-goncharov-moduli-local-systems p.170 -/
def IsRemovableLeaf (C : Set Sp.carrier) : Prop :=
  ∃ e : D² → F, IsEmbedding e ∧ e '' {z | ‖(z : ℂ)‖ = 1} = closure (Subtype.val '' C) ∧
    ((Sp.punctures : Set F) ∩ range e).Subsingleton

/-- A finite family of disjoint simple curves, each closed or joining two holes, with positive real
weights, together with an orientation of every hole.

See more: fock-goncharov-moduli-local-systems p.205; fock-goncharov-moduli-local-systems p.170
Convention: the surface is not oriented, so an orientation of a hole is a sign relative to the orientation that an ideal triangulation gives the surface, `1` for the orientation induced by that of the surface; the weights are positive, as those of rational `X`-laminations; sets that are no curves of the family have a weight too, which has no meaning and which `Move` forgets. -/
structure FiniteXLamination where
  /-- The curves, as subsets of the surface. -/
  leaves : Finset (Set Sp.carrier)
  /-- The weights of the curves. -/
  weight : Set Sp.carrier → ℝ
  /-- The orientations of the holes. -/
  orientation : Sp.punctures → ℤˣ
  isLeaf : ∀ C ∈ leaves, Sp.IsHoleArc C ∨ Surface.IsSimpleClosedCurve C
  weight_pos : ∀ C ∈ leaves, 0 < weight C
  pairwiseDisjoint : (leaves : Set (Set Sp.carrier)).PairwiseDisjoint id

variable {Sp}

open Classical in
/-- One step between two families of curves that give the same `X`-lamination: an isotopy; the
removal of a curve that can be retracted to a hole or to a point; the union of two isotopic curves
to one, with the sum of their weights; and a change of the orientations of the holes that no curve
meets and of the weights of the sets that are no curves of the family.

See more: fock-goncharov-moduli-local-systems p.170
Convention: the relations of rational `X`-laminations, for real weights; curves are identified up to isotopy, not homotopy; as all weights are positive, no curve of weight zero has to be removed. -/
def FiniteXLamination.Move (L L' : Sp.FiniteXLamination) : Prop :=
  (∃ h ∈ Subgroup.normalClosure {f : Sp.carrier ≃ₜ Sp.carrier | (Homeomorph.refl _).IsotopicB f},
    L'.leaves = L.leaves.image (h '' ·) ∧
    (∀ C ∈ L.leaves, L'.weight (h '' C) = L.weight C) ∧ L'.orientation = L.orientation) ∨
  (∃ C ∈ L.leaves, Sp.IsRemovableLeaf C ∧ L'.leaves = L.leaves.erase C ∧
    (∀ D ∈ L'.leaves, L'.weight D = L.weight D) ∧ L'.orientation = L.orientation) ∨
  (∃ C ∈ L.leaves, ∃ D ∈ L.leaves, C ≠ D ∧
    (∃ h ∈ Subgroup.normalClosure {f : Sp.carrier ≃ₜ Sp.carrier | (Homeomorph.refl _).IsotopicB f},
      h '' C = D) ∧
    L'.leaves = L.leaves.erase D ∧ L'.weight C = L.weight C + L.weight D ∧
    (∀ B ∈ L'.leaves, B ≠ C → L'.weight B = L.weight B) ∧ L'.orientation = L.orientation) ∨
  (L'.leaves = L.leaves ∧ (∀ C ∈ L.leaves, L'.weight C = L.weight C) ∧
    ∀ p, (∃ C ∈ L.leaves, p.1 ∈ closure (Subtype.val '' C)) → L'.orientation p = L.orientation p)

variable (Sp) in
/-- The finite real `X`-laminations of the surface: the finite families of curves with real weights
and orientations of the holes, up to the steps of `FiniteXLamination.Move`.

See more: fock-goncharov-moduli-local-systems p.205; fock-goncharov-moduli-local-systems p.170
Convention: the source has them as points of the completion of the space of rational `X`-laminations by the coordinates; here they are classes of families, under the relations of rational laminations, and it is not proved that two families with the same coordinates are in one class. -/
def FiniteRealXLamination : Type _ := Quot (FiniteXLamination.Move (Sp := Sp))

/-- The lamination is special: it has a family in which every curve joins two holes. -/
def FiniteRealXLamination.IsSpecial (l : Sp.FiniteRealXLamination) : Prop :=
  ∃ L : Sp.FiniteXLamination, Quot.mk _ L = l ∧ ∀ C ∈ L.leaves, Sp.IsHoleArc C

/-- The curve `C` as a path without folds through the triangles of `T`.  If `C` is closed, the path
runs once around it.  If `C` joins two holes, its ends are replaced by rays that wind around the
holes for ever, and `ε` gives the direction: where `ε p = 1` the ray turns to the right in all
triangles at its end, so it runs around the hole `p` with the hole on its right, as the boundary of
the surface does.

See more: fock-goncharov-moduli-local-systems p.205
Convention: the orientation of the surface is the one that `T` gives it, and `ε` gives the orientations of the holes relative to it, `1` for the induced one of the source; the path winds inside discs around the holes and agrees with `C` outside them. -/
structure WoundPath (T : Sp.IdealTriangulation) (ε : Sp.punctures → ℤˣ) (C : Set Sp.carrier) where
  /-- The number of triangles through which a closed curve runs; `0` if `C` joins two holes. -/
  period : ℕ
  /-- The side by which the path enters its `k`th triangle. -/
  entry : ℤ → T.1.Face × Fin 3
  /-- Whether the path turns to the left in its `k`th triangle. -/
  turn : ℤ → Bool
  /-- The path. -/
  curve : ℝ → Sp.carrier
  /-- The time at which the path enters its `k`th triangle. -/
  time : ℤ → ℝ
  next : ∀ k, entry (k + 1) = T.1.dualPairing (T.1.exitSide (entry k) (turn k)) ∧
    entry (k + 1) ≠ T.1.exitSide (entry k) (turn k)
  periodic : ∀ k, entry (k + period) = entry k ∧ turn (k + period) = turn k
  strictMono_time : StrictMono time
  normal : ∀ k, ∃ δ : ℝ → {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1},
    ContinuousOn δ (Icc (time k) (time (k + 1))) ∧
    (∀ s ∈ Icc (time k) (time (k + 1)), curve s = T.2.toFun ⟨(entry k).1, δ s⟩) ∧
    (δ (time k)).1 ∈ CombinatorialTriangulation.idealTriangleSide (entry k).2 ∧
    (δ (time (k + 1))).1 ∈
      CombinatorialTriangulation.idealTriangleSide (T.1.exitSide (entry k) (turn k)).2 ∧
    ∀ s ∈ Ioo (time k) (time (k + 1)), ∀ j, (δ s).1 ∉ CombinatorialTriangulation.idealTriangleSide j
  winds : if period = 0 then
      Function.Injective curve ∧ Tendsto time atTop atTop ∧ Tendsto time atBot atBot ∧
      ∃ q p : Sp.punctures, Tendsto (fun s => (curve s : F)) atBot (𝓝 q) ∧
        Tendsto (fun s => (curve s : F)) atTop (𝓝 p) ∧
        (∀ᶠ k in atTop, turn k = !decide (ε p = 1)) ∧ (∀ᶠ k in atBot, turn k = decide (ε q = 1)) ∧
        ∃ e₁ e₂ : D² → F, IsEmbedding e₁ ∧ IsEmbedding e₂ ∧ e₁ 0 = q ∧ e₂ 0 = p ∧
          (Sp.punctures : Set F) ∩ range e₁ = {q.1} ∧ (Sp.punctures : Set F) ∩ range e₂ = {p.1} ∧
          ((q ≠ p ∧ Disjoint (range e₁) (range e₂) ∧
              IsPreconnected (Subtype.val '' C ∩ range e₁) ∧
              (q : F) ∈ closure (Subtype.val '' C ∩ range e₁) ∧
              IsPreconnected (Subtype.val '' C ∩ range e₂) ∧
              (p : F) ∈ closure (Subtype.val '' C ∩ range e₂)) ∨
            (q = p ∧ e₁ = e₂ ∧ ∃ A B : Set F, Subtype.val '' C ∩ range e₁ = A ∪ B ∧
              IsPreconnected A ∧ IsPreconnected B ∧ Disjoint (closure A) B ∧
              Disjoint A (closure B) ∧ (q : F) ∈ closure A ∧ (q : F) ∈ closure B)) ∧
          (∀ᶠ s in atBot, (curve s : F) ∈ range e₁) ∧ (∀ᶠ s in atTop, (curve s : F) ∈ range e₂) ∧
          (∀ s, (curve s : F) ∉ range e₁ ∪ range e₂ → curve s ∈ C) ∧
          ∀ x ∈ C, (x : F) ∉ range e₁ ∪ range e₂ → x ∈ range curve
    else Function.Periodic curve 1 ∧ InjOn curve (Ico 0 1) ∧ range curve = C ∧
      ∀ k, time (k + period) = time k + 1

variable (Sp) in
/-- The images of the curve `C` under the homeomorphisms of the surface that are isotopic to the
identity. -/
def isotopyClass (C : Set Sp.carrier) : Set (Set Sp.carrier) :=
  {D | ∃ h ∈ Subgroup.normalClosure {f : Sp.carrier ≃ₜ Sp.carrier | (Homeomorph.refl _).IsotopicB f},
    h '' C = D}

open Classical in
/-- The signed number of diagonal crossings of the edge `e` by the curve `C`: that of a chosen path
without folds for a curve isotopic to `C`, and `0` if there is no such path. -/
def leafCoordinate (T : Sp.IdealTriangulation) (ε : Sp.punctures → ℤˣ) (C : Set Sp.carrier)
    (e : T.1.Edge) : ℤ :=
  if h : Nonempty (Σ D : Sp.isotopyClass C, WoundPath T ε D.1) then
    T.1.diagonalCount (Classical.choice h).2.period (Classical.choice h).2.entry
      (Classical.choice h).2.turn e
  else 0

/-- The coordinate of a finite lamination on the edge `e` of an ideal triangulation: the sum of the
weights of its curves, each multiplied by the signed number of its diagonal crossings of `e`.  The
sign `η p` is `1` if the orientations of the holes refer to the orientation that `T` gives the
surface at `p`, and `-1` if they refer to the opposite one.

See more: fock-goncharov-moduli-local-systems p.205
Convention: the source has the orientations of the holes that are induced by that of the surface, which is `η * L.orientation = 1`; the edges of `T` stand for the edges of the dual graph; the crossings are counted for a chosen path without folds, and it is not proved that all of them have the same count, nor that every curve has one (a curve that ends at a puncture on the boundary of the surface has none); a curve without such a path counts as `0`. -/
def FiniteXLamination.xCoordinate (L : Sp.FiniteXLamination) (T : Sp.IdealTriangulation)
    (η : Sp.punctures → ℤˣ) (e : T.1.Edge) : ℝ :=
  ∑ C ∈ L.leaves, L.weight C * leafCoordinate T (η * L.orientation) C e

/-- The pairs of an edge of the triangulation and a curve of the lamination that crosses it
diagonally somewhere, when it is wound around the holes. -/
def FiniteXLamination.incidence (L : Sp.FiniteXLamination) (T : Sp.IdealTriangulation) :
    Set (T.1.Edge × L.leaves) :=
  {x | ∃ D ∈ Sp.isotopyClass x.2.1, ∃ w : WoundPath T L.orientation D, ∃ k,
    T.1.side (T.1.exitSide (w.entry k) (w.turn k)).1 (T.1.exitSide (w.entry k) (w.turn k)).2 =
      x.1 ∧ w.turn k ≠ w.turn (k + 1)}

/-- The curve of a pair in `incidence`. -/
def FiniteXLamination.incidenceProj (L : Sp.FiniteXLamination) (T : Sp.IdealTriangulation) :
    L.incidence T → L.leaves :=
  fun x => x.1.2

end PuncturedSurface
