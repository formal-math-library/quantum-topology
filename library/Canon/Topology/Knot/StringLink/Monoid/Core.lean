/-
String links over a marked surface: their link pattern, and the trivial string link.
The source is Habiro, Claspers and finite type invariants of links, §5.1.
-/
import Canon.Topology.Knot.Clasper.Pattern
import Canon.Topology.Knot.StringLink.Monoid.Marking
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# String links over a marked surface

Fix a surface `F` carrying `k` marked points.  A string link over this marking is a link in the
cylinder `F × [0, 1]` with `k` interval components, each running from a marked point on the bottom
to the same marked point on the top.  The simplest one has only vertical components.

## Main definitions

* `SurfaceMarking.pattern`: the endpoints and components required of a string link.
* `SurfaceMarking.StringLink`: the links having that pattern.
* `SurfaceMarking.StringLink.trivial`: the one whose strands are all vertical.
-/

noncomputable section

open Set unitInterval
open scoped Manifold

local notation "½" =>
  (⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ : I)

variable {V : Type*} {B : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [TopologicalSpace B]

namespace SurfaceMarking

variable {J : ModelWithCorners ℝ V B}
variable {F : Type*} [TopologicalSpace F]
  [ChartedSpace B F]
variable {k : ℕ} (m : SurfaceMarking J F k)

/-- The marked points are pairwise distinct, being centres of disjoint squares. -/
theorem point_injective : Function.Injective m.point := by
  obtain ⟨box, box_inj, box_centre⟩ := m.exists_squares
  intro a b hab
  have same := ((box_centre a).trans hab).trans (box_centre b).symm
  exact (Prod.mk.inj (box_inj same)).left

/-- The pattern of a string link over `m`: no circles, and an interval for every marked point.
The end labelled `false` lies over the point at height `0`, the end labelled `true` at height `1`.

See more: habiro-claspers p.38 -/
def pattern :
    LinkPattern (J.prod (𝓡∂ 1))
      (F × Icc (0 : ℝ) 1) where
  circles := Empty
  arcs := Fin k
  endpoint := fun p =>
    (m.point p.fst, if p.snd then 1 else 0)
  endpoint_injective := by
    rintro ⟨a, s⟩ ⟨b, t⟩ hends
    obtain ⟨hbase, hheight⟩ := Prod.mk.inj hends
    obtain rfl := m.point_injective hbase
    have hreal := congrArg Subtype.val hheight
    rcases s with _ | _ <;> rcases t with _ | _ <;> simp at hreal ⊢
  endpoint_mem := by
    rintro ⟨a, s⟩
    rw [ModelWithCorners.boundary_prod]
    refine Or.inl ⟨mem_univ _, ?_⟩
    rw [boundary_Icc]
    cases s with
    | false => exact Or.inl (Subtype.ext rfl)
    | true => exact Or.inr (Subtype.ext rfl)

/-- Sends a point in the source of a string link to the index of its strand together with its
parameter on that strand. -/
def arcCoord :
    C(m.pattern.Source, Fin k × I) where
  toFun :=
    Sum.elim (fun z => z.fst.elim)
      (fun q => (q.fst, q.snd))
  continuous_toFun := by
    refine continuous_sum_dom.mpr (And.intro (continuous_sigma ?_) (continuous_sigma ?_))
    · intro z
      exact z.elim
    · intro _
      exact continuous_const.prodMk continuous_id

/-- A source point is determined by its strand and its parameter. -/
theorem arcCoord_injective :
    Function.Injective (arcCoord m) := by
  rintro (⟨⟨⟩, _⟩ | ⟨a, s⟩) (⟨⟨⟩, _⟩ | ⟨b, t⟩) hcoord
  cases hcoord
  rfl

/-- String links over `m`: links in `F × [0, 1]` with `k` arcs, the one of index `a` going from
`(m.point a, 0)` to `(m.point a, 1)`.

See more: habiro-claspers p.38
Convention: links are continuous tame embeddings in the sense of `LinkPattern.Link`. -/
abbrev StringLink : Type _ :=
  (pattern m).Link

namespace StringLink

/-- The string link over `m` whose strands are vertical segments, parametrised by height.

See more: habiro-claspers p.38
See more: habiro-claspers p.38 -/
def trivial : m.StringLink where
  toFun :=
    { toFun := fun w =>
        (m.point (m.arcCoord w).1, (m.arcCoord w).2)
      continuous_toFun := by fun_prop }
  toFun_boundaryPoint _ := rfl
  mem_interior := by
    rintro (⟨⟨⟩, _⟩ | ⟨a, t⟩) hnotEnd
    rw [ModelWithCorners.interior_prod]
    refine ⟨?_, ?_⟩
    · exact m.point_mem_interior a
    · rw [← ModelWithCorners.compl_boundary, boundary_Icc]
      rintro (hlow | hhigh)
      · obtain rfl : t = 0 := Subtype.ext (congrArg Subtype.val hlow)
        exact hnotEnd ⟨(a, false), rfl⟩
      · obtain rfl : t = 1 := Subtype.ext (congrArg Subtype.val hhigh)
        exact hnotEnd ⟨(a, true), rfl⟩
  tame := by
    -- The product of each marked square with the interval is a tube around the vertical strand.
    obtain ⟨box, box_inj, box_centre⟩ := m.exists_squares
    refine ⟨⟨fun p => (box ((m.arcCoord p.1).1, p.2), (m.arcCoord p.1).2), by fun_prop⟩,
      ?_, fun p => Prod.ext (box_centre _) rfl, ?_⟩
    · rintro ⟨w, d⟩ ⟨w', d'⟩ himage
      obtain ⟨hbox, hheight⟩ := Prod.mk.inj himage
      obtain ⟨hindex, hd⟩ := Prod.mk.inj (box_inj hbox)
      exact Prod.ext (m.arcCoord_injective (Prod.ext hindex hheight)) hd
    · rintro ⟨a, s⟩ _ _
      rw [ModelWithCorners.boundary_prod]
      refine Or.inl ⟨mem_univ _, ?_⟩
      rw [boundary_Icc]
      cases s with
      | false => exact Or.inl (Subtype.ext rfl)
      | true => exact Or.inr (Subtype.ext rfl)

end StringLink

end SurfaceMarking
