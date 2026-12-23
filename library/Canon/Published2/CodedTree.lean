/-
Real trees coded by functions, and contour functions.
-/
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Trees coded by functions

A continuous function `f` on an interval codes a real tree: the tree is the interval with the
pseudo-distance `d(s, t) = f(s) + f(t) - 2 min f` on `[s, t]`, and `f` is the height above the root.
A particle that runs around a finite plane tree at unit speed, and comes back to the root, draws the
contour function of the tree; its slopes are `± 1`.

## Main definitions

* `Published2.CodedTree.treeDist f s t`: the pseudo-distance of the tree coded by `f`.
* `Published2.CodedTree.treeSetoid f`: two times give the same point of the tree coded by `f`.
* `Published2.CodedTree.IsContour f`: the function `f` on a circle is a contour function.
* `Published2.CodedTree.circleSetoid f`: the relation of the tree coded by `f`, on a circle.
-/

open Filter Set
open scoped Topology

namespace Published2.CodedTree

/-- The *pseudo-distance of the tree coded by `f`*: the sum of the heights `f s` and `f t` less
twice the lowest height between the two times.

See more: standard textbooks
Convention: f is a function on any linear order, and meant to be bounded below on intervals; where it is not, the infimum counts as 0. -/
noncomputable def treeDist {α : Type*} [LinearOrder α] (f : α → ℝ) (s t : α) : ℝ :=
  f s + f t - 2 * sInf (f '' uIcc s t)

/-- The points of the *tree coded by `f`* are the classes of this relation: two times `s` and `t`
give the same point if `f` has the same value at both and does not drop below it between them.

See more: standard textbooks -/
def treeSetoid {α : Type*} [LinearOrder α] (f : α → ℝ) : Setoid α where
  r s t := f s = f t ∧ ∀ r ∈ uIcc s t, f s ≤ f r
  iseqv :=
    { refl := fun s => ⟨rfl, fun r hr => by simp_all⟩
      symm := fun {s t} h => ⟨h.1.symm, fun r hr => h.1 ▸ h.2 r (uIcc_comm s t ▸ hr)⟩
      trans := fun {s t u} h h' => ⟨h.1.trans h'.1, fun r hr => by
        rcases uIcc_subset_uIcc_union_uIcc hr with hr | hr
        · exact h.2 r hr
        · exact h.1 ▸ h'.2 r hr⟩ }

/-- The function `f` on the circle of length `p` is a *contour function*: it is continuous with
minimum zero, and piecewise linear with the slopes `1` and `-1`.

See more: standard textbooks
Convention: meant for `p > 0`; the circle of length `0` is the line, and a negative length counts as its absolute value. -/
structure IsContour {p : ℝ} (f : AddCircle p → ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  exists_eq_zero : ∃ x, f x = 0
  exists_slopes : ∃ s : Set (AddCircle p), s.Finite ∧ ∀ x ∉ s, ∃ σ : ℤˣ, ∀ᶠ t : ℝ in 𝓝 0,
    f (x + t) = f x + (σ : ℤ) * t

/-- The points of the *tree coded by the function `f` on a circle* are the classes of this relation:
two points of the circle are identified if `f` has the same value at both and does not drop below it
on one of the two arcs between them.

See more: standard textbooks
Convention: given by the relation treeSetoid of the periodic function on the line; meant for `p > 0`, and for `p = 0` it is that relation. -/
def circleSetoid {p : ℝ} (f : AddCircle p → ℝ) : Setoid (AddCircle p) where
  r x y := ∃ s t : ℝ, (s : AddCircle p) = x ∧ (t : AddCircle p) = y ∧
    treeSetoid (fun r : ℝ => f r) s t
  iseqv := by
    refine ⟨fun x => ?_, fun ⟨s, t, hs, ht, h⟩ => ⟨t, s, ht, hs, (treeSetoid _).symm h⟩, ?_⟩
    · obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨s, s, rfl, rfl, (treeSetoid _).refl s⟩
    · rintro x _ z ⟨s, t, hs, rfl, h⟩ ⟨t', u, ht, hu, h'⟩
      obtain ⟨n, hn⟩ := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples p)).1 ht
      have hn : t = t' + n • p := by rw [show n • p = -t' + t from hn]; abel
      have hper : ∀ r : ℝ, ((r + n • p : ℝ) : AddCircle p) = r := fun r => by
        rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
      subst hn
      refine ⟨s, u + n • p, hs, (hper u).trans hu, (treeSetoid _).trans h
        ⟨by simpa only [hper] using h'.1, ?_⟩⟩
      rw [← image_add_const_uIcc, forall_mem_image]
      simpa only [hper] using h'.2

end Published2.CodedTree
