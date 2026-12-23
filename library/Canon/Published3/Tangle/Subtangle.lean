import Canon.Tangle.SingularStringLink
import Mathlib.Data.Fintype.Inv

/-!
# Some strings of a singular string link

Some strings of a singular string link form a singular string link, whose double points are those at
which two of these strings, or one of them and itself, meet.

## Main definition

* `Published3.singularSublink K f g h`: the strings of `K` picked out by the injection `f`.
-/

open Set

namespace Published3

open TangleB

/-- The **singular string link formed by some strings** of the singular string link `K`: its strings
are the strings `f 0, f 1, …` of `K`, and its double points are the double points `g 0, g 1, …`,
where `g` lists the double points of `K` both of whose branches lie on these strings. The other
strings are deleted, and with them the double points on them.

See more: standard textbooks
Convention: the injections `f` and `g` also number the strings and the double points anew; the two branches of a double point keep their order. -/
def singularSublink {n m k l : ℕ} {p : Fin n → ℝ} (K : SingularStringLink p k) (f : Fin m ↪ Fin n)
    (g : Fin l ↪ Fin k) (h : ∀ j, j ∈ range g ↔ ∀ b, (K.branch j b).1 ∈ range f) :
    SingularStringLink (p ∘ f) l where
  height := K.height
  strand i := K.strand (f i)
  branch j b := (f.invOfMemRange ⟨_, (h (g j)).1 ⟨j, rfl⟩ b⟩, (K.branch (g j) b).2)
  height_pos := K.height_pos
  strand_zero _ := K.strand_zero _
  strand_one _ := K.strand_one _
  point_mem _ := K.point_mem _
  strand_contDiff _ := K.strand_contDiff _
  strand_deriv_ne_zero _ := K.strand_deriv_ne_zero _
  strand_mem_openBox _ := K.strand_mem_openBox _
  branch_mem _ _ := K.branch_mem _ _
  strand_eq_iff q q' hq hq' := by
    have hb (r : Fin m × ℝ) (j : Fin l) (b : Bool) :
        r = (f.invOfMemRange ⟨_, (h (g j)).1 ⟨j, rfl⟩ b⟩, (K.branch (g j) b).2) ↔
          (f r.1, r.2) = K.branch (g j) b := by
      rw [Prod.ext_iff, Prod.ext_iff, ← f.apply_eq_iff_eq, f.left_inv_of_invOfMemRange]
    simp only [hb]
    rw [K.strand_eq_iff (f q.1, q.2) (f q'.1, q'.2) hq hq']
    refine or_congr (by rw [Prod.ext_iff, Prod.ext_iff, f.apply_eq_iff_eq])
      ⟨fun ⟨j, b, e, e'⟩ => ?_, fun ⟨j, b, e, e'⟩ => ⟨g j, b, e, e'⟩⟩
    obtain ⟨i, rfl⟩ := (h j).2 fun b' => by
      obtain rfl | rfl := Bool.eq_or_eq_not b' b
      exacts [⟨q.1, congrArg Prod.fst e⟩, ⟨q'.1, congrArg Prod.fst e'⟩]
    exact ⟨i, b, e, e'⟩
  branch_injective j b j' b' e := by
    have h1 := congrArg (fun r => (f r.1, r.2)) e
    simp only [f.left_inv_of_invOfMemRange] at h1
    exact (K.branch_injective _ _ _ _ h1).imp_left fun h => g.2 h
  transversal j := by
    simp only [f.left_inv_of_invOfMemRange]
    exact K.transversal (g j)

end Published3
