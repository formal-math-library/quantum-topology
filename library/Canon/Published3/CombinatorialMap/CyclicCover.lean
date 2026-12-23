import Canon.Lemmas.Links3.CombinatorialMap.SameCycle
import Canon.Published3.CombinatorialMap.NormalMulticurve
import Mathlib.Data.ZMod.Basic

/-!
# Cyclic covers of a triangulated surface

An oriented multicurve `γ` on a closed oriented surface defines a homomorphism from the first
homology of the surface to `ℤ / N`, the algebraic intersection number with `γ` modulo `N`, and so an
`N`-fold cyclic cover. It is made of `N` copies of the surface cut along `γ`, the sheets, each glued
to the next along `γ`. When `γ` is normal for a triangulation of the surface, the cover is
triangulated too, with `N` vertices, `N` edges and `N` triangles above each of those below.

## Main definitions

* `Published3.CombinatorialMap.NormalMulticurve.turning`: the signed number of arcs at a corner.
* `Published3.CombinatorialMap.NormalMulticurve.cyclicCover`: the cyclic cover.
-/

namespace Published3.CombinatorialMap.NormalMulticurve

variable {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F} (γ : NormalMulticurve M)

/-- The signed number of arcs of a normal multicurve that cut off the corner of `d`: those with the
corner on their left minus those with the corner on their right. It is the algebraic intersection
number with the multicurve of a path from the corner to the middle of the triangle. -/
def turning (d : D) : ℤ :=
  (γ.arcs d).count true - (γ.arcs d).count false

/-- The algebraic intersection number of an edge with the multicurve, which is
`γ.turning d - γ.turning (M.dual.rot d)` for the edge directed as `d`, changes sign with the
direction. -/
theorem turning_flip (d : D) :
    γ.turning (M.flip d) - γ.turning (M.dual.rot (M.flip d)) =
      γ.turning (M.dual.rot d) - γ.turning d := by
  have key (l : List Bool) (b : Bool) : (l.map not).count b = l.count (!b) := by
    rw [← List.count_map_of_injective l not Bool.involutive_not.injective (!b), Bool.not_not]
  have h (b : Bool) := congrArg (List.count b) (γ.glue d)
  have h1 := h true
  have h2 := h false
  simp only [sideCrossings, List.count_append, List.count_reverse, key, Bool.not_true,
    Bool.not_false] at h1 h2
  simp only [turning]
  omega

/-- The passage to the other end of an edge in the cyclic cover: the lift of the edge of `d` that
starts on the sheet `k` ends on the sheet whose number is larger by the algebraic intersection
number of the edge with the multicurve. -/
def coverFlip (N : ℕ) : Equiv.Perm (D × ZMod N) :=
  Function.Involutive.toPerm
    (fun x => (M.flip x.1, x.2 + (γ.turning x.1 - γ.turning (M.dual.rot x.1) : ℤ))) fun x => by
      rw [Prod.mk.injEq, add_assoc, ← Int.cast_add, γ.turning_flip]
      simp [M.flip_flip]

/-- The `N`-fold cyclic cover of a triangulated closed oriented surface that belongs to an oriented
normal multicurve `γ`, with the triangulation lifted from the surface. It is the cover with the
group `ℤ / N` on which a path lifts to one that begins on a sheet `k` and ends on the sheet `k + i`,
where `i` is the algebraic intersection number of the path with `γ` modulo `N`. The vertices above
`v` are the pairs `(v, k)` with `k` in `ℤ / N`, the darts at `(v, k)` are the pairs `(d, k)` with
`d` a dart at `v`, and the triangle above `f` with the number `k` is the one whose middle lies on
the sheet `k`. The cover need not be connected.

See more: standard textbooks
Convention: the intersection number of a path with `γ` counts `+1` where `γ` crosses the path from its right to its left. -/
def cyclicCover (N : ℕ) [NeZero N] : CombinatorialMapB (D × ZMod N) (V × ZMod N)
    (Set.range fun x => s(x, γ.coverFlip N x)) (F × ZMod N) where
  rot := M.rot.prodCongr (Equiv.refl _)
  flip := γ.coverFlip N
  vert x := (M.vert x.1, x.2)
  edge := Set.rangeFactorization _
  face x := (M.face x.1, x.2 + γ.turning x.1)
  flip_flip := Function.Involutive.toPerm_involutive _
  flip_ne x h := M.flip_ne x.1 (congrArg Prod.fst h)
  vert_surjective := M.vert_surjective.prodMap Function.surjective_id
  edge_surjective := Set.rangeFactorization_surjective
  face_surjective := by
    rintro ⟨f, k⟩
    obtain ⟨d, rfl⟩ := M.face_surjective f
    exact ⟨(d, k - γ.turning d), by simp⟩
  vert_eq_iff x y := by
    rw [Prod.mk.injEq, M.vert_eq_iff]
    exact (SameCycle.sameCycle_iff_of_semiconj (p := Prod.fst) (q := Prod.snd) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => Prod.ext) x y).symm
  edge_eq_iff x y := by
    rw [Subtype.ext_iff, Set.rangeFactorization_coe, Set.rangeFactorization_coe]
    exact SameCycle.sym2_eq_iff (Function.Involutive.toPerm_involutive _) x y
  face_eq_iff x y := by
    rw [Prod.mk.injEq, M.face_eq_iff]
    refine (SameCycle.sameCycle_iff_of_semiconj (p := Prod.fst)
      (q := fun x => x.2 + (γ.turning x.1 : ZMod N)) (fun _ => rfl) (fun x => ?_) ?_ x y).symm
    · show x.2 + ((γ.turning x.1 - γ.turning (M.dual.rot x.1) : ℤ) : ZMod N) +
        (γ.turning (M.dual.rot x.1) : ZMod N) = _
      rw [add_assoc, ← Int.cast_add, sub_add_cancel]
    · rintro ⟨d, k⟩ ⟨_, l⟩ rfl h
      exact Prod.ext rfl (add_right_cancel h)

end Published3.CombinatorialMap.NormalMulticurve
