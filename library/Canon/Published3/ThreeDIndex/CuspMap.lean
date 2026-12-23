import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Links3.CombinatorialMap.SameCycle
import Canon.Lemmas.ThreeDIndex.SideFlux
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The cusp triangulation as a combinatorial map

In an oriented ideal triangulation `T` the truncation triangles of the tetrahedra form a closed
oriented surface, the union of the cusps, with a triangulation. Here it is recorded as a
combinatorial map, so that the notions for cell decompositions of surfaces apply to it. Its
vertices are the ends of the edges of `T`.

An even ordering `(a, b, c, d)` of the vertices of a tetrahedron stands for the side, in the face
opposite to `c`, of the truncation triangle at `a` that runs from the corner on the edge `{a, b}` to
the corner on the edge `{a, d}`. Seen from the cusp it has the triangle on its left, since the
corners on `{a, b}`, `{a, d}` and `{a, c}` follow each other anticlockwise.

## Main definitions

* `Published3.GluedTetrahedra.cuspMap`: the cusp triangulation as a combinatorial map.
* `Published3.GluedTetrahedra.cuspVertexEdge`: the edge that ends at a vertex of the cusp
  triangulation.
-/

open TuraevViro Equiv

namespace Published3.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The passage from a side of a truncation triangle to the side glued to it, run through in the
opposite direction. -/
def cuspFlip (hT : T.IsOrientedIdeal) : Perm (T.Tet × alternatingGroup (Fin 4)) :=
  Function.Involutive.toPerm
    (fun x => ((T.neighbourSide x.1 (x.2.1 2)).1, ⟨T.gluingPerm x.1 (x.2.1 2) * x.2.1 * swap 1 3, by
      rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_mul, hT.sign_gluingPerm,
        Perm.mem_alternatingGroup.1 x.2.2, Perm.sign_swap (by decide)]
      rfl⟩)) fun ⟨t, π, hπ⟩ => by
    have h2 : (T.gluingPerm t (π 2) * π * swap 1 3 : Perm (Fin 4)) 2 =
        (T.neighbourSide t (π 2)).2 := by
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne (by decide) (by decide),
        T.gluingPerm_apply_self]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only [h2, T.neighbourSide_neighbourSide]
    · simp only [h2, T.gluingPerm_neighbourSide]
      ext x
      simp [Perm.mul_apply]

/-- The passage from a side of a truncation triangle to the previous side, which ends where it
starts. -/
def cuspTurn (T : GluedTetrahedra M) : Perm (T.Tet × alternatingGroup (Fin 4)) :=
  (Equiv.refl T.Tet).prodCongr
    (Equiv.mulRight ⟨swap 1 2 * swap 2 3, Perm.mem_alternatingGroup.2 (by decide)⟩)

/-- Two sides lie on one truncation triangle when turning leads from the one to the other. -/
theorem cuspTurn_sameCycle (x y : T.Tet × alternatingGroup (Fin 4)) :
    (cuspTurn T).SameCycle x y ↔ (x.1, x.2.1 0) = (y.1, y.2.1 0) := by
  have key : ∀ π σ : Perm (Fin 4), π 0 = σ 0 → Perm.sign π = 1 → Perm.sign σ = 1 →
      σ = π ∨ σ = π * (swap 1 2 * swap 2 3) ∨
        σ = π * (swap 1 2 * swap 2 3) * (swap 1 2 * swap 2 3) := by
    decide +kernel
  constructor
  · exact SameCycle.apply_eq_of_sameCycle
      (q := fun x : T.Tet × alternatingGroup (Fin 4) => (x.1, x.2.1 0)) fun x => rfl
  · obtain ⟨t, π, hπ⟩ := x
    obtain ⟨t', σ, hσ⟩ := y
    intro h
    obtain ⟨rfl, h0⟩ := Prod.mk.injEq .. ▸ h
    rcases key π σ h0 (Perm.mem_alternatingGroup.1 hπ) (Perm.mem_alternatingGroup.1 hσ) with
      rfl | rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The corners of the truncation triangles correspond to the sides: each side starts at a
corner. -/
noncomputable def cuspCorner (T : GluedTetrahedra M) :
    T.Tet × alternatingGroup (Fin 4) ≃ T.Corner :=
  Equiv.ofBijective (fun x => ⟨(x.1, x.2.1 0, x.2.1 1), x.2.1.injective.ne (by decide)⟩) <| by
    constructor
    · rintro ⟨t, π, hπ⟩ ⟨t', σ, hσ⟩ h
      obtain ⟨rfl, h0, h1⟩ := by simpa only [Subtype.mk.injEq, Prod.mk.injEq] using h
      exact Prod.ext rfl (Subtype.ext (TuraevViro.GluedTetrahedra.eq_of_sign_eq_one π σ
        (Perm.mem_alternatingGroup.1 hπ) (Perm.mem_alternatingGroup.1 hσ) h0 h1))
    · rintro ⟨⟨t, a, c⟩, h⟩
      obtain ⟨π, hπ, rfl, rfl⟩ := TuraevViro.GluedTetrahedra.exists_even_ordering a c h
      exact ⟨(t, ⟨π, Perm.mem_alternatingGroup.2 hπ⟩), rfl⟩

/-- Two sides start at one vertex of the cusp triangulation when they follow each other around
it. -/
theorem vertexAt_cuspCorner_eq_iff (hT : T.IsOrientedIdeal)
    (x y : T.Tet × alternatingGroup (Fin 4)) :
    T.vertexAt (cuspCorner T x) = T.vertexAt (cuspCorner T y) ↔
      (cuspFlip hT * cuspTurn T).SameCycle x y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := TuraevViro.GluedTetrahedra.exists_lift_cuspVertex
      (fun z => (Quotient.mk (Perm.SameCycle.setoid (cuspFlip hT * cuspTurn T))
        ((cuspCorner T).symm z))) fun t b a c hac hab hcb => by
      obtain ⟨π, hπ, rfl, rfl⟩ := TuraevViro.GluedTetrahedra.exists_even_ordering a c hac
      obtain ⟨i, rfl⟩ := π.surjective b
      have hx : (cuspCorner T).symm ⟨(t, π 0, π 1), hac⟩ =
        (t, ⟨π, Perm.mem_alternatingGroup.2 hπ⟩) := (Equiv.symm_apply_eq _).2 rfl
      have hi : i = 2 ∨ i = 3 := by
        have h0 : i ≠ 0 := fun h => hab (congrArg π h.symm)
        have h1 : i ≠ 1 := fun h => hcb (congrArg π h.symm)
        omega
      refine Quotient.sound ?_
      rw [hx]
      rcases hi with rfl | rfl
      · refine Perm.SameCycle.symm ⟨1, ?_⟩
        rw [zpow_one, Perm.mul_apply, ← Equiv.eq_symm_apply, ← Equiv.eq_symm_apply,
          Equiv.symm_apply_eq]
        rfl
      · refine ⟨1, ?_⟩
        rw [zpow_one, Equiv.eq_symm_apply]
        rfl
    have := hg (cuspCorner T x)
    rw [h, hg] at this
    simpa using (Quotient.exact this).symm
  · refine SameCycle.apply_eq_of_sameCycle (q := fun x => T.vertexAt (cuspCorner T x)) fun x => ?_
    have ne {i j : Fin 4} (h : i ≠ j) := (cuspTurn T x).2.1.injective.ne h
    exact (T.vertexAt_gluingPerm _ _ _ _ (ne (by decide)) (ne (by decide)) (ne (by decide))).symm

/-- The cusp triangulation of an oriented ideal triangulation `T`, as a combinatorial map: the cell
decomposition of the closed oriented surface formed by the truncation triangles, which is the union
of the cusps. Its faces are the truncation triangles, one at each vertex `a` of each tetrahedron
`t`, its vertices are the ends of the edges of `T`, and its edges are the pairs of glued sides. A
dart is a side of a truncation triangle, run through with the triangle on its left; it is given by
the tetrahedron and an even ordering `(a, b, c, d)` of its vertices, for the side opposite to `c` of
the triangle at `a`, from the corner on `{a, b}` to the corner on `{a, d}`.

See more: ghrs-1-efficient-triangulations p.18
Convention: the surface is oriented as seen from the cusp, each tetrahedron having the orientation of its numbering. -/
def cuspMap (hT : T.IsOrientedIdeal) : CombinatorialMapB (T.Tet × alternatingGroup (Fin 4))
    T.CuspVertex (Set.range fun x => s(x, cuspFlip hT x)) (T.Tet × Fin 4) where
  rot := cuspFlip hT * cuspTurn T
  flip := cuspFlip hT
  vert x := T.vertexAt ⟨(x.1, x.2.1 0, x.2.1 1), x.2.1.injective.ne (by decide)⟩
  edge := Set.rangeFactorization _
  face x := (x.1, x.2.1 0)
  flip_flip := Function.Involutive.toPerm_involutive _
  flip_ne x h := by
    have h2 : T.gluingPerm x.1 (x.2.1 2) (x.2.1 2) = x.2.1 2 := congrArg (fun y => y.2.1 2) h
    exact T.neighbourSide_ne x.1 (x.2.1 2)
      (Prod.ext (congrArg (fun y => y.1) h) ((T.gluingPerm_apply_self _ _).symm.trans h2))
  vert_surjective v := by
    obtain ⟨z, rfl⟩ := Quot.exists_rep v
    obtain ⟨x, rfl⟩ := (cuspCorner T).surjective z
    exact ⟨x, rfl⟩
  edge_surjective := Set.rangeFactorization_surjective
  face_surjective := by
    rintro ⟨t, a⟩
    obtain ⟨c, hc⟩ := exists_ne a
    obtain ⟨π, hπ, rfl, rfl⟩ := TuraevViro.GluedTetrahedra.exists_even_ordering a c hc.symm
    exact ⟨(t, ⟨π, Perm.mem_alternatingGroup.2 hπ⟩), rfl⟩
  vert_eq_iff := vertexAt_cuspCorner_eq_iff hT
  edge_eq_iff x y := by
    rw [Subtype.ext_iff, Set.rangeFactorization_coe, Set.rangeFactorization_coe]
    exact SameCycle.sym2_eq_iff (Function.Involutive.toPerm_involutive _) x y
  face_eq_iff x y := by
    rw [mul_inv_rev, inv_mul_cancel_right, Perm.sameCycle_inv, cuspTurn_sameCycle]

/-- The edge of a triangulation that ends at a given vertex of the cusp triangulation: the corner on
the edge `{a, c}` of the truncation triangle at the vertex `a` of a tetrahedron gives the edge of
the triangulation that `{a, c}` is part of.

See more: ghrs-1-efficient-triangulations p.19 -/
def cuspVertexEdge (v : T.CuspVertex) : T.Edge :=
  Quot.lift (fun x : T.Corner => T.edge x.1.1 ⟨{x.1.2.1, x.1.2.2}, Finset.card_pair x.2⟩)
    (fun x y ⟨f, ht, ha, hc, hy⟩ => Quot.sound ⟨f, ht, by simp [ha.symm, hc.symm], by simp [hy],
      by simp [hy, Finset.image_insert]⟩) v

end Published3.GluedTetrahedra
