import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular

/-!
# The orientation of the link of a vertex

An orientation of a simplicial complex `K` in dimension `n + 1` orients the link of every vertex
in dimension `n`. For an oriented combinatorial `(n + 1)`-manifold this is the orientation that the
link of `v`, a sphere, has as the boundary of the star of `v`, a ball.

* `Published2.SimplicialOrientation.link`: the orientation of the link of a vertex.
-/

noncomputable section

namespace Published2.SimplicialOrientation

open Geometry

private theorem cons_cons_comp_swap {α : Type*} (x y : α) {n : ℕ} (g : Fin n → α) :
    (Fin.cons x (Fin.cons y g : Fin (n + 1) → α) : Fin (n + 2) → α) ∘ Equiv.swap 0 1 =
      Fin.cons y (Fin.cons x g : Fin (n + 1) → α) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [Equiv.swap_apply_left]
  · simp [Equiv.swap_apply_right]
  · have h0 : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have h1 : k.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h)
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}

private theorem isOrderedFace_link_iff (v : E) {n : ℕ} (w : Fin (n + 1) → E) :
    (K.link {v}).IsOrderedFace w ↔ K.IsOrderedFace (Fin.cons v w : Fin (n + 2) → E) := by
  have himage : Finset.univ.image (Fin.cons v w : Fin (n + 2) → E) =
      {v} ∪ Finset.univ.image w := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  rw [SimplicialComplex.IsOrderedFace, SimplicialComplex.IsOrderedFace, Fin.cons_injective_iff,
    himage]
  constructor
  · rintro ⟨hw, -, hdisj, hunion⟩
    refine ⟨⟨?_, hw⟩, hunion⟩
    rintro ⟨i, hi⟩
    exact Finset.disjoint_left.1 hdisj (Finset.mem_singleton_self v)
      (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
  · rintro ⟨⟨hv, hw⟩, hunion⟩
    refine ⟨hw, K.down_closed hunion Finset.subset_union_right
      (Finset.univ_nonempty.image w), Finset.disjoint_left.2 fun x hx hxw => hv ?_, hunion⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hxw
    exact ⟨i, hi.trans (Finset.mem_singleton.1 hx)⟩

/-- The orientation that the link of the vertex `v` inherits from an orientation `ω` of `K` of one
dimension more. An `n`-simplex of the link, with vertices `w₀, …, wₙ`, is the face opposite to `v`
of the simplex of `K` with vertices `v, w₀, …, wₙ`, and it gets the orientation of the boundary of
that simplex.

See more: standard textbooks
Convention: the list `w₀, …, wₙ` is positive in the link when `v, w₀, …, wₙ` is positive in `K`, which is the rule that the outward normal comes first; for a point `v` that is no vertex of `K` the link has no simplices and every sign is `0`. -/
def link {n : ℕ} (ω : K.Orientation (n + 1)) (v : E) : (K.link {v}).Orientation n where
  toFun w := ω.toFun (Fin.cons v w)
  toFun_eq_zero w hw := ω.toFun_eq_zero _ fun h => hw ((isOrderedFace_link_iff v w).2 h)
  toFun_eq_one_or w hw := ω.toFun_eq_one_or _ ((isOrderedFace_link_iff v w).1 hw)
  toFun_comp_perm w π := by
    have h := ω.toFun_comp_perm (Fin.cons v w) (Equiv.Perm.decomposeFin.symm (0, π))
    rw [Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul] at h
    rw [← h]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  opposite a b g hab hg ha hb := by
    have hswap (x : E) : ω.toFun (Fin.cons v (Fin.cons x g : Fin (n + 1) → E)) =
        -ω.toFun (Fin.cons x (Fin.cons v g : Fin (n + 1) → E)) := by
      have h := ω.toFun_comp_perm (Fin.cons x (Fin.cons v g : Fin (n + 1) → E))
        (Equiv.swap 0 1)
      rw [Equiv.Perm.sign_swap Fin.zero_ne_one, Units.val_neg, Units.val_one, neg_one_mul] at h
      rw [← h, cons_cons_comp_swap]
    have hface (x : E) (hx : (K.link {v}).IsOrderedFace (Fin.cons x g : Fin (n + 1) → E)) :
        K.IsOrderedFace (Fin.cons x (Fin.cons v g : Fin (n + 1) → E) : Fin (n + 2) → E) := by
      by_contra h
      have h1 := ω.toFun_eq_one_or _ ((isOrderedFace_link_iff v _).1 hx)
      rw [hswap x, ω.toFun_eq_zero _ h] at h1
      omega
    rw [hswap a, hswap b, ω.opposite a b (Fin.cons v g) hab ?_ (hface a ha) (hface b hb)]
    refine K.down_closed (hface a ha).2 (fun y hy => ?_) (Finset.univ_nonempty.image _)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, rfl⟩

end Published2.SimplicialOrientation
