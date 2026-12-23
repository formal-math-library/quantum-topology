import Canon.Lemmas.SimplicialComplex.SimplexBoundaryOrientation
import Canon.Published2.SimplicialOrientation.Link
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.OrderSign.Sanity
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular.Sanity

/-!
# Tests for the orientation of the link of a vertex

The orientation of a link is the one that an oriented simplex gives to its faces, the links of two
neighbouring vertices carry opposite orientations on their common simplices, and the orientations
of all links determine that of the complex. On a circle the link of a vertex is a pair of points
with opposite signs.
-/

namespace Published2.SimplicialOrientation.LinkSanity

open Geometry Geometry.SimplicialComplex

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}

/-- Link. In the link of a vertex `v` of a simplex `μ`, the face `κ` of `μ` opposite to `v` has the
orientation that `μ` induces on it, by the library's sign for a complex with ordered vertices. -/
theorem link_toFun_eq_orderSigns [LinearOrder K.vertices] {n : ℕ} (ω : K.Orientation (n + 1))
    (μ : K.Simplices (n + 1)) (κ : K.Simplices n) (hκ : κ.1 ⊆ μ.1) (v : K.vertices)
    (hv : v ∈ μ.1) (hvκ : v ∉ κ.1) :
    (link ω v).toFun (fun i => (κ.1.orderEmbOfFin κ.2.2 i : E)) = ω.orderSigns.2 μ κ :=
  (OrderSignSanity.faceOrderSign_eq_toFun_cons ω μ κ hκ v hv hvκ).symm

/-- Property. Reversing the orientation of the complex reverses that of the links. -/
theorem link_reverse {n : ℕ} (ω : K.Orientation (n + 1)) (v : E) :
    link ω.reverse v = (link ω v).reverse :=
  rfl

/-- Property. The links of two points `a` and `b` carry opposite orientations: the list `b, g` has
in the link of `a` the sign opposite to that of the list `a, g` in the link of `b`. -/
theorem link_toFun_cons {n : ℕ} (ω : K.Orientation (n + 1)) (a b : E) (g : Fin n → E) :
    (link ω a).toFun (Fin.cons b g : Fin (n + 1) → E) =
      -(link ω b).toFun (Fin.cons a g : Fin (n + 1) → E) := by
  have h := ω.toFun_comp_perm (Fin.cons b (Fin.cons a g : Fin (n + 1) → E)) (Equiv.swap 0 1)
  rw [Equiv.Perm.sign_swap Fin.zero_ne_one, Units.val_neg, Units.val_one, neg_one_mul] at h
  refine Eq.trans (congrArg ω.toFun (funext fun i => ?_)) h
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [Equiv.swap_apply_left]
  · simp [Equiv.swap_apply_right]
  · have h0 : k.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have h1 : k.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h)
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1]

/-- Property. The orientations of the links of the vertices determine that of the complex. -/
theorem eq_of_link_eq {n : ℕ} (ω ω' : K.Orientation (n + 1))
    (h : ∀ v ∈ K.vertices, link ω v = link ω' v) : ω = ω' := by
  ext f
  by_cases hf : K.IsOrderedFace f
  · have hv : f 0 ∈ K.vertices := K.down_closed hf.2
      (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem f (Finset.mem_univ 0)))
      (Finset.singleton_nonempty _)
    have h1 := congrArg (fun o => o.toFun (Fin.tail f)) (h _ hv)
    have h2 : (Fin.cons (f 0) (Fin.tail f) : Fin (n + 2) → E) = f := Fin.cons_self_tail f
    exact h2 ▸ h1
  · rw [ω.toFun_eq_zero f hf, ω'.toFun_eq_zero f hf]

/-- Example. The boundary of the standard simplex with the vertices `e₀, …, eₙ₊₂`, a sphere with
its boundary orientation: in the link of a vertex a list of the other vertices but one has the sign
of the permutation that starts with the missing vertex and the vertex of the link. -/
theorem link_stdSimplexBoundary {n : ℕ} (π : Equiv.Perm (Fin (n + 3))) :
    (link (stdSimplexBoundary.orientation (n + 1)) (Finsupp.single (π 1) 1)).toFun
      (fun i => Finsupp.single (π i.succ.succ) 1) = (Equiv.Perm.sign π : ℤ) := by
  rw [← stdSimplexBoundary.orientation_toFun_perm π]
  refine congrArg (stdSimplexBoundary.orientation (n + 1)).toFun (funext fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- Non-example. No orientation of the circle gives the sign `1` to both points of the link of
`e₀`. -/
theorem link_ne_one (ω : (stdSimplexBoundary 2).Orientation 1) :
    ¬ ((link ω (OrientationSanity.e 0)).toFun ![OrientationSanity.e 1] = 1 ∧
      (link ω (OrientationSanity.e 0)).toFun ![OrientationSanity.e 2] = 1) := by
  rintro ⟨h1, h2⟩
  exact OrientationSanity.not_exists_orientation_ordered ⟨ω, h1, by
    rw [(OrientationSanity.toFun_cycle ω).1]; exact h1, h2⟩

end Published2.SimplicialOrientation.LinkSanity
