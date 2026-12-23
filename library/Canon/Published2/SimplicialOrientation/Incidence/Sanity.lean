import Canon.Lemmas.SimplicialComplex.OrderedSimplexFace
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryOrientation
import Canon.Published2.SimplicialOrientation.Incidence
import Canon.Published2.SimplicialOrientation.Link
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.OrderSign.Sanity

/-!
# Tests of the incidence numbers

The incidence numbers of the faces of an oriented simplex are the coefficients of its boundary. They
are the signs of the orientation of the link of the opposite vertex, and two simplices on either
side of a common face have opposite incidence numbers there.
-/

namespace Published2.SimplicialOrientation.IncidenceTests

open Geometry Geometry.SimplicialComplex

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
  {n : ℕ} (ω : K.Orientation (n + 1))

/-- In the simplex spanned by `w` and `v` the incidence number of `w` is the sign of `w` in the link
of `v`. -/
theorem incidence_insert (v : E) (w : Fin (n + 1) → E) :
    incidence ω (insert v (Finset.univ.image w)) w = (link ω v).toFun w := by
  change _ = ω.toFun (Fin.cons v w)
  by_cases hv : v ∈ Finset.univ.image w
  · -- a list with a repetition has the sign zero
    have h0 : ∀ u ∈ Finset.univ.image w, ω.toFun (Fin.cons u w) = 0 := fun u hu =>
      ω.toFun_eq_zero _ fun h => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hu
        exact Fin.succ_ne_zero i (h.1 (by simpa using hi))
    rw [h0 v hv, Finset.insert_eq_of_mem hv, incidence]
    exact Finset.sum_eq_zero fun u hu => by rw [h0 u hu, ite_self]
  · rw [incidence, Finset.sum_eq_single v, if_pos rfl]
    · intro u hu huv
      refine if_neg fun h => hv ?_
      have huw := Finset.mem_of_mem_insert_of_ne hu huv
      rw [Finset.insert_eq_of_mem huw] at h
      rw [h]
      exact Finset.mem_insert_self _ _
    · exact fun h => absurd (Finset.mem_insert_self _ _) h

/-- **The boundary of a simplex.** The face of the oriented simplex `u₀ … uₙ₊₁` without `uᵢ` has the
incidence number `(-1)ⁱ`. -/
theorem incidence_succAbove (u : Fin (n + 2) → E) (i : Fin (n + 2)) :
    incidence ω (Finset.univ.image u) (u ∘ i.succAbove) = (-1) ^ (i : ℕ) * ω.toFun u := by
  have himage : Finset.univ.image u = insert (u i) (Finset.univ.image (u ∘ i.succAbove)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Function.comp_apply]
    rw [Fin.exists_iff_succAbove i]
    simp [eq_comm]
  rw [himage, incidence_insert]
  exact ω.toFun_cons_succAbove u i

/-- Lists of points outside a simplex have the incidence number zero in it. -/
theorem incidence_eq_zero {s : Finset E} {w : Fin (n + 1) → E} (h : ¬ Finset.univ.image w ⊆ s) :
    incidence ω s w = 0 := by
  refine Finset.sum_eq_zero fun v _ => if_neg fun hs => h ?_
  rw [← hs]
  exact Finset.subset_insert _ _

/-- Two different simplices have opposite incidence numbers at a common face. -/
theorem incidence_opposite {a b : E} {w : Fin (n + 1) → E} (hab : a ≠ b)
    (ha : K.IsOrderedFace (Fin.cons a w : Fin (n + 2) → E))
    (hb : K.IsOrderedFace (Fin.cons b w : Fin (n + 2) → E)) :
    incidence ω (insert a (Finset.univ.image w)) w =
      -incidence ω (insert b (Finset.univ.image w)) w := by
  rw [incidence_insert, incidence_insert]
  refine ω.opposite a b w hab (K.down_closed ha.2 (fun x hx => ?_) ?_) ha hb
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, rfl⟩
  · exact Finset.univ_nonempty.image w

/-- If the vertices of the complex are ordered, the incidence number of the increasing list of the
vertices of a face is the sign that compares the order with the orientation of the boundary. -/
theorem incidence_eq_orderSigns [LinearOrder K.vertices] (μ : K.Simplices (n + 1))
    (κ : K.Simplices n) (h : κ.1 ⊆ μ.1) :
    incidence ω (μ.1.map (Function.Embedding.subtype _))
      (fun i => (κ.1.orderEmbOfFin κ.2.2 i : E)) = ω.orderSigns.2 μ κ := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (μ.1 \ κ.1).card = 1 by
    rw [Finset.card_sdiff_of_subset h, μ.2.2, κ.2.2, Nat.add_sub_cancel_left])
  have hvμ := Finset.mem_sdiff.1 (hv.ge (Finset.mem_singleton_self v))
  have hμ : μ.1 = insert v κ.1 := by
    rw [← Finset.sdiff_union_of_subset h, hv, Finset.insert_eq]
  have himage : μ.1.map (Function.Embedding.subtype _) =
      insert (v : E) (Finset.univ.image fun i => (κ.1.orderEmbOfFin κ.2.2 i : E)) := by
    rw [hμ, Finset.map_insert]
    exact congrArg (insert (v : E)) ((congrArg (Finset.map _)
      (Finset.map_orderEmbOfFin_univ κ.1 κ.2.2).symm).trans (by
        rw [Finset.map_map, Finset.map_eq_image]
        rfl))
  rw [himage, incidence_insert, OrderSignSanity.faceOrderSign_eq_toFun_cons ω μ κ h v hvμ.1 hvμ.2]
  rfl

/-- On the boundary of a triangle with the vertices `e₀, e₁, e₂` the oriented edge `e₁ e₂` has the
boundary `e₂ - e₁`. -/
theorem incidence_triangle :
    incidence (stdSimplexBoundary.orientation 1) {Finsupp.single 1 1, Finsupp.single 2 1}
      ![Finsupp.single 2 1] = 1 ∧
    incidence (stdSimplexBoundary.orientation 1) {Finsupp.single 1 1, Finsupp.single 2 1}
      ![Finsupp.single 1 1] = -1 ∧
    incidence (stdSimplexBoundary.orientation 1) {Finsupp.single 1 1, Finsupp.single 2 1}
      ![Finsupp.single 0 1] = 0 := by
  have h := stdSimplexBoundary.orientation_toFun_perm (1 : Equiv.Perm (Fin 3))
  rw [Equiv.Perm.sign_one, Units.val_one] at h
  set u : Fin 2 → (Fin 3 →₀ ℝ) := fun i => Finsupp.single i.succ 1
  have himage : Finset.univ.image u = {Finsupp.single 1 1, Finsupp.single 2 1} := by
    ext x
    simp [u, Fin.exists_fin_two, eq_comm]
  have key : ∀ i : Fin 2, incidence (stdSimplexBoundary.orientation 1)
      {Finsupp.single 1 1, Finsupp.single 2 1} (u ∘ i.succAbove) = (-1) ^ (i : ℕ) := fun i => by
    rw [← himage, incidence_succAbove]
    exact (congrArg _ h).trans (mul_one _)
  refine ⟨?_, ?_, incidence_eq_zero _ fun h0 => ?_⟩
  · exact (congrArg _ (funext fun j => by fin_cases j; rfl)).trans (key 0)
  · exact (congrArg _ (funext fun j => by fin_cases j; rfl)).trans (key 1)
  · have h1 := h0 (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
    simp [Finsupp.single_left_inj] at h1

end Published2.SimplicialOrientation.IncidenceTests
