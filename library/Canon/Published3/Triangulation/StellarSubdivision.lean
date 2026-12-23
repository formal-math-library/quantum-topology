import Canon.Published3.Triangulation.StellarComplex

/-!
# Stellar subdivision of a triangulation

The stellar subdivision of a complex at a simplex `s` triangulates the same space: the new vertex is
the barycentre of `s`.

## Main definitions

* `Published3.stellarHomeomorph`: the homeomorphism of the geometric realisations.
* `Published3.stellarTriangulation`: the stellar subdivision of a triangulation of a space.
-/

open Finset

namespace Published3

section Complex

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)) (hs : s ∈ K.faces)

/-- The **homeomorphism** from the geometric realisation of the stellar subdivision of `K` at `s`
onto that of `K`. It is linear on every simplex, fixes the vertices of `K` and sends the new vertex
to the barycentre of `s`.

See more: standard notion (Lickorish, Simplicial moves on complexes and manifolds, arXiv:math/9911256, Section
3 (starring); Section 2 (subdivision) (after Alexander, 1930); Friedl, Algebraic topology I-VI) -/
noncomputable def stellarHomeomorph (h : 1 < s.card) :
    (stellarComplex K s hs h).stdRealization ≃ₜ K.stdRealization where
  toFun y := ⟨fun i => y.1 i.castSucc + if i ∈ s then y.1 (Fin.last n) / s.card else 0,
    AbstractSimplicialComplex.stellar_mem hs y.2⟩
  invFun x := ⟨Fin.snoc (α := fun _ => ℝ)
      (fun i => x.1 i - if i ∈ s then s.inf' (K.isRelLowerSet_faces hs).1 x.1 else 0)
      (s.card * s.inf' (K.isRelLowerSet_faces hs).1 x.1),
    AbstractSimplicialComplex.stellar_symm_mem hs x.2⟩
  left_inv y := by
    have h0 : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine Subtype.ext (funext fun j => ?_)
    dsimp only
    rw [AbstractSimplicialComplex.inf'_stellar _ y.2]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_last, mul_div_cancel₀ _ h0]
    · rw [Fin.snoc_castSucc, add_sub_cancel_right]
  right_inv x := by
    have h0 : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine Subtype.ext (funext fun i => ?_)
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_div_cancel_left₀ _ h0, sub_add_cancel]
  continuous_toFun := by
    have hc (j) : Continuous fun y : (stellarComplex K s hs h).stdRealization => y.1 j :=
      (continuous_apply j).comp continuous_subtype_val
    refine Continuous.subtype_mk (continuous_pi fun i => (hc _).add ?_) _
    split_ifs
    exacts [(hc _).div_const _, continuous_const]
  continuous_invFun := by
    have hc (i) : Continuous fun x : K.stdRealization => x.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    have hm : Continuous fun x : K.stdRealization => s.inf' (K.isRelLowerSet_faces hs).1 x.1 :=
      Continuous.finset_inf'_apply (K.isRelLowerSet_faces hs).1 fun i _ => hc i
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      exact continuous_const.mul hm
    · simp only [Fin.snoc_castSucc]
      refine (hc i).sub ?_
      split_ifs
      exacts [hm, continuous_const]

end Complex

/-- The **stellar subdivision** of a triangulation `T` of the space `X` at a simplex `s` with at
least two vertices, as a triangulation of `X`. The new vertex is the barycentre of `s`.

See more: barrett-westbury-pl-invariants p.17 -/
noncomputable def stellarTriangulation {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (s : Finset (Fin T.numVertices)) (hs : s ∈ T.faces) (h : 1 < s.card) : TriangulationB X :=
  .ofHomeomorph (stellarComplex T.complex s hs h)
    ((stellarHomeomorph T.complex s hs h).trans T.toHomeomorph)

end Published3
