import Canon.Other.Proofs.Lemmas.Manifold.DiscModel.Monogon
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArcShape
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.MullerBasis
import Canon.Other.Proofs.Lemmas.Skein.Stated.Embedding
import Canon.Other.Proofs.Lemmas.Skein.StatedSmall.DiscDiagram
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.LayeredMap

/-!
# Müller's basis of the monogon

On a disc with one marked point on the boundary every arc and every loop of an embedded diagram
without double points is trivial, so there is no bad arc and Müller's basis consists of the unit.
It is linearly independent as soon as the stated skein algebra of the bigon, in which the monogon
embeds, has an algebra map to the ring.

## Main results

* `Canon.Skein.Tangle.IsSimple.numArcs_eq_zero_of_monogon`
* `Canon.Skein.ReducedStatedSkeinAlgebra.linearIndepOn_signedMullerBasis_monogon`
* `Canon.Skein.StatedSkeinAlgebra.exists_algHom_monogon_bigon`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {S : MarkedSurface} (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1) {q : S.carrier}

include e in
/-- A simple diagram on the monogon has no arc. -/
theorem Tangle.IsSimple.numArcs_eq_zero_of_monogon (hM : S.BoundaryMarked)
    (hq : S.marked = {q}) {T : Tangle S.punctured} (hT : T.IsSimple) : T.numArcs = 0 := by
  refine Nat.eq_zero_of_not_pos fun hn => ?_
  set i : Fin T.numArcs := ⟨0, hn⟩
  obtain ⟨p, hp, h₁⟩ := hT.exists_marked_lineHeight_nonpos e hM i false
  obtain ⟨p', hp', h₂⟩ := hT.exists_marked_lineHeight_nonpos e hM i true
  rw [hq, Finset.mem_singleton] at hp hp'
  rw [hp] at h₁
  rw [hp'] at h₂
  set a := T.discEnd e (i, false)
  set b := T.discEnd e (i, true)
  have hne : a ≠ b := hT.1.discEnd_ne e (by simp)
  have hqn : ‖(e q : ℂ)‖ = 1 :=
    (MarkedSurface.norm_eq_one_iff_mem_boundary e q).2 (hM (by simp [hq]))
  have h0 : lineHeight a b (e q) = 0 := by
    have : lineHeight b a (e q) = -lineHeight a b (e q) := by
      simp [lineHeight, Complex.mul_im]; ring
    change lineHeight a b (e q) ≤ 0 at h₁
    change lineHeight b a (e q) ≤ 0 at h₂
    linarith
  have hmem := mem_segment_of_lineHeight_eq_zero (T.norm_discEnd e _) (T.norm_discEnd e _) hne
    hqn.le h0
  rw [← insert_endpoints_openSegment] at hmem
  have hend : ∀ c, (e q : ℂ) ≠ T.discEnd e (i, c) := fun c h =>
    (T.endPoint (i, c)).proj.1.2 <| by
      rw [← e.injective (Subtype.ext h)]
      simp [hq]
  rcases hmem with h | h | h
  · exact hend false h
  · exact hend true h
  · have := openSegment_subset_ball_of_ne
      (mem_closedBall_zero_iff.2 (T.norm_discEnd e (i, false)).le)
      (mem_closedBall_zero_iff.2 (T.norm_discEnd e (i, true)).le) hne h
    exact (mem_ball_zero_iff.1 this).ne hqn

include e in
/-- The monogon has no bad arc. -/
theorem not_isBadArc_of_monogon (hM : S.BoundaryMarked) (hq : S.marked = {q})
    (α : StatedTangle S.punctured) : ¬IsBadArc S α := by
  rintro ⟨⟨p, hp⟩, hn⟩
  obtain ⟨hl, ha⟩ := hp.numLoops_eq_zero_and_numArcs_eq_one
  have := Tangle.IsSimple.numArcs_eq_zero_of_monogon e hM hq
    (T := α.toTangle) ⟨hp.isEmbeddedDiagram, fun i => absurd i.isLt (by omega), hn⟩
  omega

include e in
/-- The class of a simple diagram on the monogon is one. -/
theorem StatedSkeinAlgebra.mk_eq_one_of_monogon {R : Type*} [CommRing R] (u : Rˣ)
    (hM : S.BoundaryMarked) (hq : S.marked = {q}) {α : StatedTangle S.punctured}
    (hα : α.toTangle.IsSimple) : mk S.puncturedOrientation u α = 1 := by
  have h0 : α.numLoops = 0 ∧ α.numArcs = 0 :=
    ⟨Tangle.IsSimple.numLoops_eq_zero_of_disc e hM hα,
      Tangle.IsSimple.numArcs_eq_zero_of_monogon e hM hq hα⟩
  rw [← mk_empty]
  refine mk_eq_of_isIsotopic
    (StatedTangle.isIsotopic_of_support_eq ?_ fun p => absurd p.1.isLt (by omega))
  rw [(Tangle.support_eq_empty_iff _).2 h0, (Tangle.support_eq_empty_iff _).2 ⟨rfl, rfl⟩]

namespace ReducedStatedSkeinAlgebra

variable {R : Type*} [CommRing R] (u : Rˣ)

include e in
/-- Müller's basis of the monogon is linearly independent if the stated skein algebra has an
algebra map to the ring of coefficients. -/
theorem linearIndepOn_signedMullerBasis_monogon_of_algHom (hM : S.BoundaryMarked)
    (hq : S.marked = {q}) (χ : StatedSkeinAlgebra S.puncturedOrientation u →ₐ[R] R) :
    LinearIndepOn R id (signedMullerBasis S u) := by
  obtain ⟨g, -⟩ := exists_comp_quotientMap_eq (f := χ)
    fun α hα => absurd hα (not_isBadArc_of_monogon e hM hq α)
  have hsub : signedMullerBasis S u ⊆ {(1 : ReducedStatedSkeinAlgebra S u)} := by
    rintro _ ⟨α, hα, rfl⟩
    rw [mem_singleton_iff, mk, StatedSkeinAlgebra.mk_eq_one_of_monogon e u hM hq hα.1, map_one]
  refine LinearIndepOn.mono (linearIndepOn_iff.2 fun l hl hl0 => Finsupp.ext fun x => ?_) hsub
  have hs : l.support ⊆ {(1 : ReducedStatedSkeinAlgebra S u)} := by
    exact_mod_cast (Finsupp.mem_supported R l).1 hl
  rw [Finsupp.support_subset_singleton.1 hs] at hl0 ⊢
  have h1 : l 1 = 0 := by simpa using congrArg g hl0
  simp [h1]

include e in
/-- The stated skein algebra of the monogon maps to that of the bigon. -/
theorem _root_.Canon.Skein.StatedSkeinAlgebra.exists_algHom_monogon_bigon (hM : S.BoundaryMarked)
    (hq : S.marked = {q}) :
    Nonempty (StatedSkeinAlgebra S.puncturedOrientation u →ₐ[R] BigonSkeinAlgebra u) := by
  obtain ⟨f, hf, hs, ho, he⟩ := MarkedSurface.exists_monogon_embedding e hM (by simp [hq])
  obtain ⟨ψ, hψ, -⟩ := exists_diffeomorph_range hf hs ho
  have hb : ∀ x, (𝓡∂ 2).IsBoundaryPoint (f x) → (𝓡∂ 2).IsBoundaryPoint x := fun x hx => by
    rw [← isBoundaryPoint_diffeomorph ψ,
      ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val, hψ]
    exact hx
  obtain ⟨g, -⟩ := StatedSkeinAlgebra.exists_embeddingHom u (R := R) hf hs ho fun x y h =>
    he x y (hb x (SameBoundaryEdge.mem_boundary h))
      (hb y (SameBoundaryEdge.mem_boundary (SameBoundaryEdge.symm h)))
  exact ⟨g⟩

include e in
/-- Müller's basis of the monogon is linearly independent if the stated skein algebra of the
bigon has an algebra map to the ring of coefficients. -/
theorem linearIndepOn_signedMullerBasis_monogon (hM : S.BoundaryMarked) (hq : S.marked = {q})
    (χ : BigonSkeinAlgebra u →ₐ[R] R) : LinearIndepOn R id (signedMullerBasis S u) :=
  let ⟨g⟩ := StatedSkeinAlgebra.exists_algHom_monogon_bigon e u hM hq
  linearIndepOn_signedMullerBasis_monogon_of_algHom e u hM hq (χ.comp g)

end ReducedStatedSkeinAlgebra

end Canon.Skein

end
