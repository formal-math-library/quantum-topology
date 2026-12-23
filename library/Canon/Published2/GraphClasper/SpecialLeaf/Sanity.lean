/-
Tests for special leaves.
-/
import Canon.Lemmas.Links2.Clasper.LinkedRings
import Canon.Manifold3.FiniteType
import Canon.Published2.GraphClasper.SpecialLeaf

/-!
# Tests of `Canon.Published2.GraphClasper.SpecialLeaf`

The example is a Y-graph with three special leaves.  A leaf that lies in a plane has framing `0`, so
it is not special, and neither is a leaf with framing `1` that is linked with another leaf.
-/

namespace Published2.SpecialLeafSanity

open Clasper GraphClasper Set
open scoped Manifold

/-- Example.  The clasper `Clasper.ringY` is a Y-graph. -/
theorem isYGraph_ringY : ringY.IsYGraph :=
  ⟨rfl, rfl, rfl, isConnected_ringY_carrier⟩

/-- Example.  The three leaves of this Y-graph, flat annuli that are turned once about their cores,
are special with framing `1`. -/
theorem isSpecialLeaf_ringY : ∀ k : Fin 3, IsSpecialLeaf ringY k 1 := fun k =>
  ⟨ringFrame k, ringTurn, 1 / 16, by norm_num, (ringFrame k).isOpenEmbedding,
    fun p => (smoothPosAt_ringFrame k p).contMDiffAt,
    fun p => (smoothPosAt_ringFrame k p).preservesAt, mapDegree_ringTurn,
    fun z _ hs => ringFrame_mem_leaf k z hs, ⟨1, k, ringFrame_mem_edge k⟩,
    disjoint_ringFrame_disc k ringY_leaf_subset⟩

/-- Non-example.  A leaf that lies in the plane of height `0` is not special. -/
theorem not_isSpecialLeaf_of_flat :
    ∀ (G : Clasper.GraphClasper stdOr (∅ : Set (ℝ × ℂ))) (l : Fin G.numLeaves) (ε : ℤˣ),
      G.leaf l ⊆ {p | p.1 = 0} → ¬ IsSpecialLeaf G l ε := by
  rintro G l ε hflat ⟨e, u, r, hr, he, -, -, hu, hcollar, -, -⟩
  have hs : 0 < min r (1 / 20) := lt_min hr (by norm_num)
  have h0 (z : Circle) : (e (0, z)).1 = 0 := hflat (by simpa using hcollar z 0 ⟨le_rfl, hr.le⟩)
  have h1 (z : Circle) : (e (-(min r (1 / 20) * (u z : ℂ).im),
      (1 + min r (1 / 20) * (u z : ℂ).re : ℝ) * (z : ℂ))).1 = 0 :=
    hflat (hcollar z _ ⟨hs.le, min_le_left _ _⟩)
  refine ε.ne_zero (hu ▸ mapDegree_eq_zero_of_contraction he u hs (min_le_right _ _)
    (F := fun x => (x.1, (1 - (x.1 : ℝ) : ℂ) * (e (-(min r (1 / 20) * (u x.2 : ℂ).im),
      (1 + min r (1 / 20) * (u x.2 : ℂ).re : ℝ) * (x.2 : ℂ))).2)) ?_ (fun z => ?_) (fun z z' => ?_)
    fun x hx z h => hx (Subtype.ext ((congrArg Prod.fst h).trans (h0 z))))
  · have := he.continuous
    fun_prop
  · exact Prod.ext (h1 z).symm (by simp)
  · simp

/-- Non-example.  In the union `Clasper.linkedY` of two copies of the Y-graph `Clasper.ringY`, in
which a leaf of the second runs once through the first leaf of the first, this leaf is not special.
-/
theorem not_isSpecialLeaf_linkedY :
    ∀ ε : ℤˣ, ¬ IsSpecialLeaf linkedY (Fin.castAdd 3 (0 : Fin 3)) ε := by
  rintro ε ⟨e, u, r, hr, he, -, -, hu, hcollar, -, hdisc⟩
  rw [leaf_linkedY] at hcollar hdisc
  refine ε.ne_zero (hu ▸ mapDegree_eq_zero_of_disjoint_swappedY he u hr hcollar fun w hw h => ?_)
  have h1 : e (0, w) ∈ swappedY.carrier := Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨_, h⟩)))
  have h2 : e (0, w) ∉ ringY.leaf (0 : Fin 3) := fun h3 =>
    disjoint_left.1 disjoint_ringSwap_ringY (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨_, h3⟩))))
      (carrier_swappedY ▸ h1)
  rcases hw.lt_or_eq with hw | hw
  · exact disjoint_left.1 hdisc ⟨(0, w), ⟨rfl, mem_ball_zero_iff.2 hw⟩, rfl⟩
      (Or.inl ⟨carrier_linkedY ▸ Or.inr h1, h2⟩)
  · exact h2 (by simpa using hcollar ⟨w, mem_sphere_zero_iff_norm.2 hw⟩ 0 ⟨le_rfl, hr.le⟩)

end Published2.SpecialLeafSanity
