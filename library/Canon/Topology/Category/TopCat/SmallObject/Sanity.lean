import Canon.Topology.Category.TopCat.SmallObject
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Order
import Mathlib.Analysis.InnerProductSpace.PiL2

open CategoryTheory Topology Filter

namespace Topology.Sanity

/-- The inclusion of the open point `True` into the Sierpiński space is a relative T1 inclusion:
the image need not be closed and the ambient space need not be T1. -/
theorem isRelativeT1Inclusion_sierpinski_true :
    IsRelativeT1Inclusion (fun _ : Unit => True) := by
  refine ⟨.of_subsingleton _, fun U _ b hb => ⟨{True}, isOpen_singleton_true, ?_, ?_⟩⟩
  · rintro _ ⟨_, _, rfl⟩
    rfl
  · intro h
    exact hb ⟨(), h.symm⟩

/-- The inclusion of the closed point `False` into the Sierpiński space is not a relative T1
inclusion: every open set containing `False` also contains `True`. -/
theorem not_isRelativeT1Inclusion_sierpinski_false :
    ¬ IsRelativeT1Inclusion (fun _ : Unit => False) := by
  intro h
  obtain ⟨V, hV, hUV, hTV⟩ := h.exists_isOpen_image_subset_notMem Set.univ isOpen_univ True
    (fun ⟨_, hy⟩ => of_eq_true hy)
  have hF : False ∈ V := hUV ⟨(), trivial, rfl⟩
  have hVn : V ∈ 𝓝 False := hV.mem_nhds hF
  rw [nhds_false, mem_top] at hVn
  exact hTV (hVn ▸ Set.mem_univ True)

/-- The continuous bijection from the discrete two-point space onto the Sierpiński space,
`b ↦ (b = true)`, is not a relative T1 inclusion: it is not an embedding, although every point
of `Prop` is in its image. -/
theorem not_isRelativeT1Inclusion_bool_sierpinski :
    ¬ IsRelativeT1Inclusion (fun b : Bool => b = true) := by
  intro h
  have h1 := h.isEmbedding.isInducing.nhds_eq_comap false
  simp only [Bool.false_eq_true, nhds_false, comap_top, nhds_discrete] at h1
  have h2 : ({false} : Set Bool) ∈ (⊤ : Filter Bool) := h1 ▸ mem_pure.2 rfl
  rw [mem_top] at h2
  have h3 : true ∈ ({false} : Set Bool) := h2 ▸ Set.mem_univ true
  exact absurd h3 (by simp)

/-- For a relative T1 inclusion `f : A → B`, every open `U ⊆ A` and every point `b ∉ f(A)` admit
an open `V ⊆ B` with `f⁻¹(V) = U` exactly and `b ∉ V` (Hovey's form of the condition). -/
theorem exists_isOpen_preimage_eq_of_isRelativeT1Inclusion {A B : Type}
    [TopologicalSpace A] [TopologicalSpace B] {f : A → B} (hf : IsRelativeT1Inclusion f)
    {U : Set A} (hU : IsOpen U) {b : B} (hb : b ∉ Set.range f) :
    ∃ V : Set B, IsOpen V ∧ f ⁻¹' V = U ∧ b ∉ V := by
  obtain ⟨W, hW, hAW, hbW⟩ := hf.exists_isOpen_image_subset_notMem Set.univ isOpen_univ b hb
  obtain ⟨V₀, hV₀, rfl⟩ := hf.isEmbedding.isInducing.isOpen_iff.1 hU
  refine ⟨V₀ ∩ W, hV₀.inter hW, ?_, fun h => hbW h.2⟩
  ext a
  simp only [Set.mem_preimage, Set.mem_inter_iff, and_iff_left_iff_imp]
  exact fun _ => hAW ⟨a, trivial, rfl⟩

/-- Every embedding into a T1 space is a relative T1 inclusion: for `b` outside the image, the
open set `B ∖ {b}` contains the image of every open subset of `A`.
Catalogue: ht-def-relative-t1-inclusion. -/
theorem isRelativeT1Inclusion_of_isEmbedding_prepWitness {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [T1Space B] {f : A → B} (hf : IsEmbedding f) :
    IsRelativeT1Inclusion f where
  isEmbedding := hf
  exists_isOpen_image_subset_notMem U _ b hb := by
    refine ⟨{b}ᶜ, isOpen_compl_singleton, ?_, fun h => h rfl⟩
    rintro _ ⟨a, _, rfl⟩ (h : f a = b)
    exact hb ⟨a, h⟩

/-- The inclusion of the unit circle into the closed unit disc of the Euclidean plane,
`S¹ → D²`, is a relative T1 inclusion: it is an embedding, and the disc is T1 (a metric
space). This is the boundary inclusion `|∂Δ²| → |Δ²|` up to homeomorphism; both spaces are
infinite and the image is a proper subset.
Original citation: Riehl, Categorical Homotopy Theory, §14.5.
See more: Dugger–Isaksen, Hypercovers in topology, arXiv:math/0111287, Appendix A, definition before
Lemma A.2; Lemma A.2.
Catalogue: ht-def-relative-t1-inclusion. -/
theorem isRelT1_circle_disc_prepWitness :
    IsRelativeT1Inclusion
      (Set.inclusion (Metric.sphere_subset_closedBall :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Metric.closedBall 0 1)) :=
  isRelativeT1Inclusion_of_isEmbedding_prepWitness (IsEmbedding.inclusion _)

end Topology.Sanity

namespace TopCat.Sanity

open Topology.Sanity

/-- The inclusion of the open point of the Sierpiński space, as a morphism of `TopCat`, is in
the class of relative T1 inclusions. -/
theorem relativeT1Inclusions_sierpinski_true :
    TopCat.relativeT1Inclusions
      (TopCat.ofHom ⟨fun _ : Unit => True, continuous_const⟩ : TopCat.of Unit ⟶ TopCat.of Prop) :=
  isRelativeT1Inclusion_sierpinski_true

/-- The inclusion of the closed point of the Sierpiński space, as a morphism of `TopCat`, is not
in the class of relative T1 inclusions. -/
theorem not_relativeT1Inclusions_sierpinski_false :
    ¬ TopCat.relativeT1Inclusions
      (TopCat.ofHom ⟨fun _ : Unit => False, continuous_const⟩ : TopCat.of Unit ⟶ TopCat.of Prop) :=
  not_isRelativeT1Inclusion_sierpinski_false

end TopCat.Sanity
