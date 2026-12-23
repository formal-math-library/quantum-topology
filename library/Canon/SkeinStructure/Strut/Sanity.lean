/-
Tests of the strut.
-/
import Canon.SkeinStructure.Strut
import Canon.Jacobi.WheelDiagram
import Canon.Jacobi.LoopPart
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.TangleSpace.Sanity
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.GlueStrut
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.Kontsevich.Nu

/-!
# Tests of the strut

* The strut has degree one and is not zero.
* Its graph is a tree: the part without loops keeps it and the parts with loops kill it.
* Every open diagram with two legs and no trivalent vertex has it as class, and its multiples are
  the whole part of degree one when `2` is invertible.
* The symmetrization sends it to the chord diagram `Θ` read as a closed diagram.
* It is the class of a diagram without trivalent vertices, so it is detected by the coefficient
  of such diagrams, with value `1`; the wheel with two spokes is not such a class.
-/

noncomputable section

namespace SkeinStructure

namespace StrutSanity

open Jacobi TangleSpace

variable (k : Type*) [CommRing k]

/-- Property. The strut has degree one. -/
theorem strut_mem_degreePart :
    strut k ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) 1 :=
  Submodule.subset_span ⟨SmallDiagram.strut, rfl, rfl⟩

/-- Value. The coefficient of vertex-free diagrams with two legs takes the value `1` on it. -/
theorem vertexFree_strut : vertexFree k (fun _ : Unit => SiteKind.asterisk) 2 (strut k) = 1 := by
  rw [strut, vertexFree_of]
  exact if_pos ⟨rfl, rfl⟩

/-- Non-example. The coefficient of vertex-free diagrams vanishes on the wheel with two spokes. -/
theorem vertexFree_wheel_two :
    vertexFree k (fun _ : Unit => SiteKind.asterisk) 2 (wheel k 2) = 0 := by
  rw [wheel, vertexFree_of]
  exact if_neg fun h => absurd h.1 (Fintype.card_pos (α := Fin 2)).ne'

/-- Property. The strut is not zero. -/
theorem strut_ne_zero [Nontrivial k] : strut k ≠ 0 :=
  TangleSpace.of_ne_zero_of_card_eq_zero k _ SmallDiagram.strut rfl

/-- Value. The strut is connected and has no loop. -/
theorem loopComponent_strut : loopComponent k 0 (strut k) = strut k := by
  rw [strut, loopComponent_of]
  exact if_pos ⟨by
    refine ⟨⟨Sum.inr (0 : Fin 2)⟩, fun a b => ?_⟩
    have h : ∀ a, SmallDiagram.strut.graph.Linked a (Sum.inr (0 : Fin 2)) := by
      rintro (v | l)
      · exact v.elim
      · fin_cases l
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨Sum.inr (1 : Fin 2), rfl, rfl⟩
    exact (h a).trans (Diagram.Linked.symm (h b)), rfl⟩

/-- Value. The strut has no part with loops. -/
theorem loopComponent_succ_strut (n : ℕ) : loopComponent k (n + 1) (strut k) = 0 := by
  rw [strut, loopComponent_of]
  refine if_neg fun h => ?_
  have h2 := h.2
  change Fintype.card Empty + 2 = Fintype.card (Fin 2) + 2 * (n + 1) at h2
  rw [Fintype.card_empty, Fintype.card_fin] at h2
  omega

/-- Characterization. An open diagram with two legs and no trivalent vertex has the strut as
class, whatever the names and the order of its legs. -/
theorem of_eq_strut (D : TangleDiagram Unit) (hV : Fintype.card D.V = 0)
    (hL : Fintype.card D.L = 2) :
    (TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) D : OpenSpace k) = strut k :=
  TangleSpace.of_iso (SmallDiagram.iso_strut_of_card _ D hV hL)

/-- Characterization. When `2` is invertible the part of degree one consists of the multiples of
the strut, the lollipop being zero. -/
theorem degreePart_one_eq_span_strut [Invertible (2 : k)] :
    TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) 1 =
      Submodule.span k {strut k} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (strut_mem_degreePart k))
  rintro _ ⟨D, hD, rfl⟩
  rcases D.card_of_degree_eq_one hD with ⟨hV, hL⟩ | ⟨hV, hL⟩
  · rw [SetLike.mem_coe, of_eq_strut k D hV hL]
    exact Submodule.mem_span_singleton_self _
  · obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hV
    obtain ⟨l, hl⟩ := Fintype.card_eq_one_iff.mp hL
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, D.graph.pair (Sum.inr l) = Sum.inl (v, i) := by
      rcases hp : D.graph.pair (Sum.inr l) with ⟨w, i⟩ | l'
      · exact ⟨i, by rw [hv w]⟩
      · exact absurd (by rw [hp, hl l']) (D.graph.pair_ne (Sum.inr l))
    rcases hp : D.graph.pair (Sum.inl (v, i + 1)) with ⟨w, j⟩ | l'
    · rw [TangleSpaceTest.of_eq_zero_of_loop D (hv w ▸ hp)]
      exact Submodule.zero_mem _
    · have h1 := congrArg D.graph.pair hp
      rw [D.graph.pair_pair, hl l', hi] at h1
      have h2 : i + 1 = i := congrArg Prod.snd (Sum.inl_injective h1)
      exact absurd h2 (by fin_cases i <;> decide)

/-- Value. The symmetrization of the strut is the chord diagram `Θ`, read as a closed diagram:
the book's correspondence between `s` and `Θ`. -/
theorem symmetrizationAt_strut (K : Type*) [Field K] [CharZero K] :
    symmetrizationAt K () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) (strut K) =
      ofChordSpace K (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk ![[0, 0]] (by decide))) :=
  (symmetrizationAt_of_strut K).trans (Jacobi.ofChordSpace_of_theta K).symm

end StrutSanity

end SkeinStructure

end
