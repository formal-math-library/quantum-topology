import Canon.Jacobi.Coproduct.Sanity
import Canon.Lemmas.Checks.ConnectedElements
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.WheelGraph
import Canon.Lemmas.Links3.Jacobi.OpenBialgebra
import Canon.Published3.Jacobi.PrimitivePart
import Canon.RingTheory.HopfAlgebra.Graded.PrimitiveProjection

/-!
# Tests for the primitive open Jacobi diagrams

* Values: the connected diagrams of degree `n` are primitive of degree `n`, among them the strut and
  the wheel with `n` spokes. Two struts are not primitive over the rationals, and there is nothing
  in degree `0`.
* Theorem: over a field of characteristic zero the connected diagrams span the primitive space, in
  each degree and in all degrees together. In characteristic three this fails: three struts are
  primitive, and no combination of connected diagrams.
* Link: the open diagrams form a bialgebra when `2` is invertible, and these are its primitive
  elements of degree `n` in the sense of `GradedBialgebra.primitiveComponent`.
-/

noncomputable section

namespace Published3.PrimitivePartSanity

open Jacobi TangleDiagram TangleSpace SmallDiagram TensorProduct

section Ring

variable (k : Type*) [CommRing k]

/-- Property. A connected diagram is primitive. -/
theorem of_mem_of_connected {D : TangleDiagram Unit} (hD : D.graph.Connected) :
    of k (fun _ => SiteKind.asterisk) D ∈ openPrimitivePart k D.degree :=
  ⟨of_mem_degreePart k _ D, (OpenBialgebra.coproduct_of_connected k hD).trans (add_comm _ _)⟩

/-- Value. The strut is primitive of degree `1`. -/
theorem strut_mem : of k (fun _ : Unit => SiteKind.asterisk) strut ∈ openPrimitivePart k 1 :=
  (show strut.degree = 1 from rfl) ▸ of_mem_of_connected k connected_strut

/-- Value. The wheel with `n` spokes is primitive of degree `n`. -/
theorem wheel_mem (n : ℕ) : wheel k (n + 1) ∈ openPrimitivePart k (n + 1) :=
  ⟨wheel_mem_degreePart k (n + 1), (of_mem_of_connected k (wheelGraph_connected n)).2⟩

/-- Value. There is no primitive element but zero in degree `0`. -/
theorem openPrimitivePart_zero : openPrimitivePart k 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hle : degreePart k (fun _ : Unit => SiteKind.asterisk) 0 ≤
      Submodule.span k {of k _ (TangleDiagram.empty Unit)} := Submodule.span_le.2 fun _ ⟨D, hD, h⟩ => by
    obtain ⟨hV, hL⟩ := isEmpty_of_degree_eq_zero D hD
    rw [h, of_iso (iso_empty_of_isEmpty D)]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hle hx.1)
  have h := CoproductTest.lift_vertexFree_coproduct k (c • of k _ (TangleDiagram.empty Unit))
  rw [hx.2] at h
  have he : Fintype.card (TangleDiagram.empty Unit).V = 0 ∧
    Fintype.card (TangleDiagram.empty Unit).L = 0 := ⟨rfl, rfl⟩
  simpa [vertexFree_of, he] using h

end Ring

section Field

variable (k : Type*) [Field k] [CharZero k]

/-- Theorem. Over a field of characteristic zero an element is primitive exactly if it is a
combination of connected diagrams. -/
theorem coproduct_eq_iff (x : OpenSpace k) :
    OpenSpace.coproduct k x = of k _ (TangleDiagram.empty Unit) ⊗ₜ x +
        x ⊗ₜ of k _ (TangleDiagram.empty Unit) ↔
      x ∈ FurtherTheory.connectedPart k (fun _ : Unit => SiteKind.asterisk) := by
  rw [add_comm]
  exact (Checks.ConnectedElements.mem_connectedPart_iff (fun _ => Or.inr rfl) (fun _ => by decide)
    x).symm

/-- Theorem. Over a field of characteristic zero the part of degree `n` is spanned by the connected
diagrams of degree `n`. -/
theorem openPrimitivePart_eq_span (n : ℕ) :
    openPrimitivePart k n = Submodule.span k {x | ∃ D : TangleDiagram Unit,
      D.graph.Connected ∧ D.degree = n ∧ x = of k (fun _ => SiteKind.asterisk) D} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · rw [← degreeComponent_of_mem k _ hx.1]
    refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_)
      ((coproduct_eq_iff k x).1 hx.2)
    · rintro _ ⟨D, hD, rfl⟩
      rw [degreeComponent_of]
      split_ifs with hn
      · exact Submodule.subset_span ⟨D, hD, hn, rfl⟩
      · exact Submodule.zero_mem _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · rw [map_add]
      exact Submodule.add_mem _ ha hb
    · rw [map_smul]
      exact Submodule.smul_mem _ c ha
  · rintro _ ⟨D, hD, rfl, rfl⟩
    exact of_mem_of_connected k hD

/-- Theorem. Over a field of characteristic zero the primitive space is the sum of its parts. -/
theorem mem_iSup_openPrimitivePart_iff (x : OpenSpace k) :
    x ∈ ⨆ n, openPrimitivePart k n ↔
      OpenSpace.coproduct k x = of k _ (TangleDiagram.empty Unit) ⊗ₜ x +
        x ⊗ₜ of k _ (TangleDiagram.empty Unit) := by
  rw [coproduct_eq_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (iSup_le fun n y hy => (coproduct_eq_iff k y).1 hy.2 :
      ⨆ n, openPrimitivePart k n ≤ _) h
  · refine (Submodule.span_le.mpr ?_ : FurtherTheory.connectedPart k _ ≤ _) h
    rintro _ ⟨D, hD, rfl⟩
    exact Submodule.mem_iSup_of_mem D.degree (of_mem_of_connected k hD)

end Field

/-- Value. Two struts side by side are not primitive over the rationals. -/
theorem parallelChords_notMem :
    of ℚ (fun _ : Unit => SiteKind.asterisk) parallelChords ∉ openPrimitivePart ℚ 2 := fun h =>
  OpenBialgebra.notMem_connectedPart ℚ parallelChords rfl (by decide) ((coproduct_eq_iff ℚ _).1 h.2)

/-- Link. When `2` is invertible, the open diagrams form a bialgebra, and this is its primitive part
of degree `n` in the sense of `GradedBialgebra.primitiveComponent`. -/
theorem openPrimitivePart_eq_primitiveComponent (k : Type*) [CommRing k] [Invertible (2 : k)]
    (n : ℕ) :
    letI := OpenBialgebra.bialgebra k
    openPrimitivePart k n = GradedBialgebra.primitiveComponent
      (degreePart k (fun _ : Unit => SiteKind.asterisk)) n :=
  rfl

/-- Value. In characteristic three the cube of the strut, the diagram of three struts, is primitive
of degree three, but it is no combination of connected diagrams. -/
theorem strut_pow_three [Invertible (2 : ZMod 3)] :
    (of (ZMod 3) _ strut : OpenSpace (ZMod 3)) ^ 3 ∈ openPrimitivePart (ZMod 3) 3 ∧
      (of (ZMod 3) _ strut : OpenSpace (ZMod 3)) ^ 3 ∉
        FurtherTheory.connectedPart (ZMod 3) (fun _ : Unit => SiteKind.asterisk) := by
  have hd := SetLike.pow_mem_graded 3 (strut_mem (ZMod 3)).1
  rw [smul_eq_mul, mul_one] at hd
  exact ⟨⟨hd, OpenBialgebra.comulHom_strut_pow_three⟩, OpenBialgebra.strut_pow_three_notMem⟩

end Published3.PrimitivePartSanity

end
