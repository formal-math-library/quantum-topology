import Canon.FurtherTheory.ConnectedPart
import Canon.Jacobi.Coproduct.Sanity
import Canon.Jacobi.LegFiltration.Sanity
import Canon.Lemmas.SharedLemmasB.JacobiReading.TangleSpaces
import Canon.Lemmas.Jacobi.ClosedPrimitive
import Canon.Published2.JacobiDiagram.ConnectedPart
import Canon.Topology.Knot.Kontsevich.Basic

/-!
# Tests for the span of the connected diagrams

For one circle the span is the primitive space of the library, and in both bialgebras its elements
are primitive.  The spans of all degrees together are the connected elements, and they agree with
the connected part for diagrams with numbered half-edges.  A chord between two colours is
connected, two chords side by side are not.
-/

namespace Published2.JacobiDiagram.ConnectedPartSanity

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace Jacobi.SmallDiagram TensorProduct

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- For one circle the span of the connected diagrams is the primitive space `P_n` of the
library. -/
theorem connectedPart_circle (n : ℕ) :
    connectedPart k (fun _ : Unit => SiteKind.circle) n = primitivePart k n := rfl

/-- The spans of all degrees together are the span of all connected diagrams. -/
theorem iSup_connectedPart : ⨆ n, connectedPart k κ n = FurtherTheory.connectedPart k κ := by
  refine le_antisymm (iSup_le fun n => Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨D, hc, -, rfl⟩
    exact ⟨D, hc, rfl⟩
  · rintro _ ⟨D, hc, rfl⟩
    exact Submodule.mem_iSup_of_mem D.degree (Submodule.subset_span ⟨D, hc, rfl, rfl⟩)

open SharedLemmasB.JacobiReading in
/-- The connected diagrams on a skeleton are also connected as diagrams with numbered
half-edges. -/
theorem inclusion_mem_connectedPart {X : TangleSkeleton} {n : ℕ}
    {x : TangleSpace k (skeletonKinds (Sum.isLeft : Fin X.circles ⊕ Fin X.arcs → Bool))}
    (hx : x ∈ connectedPart k _ n) :
    inclusion X k (skeletonEquiv X k x) ∈ JacobiSpace.connectedPart k X Empty := by
  suffices h : connectedPart k _ n ≤ (JacobiSpace.connectedPart k X Empty).comap
    (inclusion X k ∘ₗ (skeletonEquiv X k).toLinearMap) from h hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hc, -, rfl⟩
  obtain ⟨E, h⟩ := exists_reads (D.toSupport.based Empty)
  refine Submodule.subset_span ⟨E, (isConnected_iff h).mpr hc, ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    skeletonEquiv_of (D := ⟨E, h.isBoundaryConnected⟩) h, inclusion, Submodule.mapQ_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The span of the connected diagrams of degree `n` lies in the part of degree `n`. -/
theorem connectedPart_le_degreePart (n : ℕ) : connectedPart k κ n ≤ degreePart k κ n :=
  Submodule.span_le.mpr fun _ ⟨D, _, hd, hx⟩ => hx ▸ hd ▸ of_mem_degreePart k _ D

/-- There is no connected diagram of degree zero. -/
theorem connectedPart_zero : connectedPart k κ 0 = ⊥ := by
  refine Submodule.span_eq_bot.mpr ?_
  rintro _ ⟨D, ⟨⟨a⟩, -⟩, hd, rfl⟩
  obtain ⟨hV, hL⟩ := D.isEmpty_of_degree_eq_zero hd
  exact a.elim hV.elim hL.elim

/-- A chord between two colours is connected, of degree one, and not zero. -/
theorem strut_mem_connectedPart :
    of k (fun _ : Unit => SiteKind.asterisk) strut
      ∈ connectedPart k (fun _ : Unit => SiteKind.asterisk) 1 :=
  Submodule.subset_span ⟨strut, LegFiltrationSanity.strut_connected, rfl, rfl⟩

/-- The span of the connected diagrams of degree one is not zero. -/
theorem connectedPart_one_ne_bot [Nontrivial k] :
    connectedPart k (fun _ : Unit => SiteKind.asterisk) 1 ≠ ⊥ := fun h =>
  of_ne_zero_of_card_eq_zero k _ strut rfl
    ((Submodule.mem_bot k).mp (h ▸ strut_mem_connectedPart k))

/-- The functional that finds the diagrams with `m > 2` legs and no trivalent vertex vanishes on
the connected diagrams. -/
theorem vertexFree_eq_zero {m : ℕ} (hm : 2 < m) {n : ℕ} {x : TangleSpace k κ}
    (hx : x ∈ connectedPart k κ n) : vertexFree k κ m x = 0 := by
  have hle : connectedPart k κ n ≤ LinearMap.ker (vertexFree k κ m) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hc, -, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of]
    refine if_neg fun hD => ?_
    have : IsEmpty D.V := Fintype.card_eq_zero_iff.mp hD.1
    have := PrimitiveSanity.card_legs_le_two_of_connected D.graph hc
    omega
  exact LinearMap.mem_ker.mp (hle hx)

/-- Two chords side by side have degree two, but their class is no combination of connected
diagrams, whatever the kind of the site. -/
theorem of_parallelChords_notMem [Nontrivial k] (κ : Unit → SiteKind) (n : ℕ) :
    of k κ parallelChords ∉ connectedPart k κ n := by
  intro h
  have h0 := vertexFree_eq_zero k κ (m := 4) (by norm_num) h
  rw [vertexFree_of, if_pos ⟨rfl, rfl⟩] at h0
  exact one_ne_zero h0

/-- The combinations of connected open diagrams are primitive. -/
theorem coproduct_eq {n : ℕ} {x : OpenSpace k}
    (hx : x ∈ connectedPart k (fun _ : Unit => SiteKind.asterisk) n) :
    OpenSpace.coproduct k x =
      x ⊗ₜ[k] of k _ (TangleDiagram.empty Unit) + of k _ (TangleDiagram.empty Unit) ⊗ₜ[k] x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hc, -, rfl⟩
    exact CoproductTest.coproduct_of_connected k D hc
  · simp
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_tmul, tmul_add]
    abel
  · intro r a _ ha
    rw [map_smul, ha, smul_add, smul_tmul', tmul_smul]

end Published2.JacobiDiagram.ConnectedPartSanity
