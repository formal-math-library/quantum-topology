import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Skein.MarkedCapping.AlgHom

/-!
# Marking every boundary circle

With one more mark on each boundary circle without marked points, a marked surface with its marks
on the boundary becomes a punctured bordered surface, and its reduced skein algebra is a retract
of that of the new surface.

## Main results

* `Canon.MarkedSurface.exists_punctured_bordered_retraction`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable (S : MarkedSurface)

/-- The boundary of a marked surface has finitely many circles. -/
theorem finite_boundaryCircles :
    {C : Set S.carrier | ∃ x ∈ S.boundary, C = connectedComponentIn S.boundary x}.Finite := by
  have hb : manifoldBoundary 2 S.carrier = S.boundary := manifoldBoundary_eq_boundary
  obtain ⟨hfin, -⟩ := (isTopologicalManifold (S := S)).boundary_circles
  rw [hb] at hfin
  let c : ConnectedComponents S.boundary → Set S.carrier := Quotient.lift
    (fun x : S.boundary => connectedComponentIn S.boundary x.1) fun x y h => by
      have hy : (y : S.carrier) ∈ connectedComponentIn S.boundary x.1 := by
        rw [connectedComponentIn_eq_image x.2]
        exact ⟨y, (h : connectedComponent x = connectedComponent y) ▸ mem_connectedComponent, rfl⟩
      exact connectedComponentIn_eq hy
  refine (finite_range c).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨ConnectedComponents.mk ⟨x, hx⟩, rfl⟩

/-- A connected marked surface with its marks on the boundary, with marked points or boundary,
gets marks on all boundary circles, so that its reduced skein algebra is a retract of the new
one. -/
theorem exists_punctured_bordered_retraction [ConnectedSpace S.carrier] (hS : S.BoundaryMarked)
    (hne : S.marked.Nonempty ∨ S.boundary.Nonempty) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ T : MarkedSurface, ConnectedSpace T.carrier ∧ T.IsPuncturedBordered ∧ T.BoundaryMarked ∧
      ∃ (incl : S.ReducedSkeinAlgebra R A →ₐ[R] T.ReducedSkeinAlgebra R A)
        (proj : T.ReducedSkeinAlgebra R A →ₐ[R] S.ReducedSkeinAlgebra R A),
        proj.comp incl = AlgHom.id R _ := by
  classical
  set 𝒞 := {C : Set S.carrier | (∃ x ∈ S.boundary, C = connectedComponentIn S.boundary x) ∧
    Disjoint (S.marked : Set S.carrier) C}
  have h𝒞 : 𝒞.Finite := S.finite_boundaryCircles.subset fun _ h => h.1
  choose pt hpt hptC using fun C : 𝒞 => C.2.1
  have hmem : ∀ C : 𝒞, pt C ∈ (C : Set S.carrier) := fun C =>
    (hptC C).symm ▸ mem_connectedComponentIn (hpt C)
  have := h𝒞.fintype
  let T : MarkedSurface :=
    { carrier := S.carrier
      orientation := S.orientation
      marked := S.marked ∪ Finset.univ.image pt }
  have hTm : ∀ x : S.carrier, x ∈ T.marked ↔ x ∈ S.marked ∨ ∃ C, pt C = x := fun x => by
    simp [T]
  have hclosed : IsClosed (⋃ C ∈ 𝒞, C) := by
    refine h𝒞.isClosed_biUnion ?_
    rintro C ⟨⟨x, hx, rfl⟩, -⟩
    have hb : IsClosed S.boundary := by
      have h : IsClosed (manifoldBoundary 2 S.carrier) := isClosed_manifoldBoundary
      rw [manifoldBoundary_eq_boundary] at h
      exact h
    rw [connectedComponentIn_eq_image hx]
    exact hb.isClosedMap_subtype_val _ isClosed_connectedComponent
  let U : TopologicalSpace.Opens S.carrier := ⟨(⋃ C ∈ 𝒞, C)ᶜ, hclosed.isOpen_compl⟩
  have hU : S.CarriesLinks U := fun x hx => by
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 (not_not.1 hx)
    obtain ⟨y, hy, rfl⟩ := hC.1
    refine .inr ⟨connectedComponentIn_subset _ _ hxC, fun z hz hzU => hzU ?_⟩
    exact mem_iUnion₂.2 ⟨_, hC, by rwa [connectedComponentIn_eq hxC]⟩
  have hold : ∀ x ∈ U, x ∈ T.marked → x ∈ S.marked := fun x hx h =>
    ((hTm x).1 h).resolve_right fun ⟨C, hC⟩ => hx (mem_iUnion₂.2 ⟨_, C.2, hC ▸ hmem C⟩)
  have hin : ∀ x ∈ S.marked, x ∈ U := fun x hx h => by
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 hC.2 hx hxC
  let E : LinkTransfer S T :=
    { source := U
      target := U
      toDiffeomorph := Diffeomorph.refl (𝓡∂ 2) U ∞
      isOrientationPreserving := isOrientationPreserving_id _
      marked_iff := fun x => ⟨hold x.1 x.2, fun h => (hTm x.1).2 (.inl h)⟩
      carriesLinks_source := hU
      carriesLinks_target := fun x hx => (hU x hx).imp
        (fun h => ⟨(hTm x).2 (.inl h.1), h.2⟩) id }
  have hboundary : T.BoundaryMarked := fun x hx => by
    rcases (hTm x).1 hx with h | ⟨C, rfl⟩
    exacts [hS h, hpt C]
  have hall : ∀ x ∈ S.boundary, ∃ p ∈ T.marked, p ∈ connectedComponentIn S.boundary x := by
    intro x hx
    by_cases hd : Disjoint (S.marked : Set S.carrier) (connectedComponentIn S.boundary x)
    · have hC : connectedComponentIn S.boundary x ∈ 𝒞 := ⟨⟨x, hx, rfl⟩, hd⟩
      exact ⟨pt ⟨_, hC⟩, (hTm _).2 (.inr ⟨_, rfl⟩), hmem ⟨_, hC⟩⟩
    · obtain ⟨p, hp, hpC⟩ := Set.not_disjoint_iff.1 hd
      exact ⟨p, (hTm p).2 (.inl hp), hpC⟩
  refine ⟨T, ‹ConnectedSpace S.carrier›, ⟨?_, hall⟩, hboundary,
    E.exists_retraction R A fun α hα => hU.isLinkIn (fun b hb _ => hin b hb) hα⟩
  rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact ⟨x, (hTm x).2 (.inl hx)⟩
  · obtain ⟨p, hp, -⟩ := hall x hx
    exact ⟨p, hp⟩

end Canon.MarkedSurface

end
