/-
Every layout of a choice lays out a triangulation.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Existence
import Canon.ThreeDIndex.Invariance.Proofs.Classification.LaidOut
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.Filled
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.FromLayout
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.Lifts
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.Unfolding

/-!
# Realisations exist

The model of an equivariant layout, brought to the manifold, is a triangulation unfolded along the
layout.  Its simplices are those of the choice and its flat tetrahedra bridge every two-dimensional
cell, so it realises the choice and is laid out by the layout.

## Main results

* `SpineCalculus.IsChoiceLayout.isRegularTriangulation`: layouts triangulate the cells regularly.
* `SpineCalculus.exists_unfolding`: every layout is unfolded by a triangulation.
* `SpineCalculus.Realisation.IsReading.isLaidOut`, `IsUnfolding.isLaidOut`: the triangulation is
  laid out by the layout.
* `SpineCalculus.exists_isLaidOut`, `SpineCalculus.exists_isRealised`: realisations exist.
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.Filling SpineCalculus.Realisation
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}
  {L : Layout (CuspSite hS g)} {R : Space → Finset (Fin 4 → CuspSite hS g)}

omit [T2Space M] [CompactSpace M] in
/-- The points of a quadruple are those of its set of sites. -/
theorem range_cuspPoint (t : Fin 4 → CuspSite hS g) : (range fun i => cuspPoint hS g (t i)) =
    cuspPoint hS g '' ((Finset.univ.image t : Finset _) : Set (CuspSite hS g)) := by
  rw [Finset.coe_image, Finset.coe_univ, image_univ, ← range_comp]
  rfl

omit [T2Space M] [CompactSpace M] in
/-- **The layout of a choice triangulates the cells regularly.** -/
theorem IsChoiceLayout.isRegularTriangulation (hL : IsChoiceLayout h hk R L)
    (hR : IsQuadrupleChoice h hk R) {A : Finset (CuspSite hS g)}
    (hA : IsCellSet (cuspSites (hΓ := hS) hk h) A) : Geometry.IsRegularTriangulation
      (kleinPoint '' (cuspPoint hS g '' (A : Set (CuspSite hS g))))
      {F | ∃ t ∈ L.tri A, F = kleinPoint '' (cuspPoint hS g '' (t : Set (CuspSite hS g)))} := by
  convert (hR.isTriangulation _ hA.centre_spec.1).regular using 1
  · exact congrArg (fun P => kleinPoint '' (cuspPoint hS g '' P)) hA.centre_spec.2.symm
  · rw [hL.tri_eq A hA]
    ext F
    simp only [Finset.mem_image, exists_exists_and_eq_and, range_cuspPoint]

namespace Realisation

-- equality of points is decided as in the files on regular triangulations
attribute [local instance 2000] decEqPoint

variable {T : GluedTetrahedra M} {v : T.Lift S → Fin 4 → OnePoint ℂ}
  (hL : IsChoiceLayout h hk R L) (hg : S.IsEqualVolumeSystem g) (hR : IsQuadrupleChoice h hk R)

include hL hg hR

/-- **A triangulation read along a layout is laid out by it.** -/
theorem IsReading.isLaidOut {node : T.Lift S → Node (CuspSite hS g)}
    (N : IsReading h hk L v node) (hT : T.IsOrientedIdeal) : IsLaidOut h hk R L T v := by
  set C := cuspSites (hΓ := hS) hk h
  have hset : ∀ x, IsVertex C x → ∃ A, IsCellSet C A ∧ x = Filling.centre C A ∧
      cellPoints (hΓ := hS) h hk x = cuspPoint hS g '' (A : Set (CuspSite hS g)) := fun x hx => by
    have hA : IsCellSet C hx.1.finite_contact.toFinset := ⟨x, hx, by simp⟩
    exact ⟨_, hA, hA.eq_centre fun u hu => mem_contact.1 (hx.1.finite_contact.mem_toFinset.1 hu),
      by simp [C, cellPoints]⟩
  refine ⟨⟨hT, N.hasIdealVertices, N.isFilled hL.isLayout hg fun A hA =>
    hL.isRegularTriangulation hR hA, fun x hx => ?_⟩, fun F hF => ?_⟩
  · obtain ⟨A, hA, rfl, hc⟩ := hset x hx
    have hsite : ∀ t t' : Fin 4 → CuspSite hS g, (range fun i => cuspPoint hS g (t i)) =
        (range fun i => cuspPoint hS g (t' i)) → (Finset.univ.image fun i => sitePoint (t i)) =
          Finset.univ.image fun i => sitePoint (t' i) := fun t t' e' => by
      refine Finset.coe_injective ?_
      simp only [Finset.coe_image, Finset.coe_univ, image_univ]
      have := congrArg (kleinPoint '' ·) e'
      rwa [← range_comp, ← range_comp] at this
    have htri := hL.tri_eq A hA
    ext G
    simp only [quadruplePoints, Finset.mem_image, mem_solidQuadruples hx]
    constructor
    · rintro ⟨t, ⟨y, hy, hyt⟩, rfl⟩
      obtain ⟨u, hu, e'⟩ := (N.simplices_eq hL.isLayout hA).subset ⟨y, hc ▸ hy, rfl⟩
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 (htri ▸ hu)
      exact ⟨t', ht', hsite t' t
        ((range_cuspPoint t').trans (e'.symm.trans (congrArg range (funext hyt).symm)))⟩
    · rintro ⟨t', ht', rfl⟩
      obtain ⟨y, hy, e'⟩ := (N.simplices_eq hL.isLayout hA).symm.subset
        ⟨_, htri.symm ▸ Finset.mem_image_of_mem _ ht', rfl⟩
      choose t _ hyt using fun c => (N.range_v y).subset (mem_range_self c)
      exact ⟨t, ⟨y, hc.symm ▸ hy, hyt⟩, hsite t t'
        ((congrArg range (funext hyt)).trans (e'.symm.trans (range_cuspPoint t').symm))⟩
  · obtain ⟨list, hl, hfw, -⟩ := N.exists_isBridge hL.isLayout hF
    refine ⟨list, hfw, ?_⟩
    have hf : (fun y => range (v y)) =
        (fun u => cuspPoint hS g '' (L.verts u : Set (CuspSite hS g))) ∘ node :=
      funext fun y => N.range_v y
    rw [hf, ← List.map_map, hl, List.map_map]
    rfl

/-- **An unfolded triangulation is laid out by the layout.** -/
theorem IsUnfolding.isLaidOut {Q : L.OrbitData (cuspSiteAction (hΓ := hS) hk h)}
    {e : S.Γ × Q.Tet → T.Lift S} (H : IsUnfolding Q e v) (hT : T.IsOrientedIdeal) :
    IsLaidOut h hk R L T v :=
  (H.isReading hL.isLayout hL.isEquivariant).isLaidOut hL hg hR hT

end Realisation

variable {r : ℕ}

variable (hM : Nonempty (Manifold3.BoundaryTori M r))

include hM

/-- **Every equivariant layout is unfolded by an oriented ideal triangulation.** -/
theorem exists_unfolding (hL : IsChoiceLayout h hk R L)
    (Q : L.OrbitData (cuspSiteAction (hΓ := hS) hk h)) :
    ∃ (T : GluedTetrahedra M) (e : S.Γ × Q.Tet → T.Lift S)
      (v : T.Lift S → Fin 4 → OnePoint ℂ), T.IsOrientedIdeal ∧ IsUnfolding Q e v := by
  obtain ⟨T₀⟩ := hM
  obtain ⟨κ, ε, hslim⟩ := exists_isSlim (hE := hL.isEquivariant) (hL := hL.isLayout)
  obtain ⟨T, e, v, hT, hbij, hsmul, hv, hvert, hglue⟩ :=
    (Q.model hL.isEquivariant hslim fun v v' hne =>
      one_le_polar_cuspSite (hΓ := hS) h hne).exists_triangulation T₀ hS h hk
  exact ⟨T, e, v, hT, hbij, hsmul, hv, hvert, fun γ f => (hglue γ f).1⟩

/-- **Every layout of a choice lays out a triangulation.** -/
theorem exists_isLaidOut (hg : S.IsEqualVolumeSystem g) (hR : IsQuadrupleChoice h hk R)
    (hL : IsChoiceLayout h hk R L) :
    ∃ (T : GluedTetrahedra M) (v : T.Lift S → Fin 4 → OnePoint ℂ),
      IsLaidOut h hk R L T v := by
  obtain ⟨Q⟩ := hL.isEquivariant.nonempty_orbitData hL.isLayout
  obtain ⟨T, e, v, hT, H⟩ := exists_unfolding hM hL Q
  exact ⟨T, v, H.isLaidOut hL hg hR hT⟩

/-- **Every choice is realised.** -/
theorem exists_isRealised (hg : S.IsEqualVolumeSystem g) (hR : IsQuadrupleChoice h hk R) :
    ∃ (T : GluedTetrahedra M) (v : T.Lift S → Fin 4 → OnePoint ℂ),
      IsRealised h hk R T v := by
  obtain ⟨L, hL, hE, htri⟩ := exists_equivariant_layout h hk hR
  obtain ⟨T, v, H⟩ := exists_isLaidOut hM hg hR ⟨hL, hE, fun A _ => htri A⟩
  exact ⟨T, v, H.isRealised⟩

end SpineCalculus

end
