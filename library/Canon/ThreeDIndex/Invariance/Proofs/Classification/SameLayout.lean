/-
Triangulations laid out by one layout are linked.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Classification.LaidOut
import Canon.ThreeDIndex.Invariance.Proofs.Classification.ReadOff
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.Faithful
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Filled

/-!
# One layout

Two triangulations laid out by one layout fill the cells at infinity with the same data: their
solid tetrahedra have the vertices of the chosen simplices and their bridges from the cells below
to the cells above those of the flips.  So they are isomorphic and linked.

## Main results

* `SpineCalculus.IsRealised.isSubordinate`: realisations are subordinate.
* `SpineCalculus.exists_isLiftIso_of_isLaidOut`: the lifted tetrahedra correspond.
* `SpineCalculus.isIndexLinked_of_isLaidOut_same`
-/

noncomputable section

open Function Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.PolygonFlips
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}
  {R : Space → Finset (Fin 4 → CuspSite hS g)} {T T₁ : GluedTetrahedra M}
  {v : T.Lift S → Fin 4 → OnePoint ℂ} {v₁ : T₁.Lift S → Fin 4 → OnePoint ℂ}

/-- A realisation is subordinate to the decomposition. -/
theorem IsRealised.isSubordinate (hT : IsRealised h hk R T v) (hg : S.IsEqualVolumeSystem g) :
    T.IsSubordinate S :=
  ⟨hT.isOrientedIdeal, k, g, v, hg, hT.hasIdealVertices, hT.isFilled⟩

variable [T2Space M] [CompactSpace M] {r : ℕ}

/-- The points at infinity of a lifted tetrahedron are those of its lift. -/
theorem IsRealised.image_tetVerts_liftVert (hT : IsRealised h hk R T v) (L : T.Lift S) :
    letI := cuspAction hS
    Subtype.val '' (tetVerts hT.development.liftVert (Lift.pairEquiv.symm L) : Set S.Cusp) =
      Set.range (v L) := by
  let _ := cuspAction hS
  rw [tetVerts, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
  congr 1
  funext i
  show ((Lift.cuspDevelopment hS v hT.hasIdealVertices hT.isParabolicFixedPoint).liftVert
    (Lift.pairEquiv.symm L) i).1 = v L i
  rw [Lift.liftVert_cuspDevelopment, Equiv.apply_symm_apply]

/-- **Triangulations laid out by one layout are isomorphic**: their lifted tetrahedra correspond,
equivariantly and evenly. -/
theorem exists_isLiftIso_of_isLaidOut (hg : S.IsEqualVolumeSystem g)
    {L : Filling.Layout (CuspSite hS g)} (hL : IsChoiceLayout h hk R L)
    (hT : IsLaidOut h hk R L T v) (hT₁ : IsLaidOut h hk R L T₁ v₁) :
    letI := cuspAction hS
    ∃ Φ : S.Γ × T.Tet ≃ S.Γ × T₁.Tet,
      Development.IsLiftIso hT.isRealised.development hT₁.isRealised.development Φ ∧
        (∀ (γ : S.Γ) x, Φ (γ * x.1, x.2) = (γ * (Φ x).1, (Φ x).2)) ∧
          ∀ x, Development.IsEvenAt hT.isRealised.development hT₁.isRealised.development Φ x := by
  let _ := cuspAction hS
  have hba := hL.isLayout.cells
  choose! list hlist using hT.bridge
  choose! list₁ hlist₁ using hT₁.bridge
  refine exists_isLiftIso_of_isFilledBy hT.isRealised.isOrientedIdeal
    hT₁.isRealised.isOrientedIdeal (isShape_cuspShape (h := h) (hk := hk) hba)
    (isFilledBy_cuspShape hT.isRealised.hasIdealVertices hT.isRealised.isParabolicFixedPoint hg
      hT.isRealised.isFilled hba fun F hF => (hlist F hF).1)
    (isFilledBy_cuspShape hT₁.isRealised.hasIdealVertices hT₁.isRealised.isParabolicFixedPoint hg
      hT₁.isRealised.isFilled hba fun F hF => (hlist₁ F hF).1) (fun Q => ?_) (fun i => ?_)
    (fun γ Q _ hL => mul_mem_cuspSolid hT.isRealised.hasIdealVertices γ Q hL)
    (fun γ Q _ hL => mul_mem_cuspSolid hT₁.isRealised.hasIdealVertices γ Q hL) Subtype.val
    (fun Q _ hL => isPositiveTetrahedron_of_mem_cuspSolid _ _ hL)
    fun Q _ hL => isPositiveTetrahedron_of_mem_cuspSolid _ _ hL
  · exact (hT.isRealised.image_tetVerts_cuspSolid (Lift.liftVert_cuspDevelopment hS v _ _) hg
      Lift.pairEquiv.surjective Q).trans (hT₁.isRealised.image_tetVerts_cuspSolid
        (Lift.liftVert_cuspDevelopment hS v₁ _ _) hg Lift.pairEquiv.surjective Q).symm
  · have hinj : Injective fun s : Finset S.Cusp => Subtype.val '' (s : Set S.Cusp) :=
      fun s t e => Finset.coe_injective (Subtype.val_injective.image_injective e)
    refine List.map_injective_iff.2 hinj ?_
    simp only [List.map_map]
    refine ((List.map_congr_left fun Λ _ => ?_).trans ((hlist i.1 i.2).2.trans
      (hlist₁ i.1 i.2).2.symm)).trans (List.map_congr_left fun Λ _ => ?_)
    · exact hT.isRealised.image_tetVerts_liftVert Λ
    · exact (hT₁.isRealised.image_tetVerts_liftVert Λ).symm

/-- **Triangulations laid out by one layout are linked.** -/
theorem isIndexLinked_of_isLaidOut_same (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hg : S.IsEqualVolumeSystem g) {L : Filling.Layout (CuspSite hS g)}
    (hL : IsChoiceLayout h hk R L) (hT : IsLaidOut h hk R L T v)
    (hT₁ : IsLaidOut h hk R L T₁ v₁) :
    letI := cuspAction hS
    IsIndexLinked (cuspShift hS h) hT.isRealised.development hT₁.isRealised.development := by
  let _ := cuspAction hS
  obtain ⟨Φ, hiso, hequiv, heven⟩ := exists_isLiftIso_of_isLaidOut hg hL hT hT₁
  obtain ⟨hcusp, heff, -⟩ := properties_of_isSubordinate hS hM (hT.isRealised.isSubordinate hg)
  obtain ⟨hcusp₁, heff₁, -⟩ := properties_of_isSubordinate hS hM (hT₁.isRealised.isSubordinate hg)
  exact isIndexLinked_of_equiv hM (fun γ p q hne hp hq => eq_one_of_smul_cusp_eq hS h hk hne hp hq)
    hcusp hcusp₁ heff heff₁ ((isLiftDevelopment_cuspDevelopment hS v hT.isRealised.hasIdealVertices
      hT.isRealised.isParabolicFixedPoint).isFaithful hS h hM hT.isRealised.isOrientedIdeal)
    hiso hequiv heven

end SpineCalculus

end
