/-
The cases of a step of choices.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.LayoutStep
import Canon.ThreeDIndex.Invariance.Proofs.Cells.StepFlips
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Realise
import Canon.ThreeDIndex.Invariance.Proofs.Classification.SameLayout

/-!
# The cases of a step

A step of choices changes one orbit of cells by nothing, by a flip between two and three simplices,
or by a flip of a flat quadrilateral under one apex or two.  Flips between two and three simplices
and flips under two apexes keep the traces on all two-dimensional cells, so the layouts keep their
flips.

## Main results

* `SpineCalculus.IsChoiceLayout.retriangulate`: layouts when no trace changes.
* `SpineCalculus.IsChoiceLayout.retriangulate_twoThree`, `retriangulate_interior`.
* `SpineCalculus.exists_isIndexLinked_of_cases`: steps from the three cases.
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

-- equality of points is decided as in the files on regular triangulations
attribute [local instance 2000] decEqPoint

namespace Filling

variable {ι : Type*} [DecidableEq ι] {S : Sites ι}

/-- The cell on the other side of a two-dimensional cell of a cell. -/
theorem IsTwoCell.exists_other (hnull : ∀ a, quad (S.site a) = 0) {F A : Finset ι}
    (hF : IsTwoCell S F) (hA : IsCellSet S A) (hFA : F ⊆ A) :
    ∃ B, IsCellSet S B ∧ A ≠ B ∧ A ∩ B = F := by
  obtain ⟨P, Q, hP, hQ, hne, rfl, h3⟩ := hF
  obtain rfl | rfl := eq_or_eq_of_subset hnull hP hQ hne h3 hA hFA
  exacts [⟨Q, hQ, hne, rfl⟩, ⟨P, hP, hne.symm, Finset.inter_comm _ _⟩]

/-- A two-dimensional cell of a cell is cut out by a form that is not negative on the cell. -/
theorem IsTwoCell.exists_form (hnull : ∀ a, quad (S.site a) = 0) {F A : Finset ι}
    (hF : IsTwoCell S F) (hA : IsCellSet S A) (hFA : F ⊆ A) :
    ∃ φ : Space →ₗ[ℝ] ℝ, (∀ a ∈ A, 0 ≤ φ (S.site a)) ∧ (∀ a ∈ A, φ (S.site a) = 0 ↔ a ∈ F) ∧
      LinearMap.ker φ = Submodule.span ℝ (S.site '' F) ∧
      Module.finrank ℝ (Submodule.span ℝ (S.site '' (A : Set ι))) = 4 ∧
      Module.finrank ℝ (Submodule.span ℝ (S.site '' (F : Set ι))) = 3 := by
  obtain ⟨-, -, -, -, -, -, h3⟩ := id hF
  obtain ⟨B, hB, hne, rfl⟩ := hF.exists_other hnull hA hFA
  obtain ⟨hker, hfin⟩ := span_inter_eq_ker hnull hA hB hne h3
  refine ⟨facetForm S A B, fun a ha => (hA.facetForm_nonneg hB ha).1,
    fun a ha => (hA.facetForm_nonneg hB ha).2.trans ⟨fun h => Finset.mem_inter.2 ⟨ha, h⟩,
      fun h => (Finset.mem_inter.1 h).2⟩, hker.symm, ?_, hfin⟩
  rw [hA.span_eq_top, finrank_top, finrank_space]

/-- A quadrilateral with apexes on both sides lies in no two-dimensional cell of the cell. -/
theorem not_forall_mem_of_apexes (hnull : ∀ a, quad (S.site a) = 0) {F A : Finset ι}
    (hF : IsTwoCell S F) (hA : IsCellSet S A) (hFA : F ⊆ A) {q : Fin 4 → ι}
    (hq : LinearIndepOn ℝ S.site (({q 0, q 1, q 2} : Finset ι) : Set ι))
    (h3 : ({q 0, q 1, q 2} : Finset ι).card = 3)
    {r r' : ι} (hr : r ∈ A) (hr' : r' ∈ A) {ψ : Space →ₗ[ℝ] ℝ} (hψ : ∀ i, ψ (S.site (q i)) = 0)
    (hpos : 0 < ψ (S.site r)) (hneg : ψ (S.site r') < 0) : ¬∀ i, q i ∈ F := by
  intro hmem
  obtain ⟨φ, hφ, hzero, hker, -, hfin⟩ := hF.exists_form hnull hA hFA
  have hsub : ({q 0, q 1, q 2} : Finset ι) ⊆ F := by simp [Finset.insert_subset_iff, hmem]
  have hspan : Submodule.span ℝ (S.site '' (({q 0, q 1, q 2} : Finset ι) : Set ι)) =
      Submodule.span ℝ (S.site '' (F : Set ι)) := by
    have : FiniteDimensional ℝ (Submodule.span ℝ (S.site '' (F : Set ι))) :=
      FiniteDimensional.span_of_finite ℝ (F.finite_toSet.image _)
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 hsub))) ?_
    have e := finrank_span_eq_card hq.linearIndependent
    rw [← Set.image_eq_range S.site (({q 0, q 1, q 2} : Finset ι) : Set ι)] at e
    rw [e, hfin]
    simp [h3]
  have hψker : LinearMap.ker φ ≤ LinearMap.ker ψ := by
    rw [hker, ← hspan, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl <;> exact hψ _
  -- the two forms are proportional
  have key : φ (S.site r) * ψ (S.site r') = φ (S.site r') * ψ (S.site r) := by
    have hk : φ (S.site r) • S.site r' - φ (S.site r') • S.site r ∈ LinearMap.ker φ := by
      simp [mul_comm]
    have := LinearMap.mem_ker.1 (hψker hk)
    simp only [map_sub, map_smul, smul_eq_mul] at this
    linarith
  have p : 0 < φ (S.site r) := by
    refine lt_of_le_of_ne (hφ r hr) fun e => hpos.ne' ?_
    exact LinearMap.mem_ker.1 (hψker (LinearMap.mem_ker.2 e.symm))
  nlinarith [hφ r' hr', mul_neg_of_pos_of_neg p hneg]

end Filling

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}
  {R R' : Space → Finset (Fin 4 → CuspSite hS g)}

/-- A choice triangulates each cell. -/
theorem IsQuadrupleChoice.isConeTriangulation (hR : IsQuadrupleChoice h hk R)
    {A : Finset (CuspSite hS g)} (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A) :
    Filling.IsConeTriangulation (cuspSites (hΓ := hS) hk h).site A
      ((R (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t) := by
  obtain ⟨hv, hc⟩ := hA.centre_spec
  have := (hR.isTriangulation _ hv).isConeTriangulation hv
  rwa [show hv.1.finite_contact.toFinset = A from Finset.coe_injective (by simpa using hc)] at this

/-- A choice that differs only in the orbit of one cell changes the triangulations there only. -/
theorem IsChoiceLayout.isTriStep {L : Filling.Layout (CuspSite hS g)}
    (hL : IsChoiceLayout h hk R L) (hR' : IsQuadrupleChoice h hk R')
    {A : Finset (CuspSite hS g)} (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A)
    (hoff : ∀ y, IsVertex (cuspSites (hΓ := hS) hk h) y →
      (∀ γ : S.Γ, (cuspSiteAction (hΓ := hS) hk h).rep γ
        (Filling.centre (cuspSites (hΓ := hS) hk h) A) ≠ y) → R' y = R y) :
    CellFlips.IsTriStep (S := cuspSites (hΓ := hS) hk h) (G := S.Γ) L
      (fun B => (R' (Filling.centre (cuspSites (hΓ := hS) hk h) B)).image
        fun t => Finset.univ.image t) A where
  cell := hA
  tri_isTriangulation _ hB := hR'.isConeTriangulation hB
  tri_eq B hB hne := by
    have hoffB := hoff _ hB.centre_spec.1 fun γ e => hne γ ?_
    · show (R' _).image _ = _
      rw [hL.tri_eq B hB, hoffB]
    · obtain ⟨hA', hc⟩ := isCellSet_image_smul h hk hA γ
      refine Finset.coe_injective ?_
      rw [← hA'.centre_spec.2, ← hB.centre_spec.2, hc, e]
  tri_move γ B hB := by
    rw [(isCellSet_image_smul h hk hB γ).2, hR'.smul γ _ hB.centre_spec.1, Finset.image_image,
      Finset.image_image]
    refine Finset.image_congr fun t _ => ?_
    show Finset.univ.image (γ • t) = (Finset.univ.image t).image (γ • ·)
    rw [Finset.image_image]
    rfl

variable {L : Filling.Layout (CuspSite hS g)} (hL : IsChoiceLayout h hk R L)
  (hR : IsQuadrupleChoice h hk R) (hR' : IsQuadrupleChoice h hk R') {A : Finset (CuspSite hS g)}
  (hA : Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A)
  (hoff : ∀ y, IsVertex (cuspSites (hΓ := hS) hk h) y →
    (∀ γ : S.Γ, (cuspSiteAction (hΓ := hS) hk h).rep γ
      (Filling.centre (cuspSites (hΓ := hS) hk h) A) ≠ y) → R' y = R y)

include hL hR' hA hoff

/-- **Where no trace changes the flips of a layout are kept.** -/
theorem IsChoiceLayout.retriangulate
    (hloc : ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F → F ⊆ A →
      Filling.faceTrace (cuspSites (hΓ := hS) hk h).site F
          ((R' (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t) =
        Filling.faceTrace (cuspSites (hΓ := hS) hk h).site F (L.tri A)) :
    IsChoiceLayout h hk R' { L with tri := fun B =>
      (R' (Filling.centre (cuspSites (hΓ := hS) hk h) B)).image fun t => Finset.univ.image t } :=
  have H := (hL.isTriStep hR' hA hoff).isLayout hL.isLayout hL.isEquivariant hloc
  ⟨H.1, H.2, fun _ _ => rfl⟩

include hR

/-- **A flip between two and three simplices keeps the flips of a layout.** -/
theorem IsChoiceLayout.retriangulate_twoThree
    (hf : CellFlips.IsTwoThree (cuspSites (hΓ := hS) hk h).site
        ((R (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t)
        ((R' (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t) ∨
      CellFlips.IsTwoThree (cuspSites (hΓ := hS) hk h).site
        ((R' (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t)
        ((R (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t)) :
    IsChoiceLayout h hk R' { L with tri := fun B =>
      (R' (Filling.centre (cuspSites (hΓ := hS) hk h) B)).image fun t => Finset.univ.image t } := by
  refine hL.retriangulate hR' hA hoff fun F hF hFA => ?_
  obtain ⟨φ, hφ, hzero, -, h4, h3⟩ := hF.exists_form (quad_site_cuspSites h hk) hA hFA
  rw [hL.tri_eq A hA]
  rcases hf with hf | hf
  · exact (hf.faceTrace_eq h4 h3 hφ hzero (hR.isConeTriangulation hA)
      (hR'.isConeTriangulation hA)).symm
  · exact hf.faceTrace_eq h4 h3 hφ hzero (hR'.isConeTriangulation hA) (hR.isConeTriangulation hA)

variable {q : Fin 4 → CuspSite hS g}

/-- **A flip under two apexes keeps the flips of a layout.** -/
theorem IsChoiceLayout.retriangulate_interior {r r' : CuspSite hS g}
    {ψ : Space →ₗ[ℝ] ℝ} (hψ : ∀ i, ψ ((cuspSites (hΓ := hS) hk h).site (q i)) = 0)
    (hpos : 0 < ψ ((cuspSites (hΓ := hS) hk h).site r))
    (hneg : ψ ((cuspSites (hΓ := hS) hk h).site r') < 0)
    (hf : CellFlips.IsTwoTwo (cuspSites (hΓ := hS) hk h).site A q {r, r'}
      ((R (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t)
      ((R' (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t)) :
    IsChoiceLayout h hk R' { L with tri := fun B =>
      (R' (Filling.centre (cuspSites (hΓ := hS) hk h) B)).image fun t => Finset.univ.image t } := by
  refine hL.retriangulate hR' hA hoff fun F hF hFA => ?_
  obtain ⟨φ, hφ, hzero, -, h4, h3⟩ := hF.exists_form (quad_site_cuspSites h hk) hA hFA
  have hT := hR.isConeTriangulation hA
  obtain ⟨s, -, -, eT, -⟩ := hf.rest
  have hmem : ∀ x ∈ ({r, r'} : Finset _), insert x ({q 0, q 1, q 2} : Finset _) ∈
      (R (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t :=
    fun x hx => eT ▸ Finset.mem_union_right _
      (CellFlips.mem_coneOn.2 ⟨x, hx, _, by simp [Filling.oldPair], rfl⟩)
  rw [hL.tri_eq A hA]
  refine (hf.faceTrace_eq h4 h3 hφ hzero hT (hR'.isConeTriangulation hA) ?_).symm
  refine Filling.not_forall_mem_of_apexes (quad_site_cuspSites h hk) hF hA hFA ?_ ?_
    (hT.subset _ (hmem r (by simp)) (Finset.mem_insert_self _ _))
    (hT.subset _ (hmem r' (by simp)) (Finset.mem_insert_self _ _)) hψ hpos hneg
  · exact (hT.indep _ (hmem r (by simp))).mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
  · exact Finset.card_eq_three.2 ⟨_, _, _, hf.injective.ne (by decide), hf.injective.ne (by decide),
      hf.injective.ne (by decide), rfl⟩

omit hL hR hR' hA hoff

variable [T2Space M] [CompactSpace M] {r : ℕ}

/-- **A step of choices is realised by linked triangulations** if the three flips are. -/
theorem exists_isIndexLinked_of_cases (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hg : S.IsEqualVolumeSystem g)
    (htwoThree : ∀ (R R' : Space → Finset (Fin 4 → CuspSite hS g)), IsQuadrupleChoice h hk R →
      IsQuadrupleChoice h hk R' → ∀ A, Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A →
      CellFlips.IsTwoThree (cuspSites (hΓ := hS) hk h).site
        ((R (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t)
        ((R' (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t) →
      (∀ y, IsVertex (cuspSites (hΓ := hS) hk h) y →
        (∀ γ : S.Γ, (cuspSiteAction (hΓ := hS) hk h).rep γ
          (Filling.centre (cuspSites (hΓ := hS) hk h) A) ≠ y) → R' y = R y) →
      ∃ (T : GluedTetrahedra M) (v : _) (T₁ : GluedTetrahedra M) (v₁ : _)
        (hT : IsRealised h hk R T v) (hT₁ : IsRealised h hk R' T₁ v₁),
        letI := cuspAction hS
        IsIndexLinked (cuspShift hS h) hT.development hT₁.development)
    (hboundary : ∀ (R R' : Space → Finset (Fin 4 → CuspSite hS g)), IsQuadrupleChoice h hk R →
      IsQuadrupleChoice h hk R' → ∀ A, Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A →
      ∀ q x, CellFlips.IsTwoTwo (cuspSites (hΓ := hS) hk h).site A q {x}
        ((R (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t)
        ((R' (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t) →
      (∀ y, IsVertex (cuspSites (hΓ := hS) hk h) y →
        (∀ γ : S.Γ, (cuspSiteAction (hΓ := hS) hk h).rep γ
          (Filling.centre (cuspSites (hΓ := hS) hk h) A) ≠ y) → R' y = R y) →
      ∃ (T : GluedTetrahedra M) (v : _) (T₁ : GluedTetrahedra M) (v₁ : _)
        (hT : IsRealised h hk R T v) (hT₁ : IsRealised h hk R' T₁ v₁),
        letI := cuspAction hS
        IsIndexLinked (cuspShift hS h) hT.development hT₁.development)
    (hinterior : ∀ (R R' : Space → Finset (Fin 4 → CuspSite hS g)), IsQuadrupleChoice h hk R →
      IsQuadrupleChoice h hk R' → ∀ A, Filling.IsCellSet (cuspSites (hΓ := hS) hk h) A →
      ∀ q x x' (ψ : Space →ₗ[ℝ] ℝ), (∀ i, ψ ((cuspSites (hΓ := hS) hk h).site (q i)) = 0) →
      0 < ψ ((cuspSites (hΓ := hS) hk h).site x) → ψ ((cuspSites (hΓ := hS) hk h).site x') < 0 →
      CellFlips.IsTwoTwo (cuspSites (hΓ := hS) hk h).site A q {x, x'}
        ((R (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t)
        ((R' (Filling.centre (cuspSites (hΓ := hS) hk h) A)).image fun t => Finset.univ.image t) →
      (∀ y, IsVertex (cuspSites (hΓ := hS) hk h) y →
        (∀ γ : S.Γ, (cuspSiteAction (hΓ := hS) hk h).rep γ
          (Filling.centre (cuspSites (hΓ := hS) hk h) A) ≠ y) → R' y = R y) →
      ∃ (T : GluedTetrahedra M) (v : _) (T₁ : GluedTetrahedra M) (v₁ : _)
        (hT : IsRealised h hk R T v) (hT₁ : IsRealised h hk R' T₁ v₁),
        letI := cuspAction hS
        IsIndexLinked (cuspShift hS h) hT.development hT₁.development)
    (hR : IsQuadrupleChoice h hk R) (hR' : IsQuadrupleChoice h hk R')
    (hstep : IsCellStep h hk R R') :
    ∃ (T : GluedTetrahedra M) (v : _) (T₁ : GluedTetrahedra M) (v₁ : _)
      (hT : IsRealised h hk R T v) (hT₁ : IsRealised h hk R' T₁ v₁),
      letI := cuspAction hS
      IsIndexLinked (cuspShift hS h) hT.development hT₁.development := by
  let _ := cuspAction hS
  obtain ⟨A, hA, hflip, hoff⟩ := hstep.exists_flip hR hR'
  rcases hflip with heq | hf | hf | ⟨q, Q, hf⟩
  · -- nothing changes up to the order of the vertices
    obtain ⟨L, hL⟩ := hR.exists_isChoiceLayout
    obtain ⟨T, v, hT⟩ := exists_isLaidOut hM hg hR hL
    have hall : ∀ y, IsVertex (cuspSites (hΓ := hS) hk h) y →
        quadruplePoints (R' y) = quadruplePoints (R y) := fun y hy => by
      have key : ∀ r : Finset (Fin 4 → CuspSite hS g), quadruplePoints r =
          (r.image fun t => Finset.univ.image t).image (Finset.image sitePoint) := fun r => by
        simp only [quadruplePoints, Finset.image_image]
        congr 1
        funext t
        rw [Function.comp_apply, Finset.image_image]
        rfl
      by_cases horb : ∃ γ : S.Γ, (cuspSiteAction (hΓ := hS) hk h).rep γ
          (Filling.centre (cuspSites (hΓ := hS) hk h) A) = y
      · obtain ⟨γ, rfl⟩ := horb
        have hmove : ∀ r : Finset (Fin 4 → CuspSite hS g),
            (r.image fun t => γ • t).image (fun t => Finset.univ.image t) =
              (r.image fun t => Finset.univ.image t).image (Finset.image (γ • ·)) := fun r => by
          simp only [Finset.image_image]
          refine Finset.image_congr fun t _ => ?_
          show Finset.univ.image (γ • t) = (Finset.univ.image t).image (γ • ·)
          rw [Finset.image_image]
          rfl
        rw [key, key, hR.smul γ _ hA.centre_spec.1, hR'.smul γ _ hA.centre_spec.1, hmove, hmove,
          heq]
      · rw [hoff y hy (not_exists.1 horb)]
    exact ⟨T, v, T, v, hT.isRealised, hT.isRealised.congr hall,
      isIndexLinked_of_isLaidOut_same hM hg hL hT hT⟩
  · exact htwoThree R R' hR hR' A hA hf hoff
  · obtain ⟨T, v, T₁, v₁, hT, hT₁, hlink⟩ :=
      htwoThree R' R hR' hR A hA hf fun y hy hne => (hoff y hy hne).symm
    exact ⟨T₁, v₁, T, v, hT₁, hT, hlink.symm⟩
  · obtain ⟨ψ, hψ, ⟨x, rfl, -, -⟩ | ⟨x, x', rfl, hp, hn⟩⟩ := hf.apexes
    · exact hboundary R R' hR hR' A hA q x hf hoff
    · exact hinterior R R' hR hR' A hA q x x' ψ hψ hp hn hf hoff

end SpineCalculus

end
