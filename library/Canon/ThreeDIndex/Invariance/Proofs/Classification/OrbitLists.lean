/-
Bridges of a laid-out triangulation along one orbit of 2-cells.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Renaming
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Agree
import Canon.ThreeDIndex.Invariance.Proofs.Classification.ReadLayout
import Canon.ThreeDIndex.Invariance.Proofs.Classification.SameLayout

/-!
# Lists along one orbit

Deck transformations carry bridges to bridges.  So a triangulation laid out by a layout has
bridges, one on each 2-cell, whose members have the vertices of the flips and which on the orbit
of one given 2-cell are the translates of one list.  Read at infinity, the triangulations under
such a list are those of the layout.

## Main results

* `SpineCalculus.IsLaidOut.exists_orbitLists`: the lists of a laid-out triangulation.
* `SpineCalculus.IsChoiceLayout.layerSeq_stage`: the triangulations under them.
-/

noncomputable section

open Function Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.PolygonFlips
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

namespace Filling

variable {ι : Type*} [DecidableEq ι]

/-- The triangles among the four points of a flip are those before and those after it. -/
theorem powersetCard_quadSet {q : Fin 4 → ι} (hq : Injective q) :
    (quadSet q).powersetCard 3 = oldPair q ∪ newPair q := by
  ext t
  have e : ((quadSet q).powersetCard 3 = (PolygonFlips.tetVerts (fun _ : Unit => q) ()).powersetCard
      3) := rfl
  rw [e, mem_powersetCard_tetVerts (vert := fun _ : Unit => q) (L := ()) hq]
  simp only [oldPair, newPair, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hside : ∀ a, sideVerts (fun _ : Unit => q) ((), a) = (Finset.univ.erase a).image q :=
    fun _ => rfl
  constructor
  · rintro ⟨a, rfl⟩
    rw [hside]
    fin_cases a
    · exact .inr (.inr (by ext x; simp [Fin.exists_fin_succ, eq_comm]))
    · exact .inl (.inr (by ext x; simp [Fin.exists_fin_succ, eq_comm]))
    · exact .inr (.inl (by ext x; simp [Fin.exists_fin_succ, eq_comm]))
    · exact .inl (.inl (by ext x; simp [Fin.exists_fin_succ, eq_comm]))
  · rintro ((rfl | rfl) | (rfl | rfl))
    exacts [⟨3, by ext x; simp [hside, Fin.exists_fin_succ, eq_comm]⟩,
      ⟨1, by ext x; simp [hside, Fin.exists_fin_succ, eq_comm]⟩,
      ⟨2, by ext x; simp [hside, Fin.exists_fin_succ, eq_comm]⟩,
      ⟨0, by ext x; simp [hside, Fin.exists_fin_succ, eq_comm]⟩]

/-- The triangulations of a 2-cell are those under layers with the vertices of the flips. -/
theorem IsLayout.layerSeq_quadSet {S : Sites ι} {L : Layout ι} (hL : IsLayout S L) {F : Finset ι}
    (hF : IsTwoCell S F) :
    layerSeq (L.stage F 0) ((List.range (L.len F)).map fun j => quadSet (L.flip F j)) =
      L.stageList F := by
  have hflip : ∀ j < L.len F,
      flipAcross (L.stage F j) (quadSet (L.flip F j)) = L.stage F (j + 1) := by
    intro j hj
    have hf := hL.isFlip F hF j hj
    have hnew : ∀ t ∈ newPair (L.flip F j), t ∉ L.stage F j := fun t ht =>
      hf.notMem_of_mem_newPair ((hL.isFlipSequence hF).det_ne j hj)
        (hL.isTriangulation F hF j hj.le) ht
    rw [flipAcross, powersetCard_quadSet hf.injective, hf.eq_union]
    ext t
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hold := @hf.old_subset t
    have := hnew t
    tauto
  refine List.ext_getElem (by simp [length_layerSeq, Layout.stageList]) fun j hj _ => ?_
  simp only [Layout.stageList, List.getElem_map, List.getElem_range]
  induction j with
  | zero => exact getElem_layerSeq_zero _ _
  | succ j ih =>
    have hj' : j < L.len F := by simpa [length_layerSeq] using hj
    rw [getElem_layerSeq_succ _ _ (by simpa using hj'), ih (by omega)
      (by simp [Layout.stageList]; omega)]
    simpa using hflip j hj'

end Filling

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k} {v : T.Lift S → Fin 4 → OnePoint ℂ}
  {R : Space → Finset (Fin 4 → CuspSite hS g)} {L : Filling.Layout (CuspSite hS g)}

variable [T2Space M] [CompactSpace M]

/-- **The bridges of a laid-out triangulation**: one on each 2-cell, with the vertices of the
flips, those on the orbit of `F₀` being translates of one, over the triangulations of the layout
cut by the cells below. -/
theorem IsLaidOut.exists_orbitLists (hT : IsLaidOut h hk R L T v) (hg : S.IsEqualVolumeSystem g)
    (hL : IsChoiceLayout h hk R L) {F₀ : Finset (CuspSite hS g)}
    (hF₀ : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F₀) :
    letI := cuspAction hS
    ∃ list : {F // Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F} → List (S.Γ × T.Tet),
      IsFilledBy (cuspShape h hk L.below L.above) hT.isRealised.development.liftVert
        hT.isRealised.development.liftNb (cuspSolid hS v h hk Lift.pairEquiv) list ∧
      (∀ i, (list i).map (tetVerts hT.isRealised.development.liftVert) =
        (List.range (L.len i.1)).map fun j =>
          (Filling.quadSet (L.flip i.1 j)).image (cuspOf h)) ∧
      (∀ (γ : S.Γ) i i₀, i₀.1 = F₀ → i.1 = F₀.image (γ • ·) →
        list i = (list i₀).map fun p => (γ * p.1, p.2)) ∧
      ∀ i, sideVerts hT.isRealised.development.liftVert ''
          sidesOn hT.isRealised.development.liftVert
            (cuspSolid hS v h hk Lift.pairEquiv ((cuspShape h hk L.below L.above).fst i))
            ((cuspShape h hk L.below L.above).face i) =
        ((L.stage i.1 0).image (Finset.image (cuspOf h)) : Set (Finset S.Cusp)) := by
  let _ := cuspAction hS
  have hba := hL.isLayout.cells
  have hv := hT.isRealised.hasIdealVertices
  choose! lst hlst using hT.bridge
  set lst' : Finset (CuspSite hS g) → List (T.Lift S) := fun F =>
    if e : ∃ γ : S.Γ, F₀.image (γ • ·) = F then (lst F₀).map (Lift.smul e.choose) else lst F
    with hlst'
  have horb : ∀ γ : S.Γ, lst' (F₀.image (γ • ·)) = (lst F₀).map (Lift.smul γ) := by
    intro γ
    have e : ∃ γ' : S.Γ, F₀.image (γ' • ·) = F₀.image (γ • ·) := ⟨γ, rfl⟩
    have hfix : e.choose = γ := (inv_mul_eq_one.1 (eq_one_of_image_smul_eq h hk hF₀ (by
      have := congrArg (Finset.image (e.choose⁻¹ • ·)) e.choose_spec.symm
      simpa [Finset.image_image, Function.comp_def, mul_smul] using this)))
    simp only [hlst', dif_pos e, hfix]
  have hspec : ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F →
      IsBridge v (cuspPoint hS g '' L.below F) (cuspPoint hS g '' L.above F) (lst' F) ∧
        (lst' F).map (fun Λ => Set.range (v Λ)) = (List.range (L.len F)).map
          fun j => cuspPoint hS g '' Filling.quadSet (L.flip F j) := by
    intro F hF
    by_cases e : ∃ γ : S.Γ, F₀.image (γ • ·) = F
    · obtain ⟨γ, rfl⟩ := e
      obtain ⟨hb, ha, hn, hflip, -⟩ := hL.isEquivariant.twoCell γ F₀ hF₀
      rw [horb, hb, ha, hn]
      refine ⟨?_, ?_⟩
      · rw [← moebius_image_cuspPoint, ← moebius_image_cuspPoint]
        exact isBridge_smul hS hv γ (hlst F₀ hF₀).1
      have := congrArg (List.map (moebiusAtInfinity (deckMatrix hS γ) '' ·)) (hlst F₀ hF₀).2
      simp only [List.map_map] at this ⊢
      refine (List.map_congr_left fun Λ _ => ?_).trans
        (this.trans (List.map_congr_left fun j _ => ?_))
      · show Set.range (v (Lift.smul γ Λ)) = _
        rw [Lift.vertex_smul hS hv]
        exact Set.range_comp _ _
      · show moebiusAtInfinity (deckMatrix hS γ) '' (cuspPoint hS g '' _) = _
        rw [moebius_image_cuspPoint]
        refine congrArg (cuspPoint hS g '' ·) (congrArg _ ?_)
        rw [Filling.quadSet, Filling.quadSet, Finset.image_image]
        exact Finset.image_congr fun c _ => (hflip j c).symm
    · simp only [hlst', dif_neg e]
      exact hlst F hF
  refine ⟨fun i => (lst' i.1).map Lift.pairEquiv.symm,
    isFilledBy_cuspShape hv hT.isRealised.isParabolicFixedPoint hg hT.isRealised.isFilled hba
      fun F hF => (hspec F hF).1, fun i => ?_, fun γ i i₀ h₀ hi => ?_, fun i => ?_⟩
  · have hinj : Injective fun s : Finset S.Cusp => Subtype.val '' (s : Set S.Cusp) :=
      fun s t e => Finset.coe_injective (Subtype.val_injective.image_injective e)
    refine List.map_injective_iff.2 hinj ?_
    simp only [List.map_map]
    refine ((List.map_congr_left fun Λ _ => ?_).trans (hspec i.1 i.2).2).trans
      (List.map_congr_left fun j _ => ?_)
    · exact hT.isRealised.image_tetVerts_liftVert Λ
    · simp only [Function.comp_apply, Finset.coe_image, Set.image_image]
      rfl
  · show (lst' i.1).map _ = ((lst' i₀.1).map _).map _
    have h1 : lst' F₀ = lst F₀ := by
      have := horb 1
      simp only [one_smul, Finset.image_id', show (Lift.smul (T := T) (1 : S.Γ)) = id from
        funext Lift.one_smul, List.map_id] at this
      exact this
    rw [hi, h₀, horb, h1, List.map_map, List.map_map]
    refine List.map_congr_left fun K _ => ?_
    rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_eq, Lift.pairEquiv_mul,
      Equiv.apply_symm_apply]
  · obtain ⟨h1, h2, hne, hi⟩ := hba i.1 i.2
    have h3 : 3 ≤ i.1.card := by
      obtain ⟨_, _, -, -, -, -, h3⟩ := i.2
      exact h3
    have hvert := Lift.liftVert_cuspDevelopment hS v hv hT.isRealised.isParabolicFixedPoint
    have hX := isFront_cuspSolid hvert hg hT.isRealised.isFilled
      (isPairing_cuspDevelopment (hS := hS) hv hT.isRealised.isParabolicFixedPoint
        hT.isRealised.isFilled) Lift.pairEquiv.bijective h1 h2 hne hi h3
    have htri : (solidQuadruples (hΓ := hS) v h hk
          (Filling.centre (cuspSites (hΓ := hS) hk h) (L.below i.1))).image
          (fun q => Finset.univ.image q) = L.tri (L.below i.1) := by
      rw [hT.isRealised.image_solidQuadruples h1.centre_spec.1, hL.tri_eq _ h1]
    rw [htri] at hX
    rw [face_cuspShape hba, hL.isLayout.stage_zero i.1 i.2]
    exact hX.image_eq

omit [T2Space M] [CompactSpace M] in
/-- The triangulations of a 2-cell in a layout, read at infinity, are those under the layers. -/
theorem IsChoiceLayout.layerSeq_stage (hL : IsChoiceLayout h hk R L)
    {F : Finset (CuspSite hS g)} (hF : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F) :
    layerSeq ((L.stage F 0).image (Finset.image (cuspOf h)))
        ((List.range (L.len F)).map fun j => (Filling.quadSet (L.flip F j)).image (cuspOf h)) =
      (L.stageList F).map (Finset.image (Finset.image (cuspOf h))) := by
  refine Eq.trans (congrArg _ (List.map_map (g := Finset.image (cuspOf h))).symm) ?_
  exact (layerSeq_image (cuspOf_injective h) _ _).trans
    (congrArg _ (hL.isLayout.layerSeq_quadSet hF))

end SpineCalculus

end
