/-
Any two realisations of one choice are linked.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Agree
import Canon.ThreeDIndex.Invariance.Proofs.Classification.SameLayout
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Square
import Canon.ThreeDIndex.Invariance.Proofs.Classification.ReadLayout
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Realise
import Canon.ThreeDIndex.Invariance.Proofs.Classification.StageTree
import Canon.Lemmas.SpineCalculus.PolygonFlips.Homotopy
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Slim
import Canon.Lemmas.SpineCalculus.Filling.FlipStep

/-!
# Realisations of one choice

Two layouts of one choice with the same cells below and above differ on finitely many orbits of
2-cells, and on each by a homotopy of sequences of flips.  The realisations of two layouts that
differ by one step of a homotopy are linked, so all are.

## Main definitions

* `SpineCalculus.Links`, `LinksBackForth`, `LinksPentagon`: layouts linked by one step.

## Main results

* `SpineCalculus.isIndexLinked_of_isRealised`: two realisations of one choice are linked, if
  the two steps of a homotopy that change the number of flips link.
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.PolygonFlips
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  (hS : S.IsOriented) (hM : Nonempty (Manifold3.BoundaryTori M r))
  (hg : S.IsEqualVolumeSystem g) (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)
  {R : Space → Finset (Fin 4 → CuspSite hS g)} (hR : IsQuadrupleChoice h hk R)

variable (M R) in
/-- All triangulations laid out by the layouts `L` and `L'` are linked. -/
def Links (L L' : Filling.Layout (CuspSite hS g)) : Prop :=
  ∀ (T : GluedTetrahedra M) v (T₁ : GluedTetrahedra M) v₁ (hT : IsLaidOut h hk R L T v)
    (hT₁ : IsLaidOut h hk R L' T₁ v₁),
    letI := cuspAction hS
    IsIndexLinked (cuspShift hS h) hT.isRealised.development hT₁.isRealised.development

variable (M R) in
/-- The back and forth steps link the triangulations laid out on their two sides. -/
def LinksBackForth : Prop :=
  ∀ (L L' : Filling.Layout (CuspSite hS g)), IsChoiceLayout h hk R L → IsChoiceLayout h hk R L' →
    ∀ F₀, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F₀ → L.AgreeOff S.Γ F₀ L' →
      ∀ {A B : Triangles (CuspSite hS g)} (p r : List (Triangles (CuspSite hS g))),
        PolygonFlips.IsFlip A B → L.stageList F₀ = p ++ A :: B :: A :: r →
          L'.stageList F₀ = p ++ A :: r → Links M hS h hk R L L'

variable (M R) in
/-- The pentagon steps link the triangulations laid out on their two sides. -/
def LinksPentagon : Prop :=
  ∀ (L L' : Filling.Layout (CuspSite hS g)), IsChoiceLayout h hk R L → IsChoiceLayout h hk R L' →
    ∀ F₀, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F₀ → L.AgreeOff S.Γ F₀ L' →
      ∀ {A B C D E : Triangles (CuspSite hS g)} (p r : List (Triangles (CuspSite hS g))),
        IsPentagon A B C D E → L.stageList F₀ = p ++ A :: B :: C :: r →
          L'.stageList F₀ = p ++ A :: D :: E :: C :: r → Links M hS h hk R L L'

variable (hback : LinksBackForth M hS h hk R) (hpent : LinksPentagon M hS h hk R)

omit [T2Space M] [CompactSpace M] in
/-- A chain of flips with the ends of a layout on a 2-cell gives a layout with that chain. -/
theorem exists_layout_of_isChain {L : Filling.Layout (CuspSite hS g)}
    (hL : IsChoiceLayout h hk R L) {F₀ : Finset (CuspSite hS g)}
    (hF₀ : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F₀) {p : List (Triangles (CuspSite hS g))}
    (hp : List.IsChain PolygonFlips.IsFlip p) (hhead : p.head? = (L.stageList F₀).head?)
    (hlast : p.getLast? = (L.stageList F₀).getLast?) :
    ∃ L', IsChoiceLayout h hk R L' ∧ L.AgreeOff S.Γ F₀ L' ∧ L'.stageList F₀ = p := by
  have h0 : (L.stageList F₀).head? = some (L.stage F₀ 0) := by
    simp [Filling.Layout.stageList, List.range_succ_eq_map]
  have h1 : (L.stageList F₀).getLast? = some (L.stage F₀ (L.len F₀)) := by
    simp [Filling.Layout.stageList, List.range_succ]
  rw [h0] at hhead
  rw [h1] at hlast
  obtain ⟨p, rfl⟩ : ∃ p', p = L.stage F₀ 0 :: p' := ⟨p.tail, by
    cases p with
    | nil => simp at hhead
    | cons A p => simp at hhead; simp [hhead]⟩
  obtain ⟨q, hT, hq⟩ := Filling.IsTwoCell.exists_flips (quad_site_cuspSites h hk) hF₀
    (hL.isLayout.isTriangulation F₀ hF₀ 0 (Nat.zero_le _)) hp
  obtain ⟨L', hL', hE', htri, hb, ha, hread, hoff⟩ := Filling.exists_relist hL.isLayout
    hL.isEquivariant hF₀ p.length q (fun j => (L.stage F₀ 0 :: p).getD j (L.stage F₀ 0)) (by simp)
    (by
      have := hlast
      rw [List.getLast?_eq_getElem?] at this
      simpa [List.getD_eq_getElem?_getD] using congrArg (Option.getD · (L.stage F₀ 0)) this)
    hT hq
  refine ⟨L', ⟨hL', hE', fun A hA => by rw [htri]; exact hL.tri_eq A hA⟩,
    ⟨htri, hb, ha, hoff⟩, ?_⟩
  obtain ⟨hn, -, hst⟩ := hread 1
  simp only [one_smul, Finset.image_id'] at hn hst
  refine List.ext_getElem (by simp [Filling.Layout.stageList, hn]) fun j h1 h2 => ?_
  simp [Filling.Layout.stageList, hst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    funext fun t : Finset (CuspSite hS g) => Finset.image_id' (s := t)]

include hM hg hR hback hpent

/-- Layouts that differ on one orbit by a homotopy are linked. -/
theorem links_of_homotopic {L L' : Filling.Layout (CuspSite hS g)}
    (hL : IsChoiceLayout h hk R L) (hL' : IsChoiceLayout h hk R L')
    {F₀ : Finset (CuspSite hS g)} (hF₀ : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F₀)
    (hoff : L.AgreeOff S.Γ F₀ L')
    (hhom : FlipHomotopic (L.stageList F₀) (L'.stageList F₀)) :
    Links M hS h hk R L L' := by
  have hvalid : ∀ p q : List (Triangles (CuspSite hS g)), FlipHomotopic p q →
      (List.IsChain PolygonFlips.IsFlip p ↔ List.IsChain PolygonFlips.IsFlip q) ∧
        p.head? = q.head? ∧ p.getLast? = q.getLast? := by
    intro p q hpq
    induction hpq with
    | rel p q h => exact h.isChain_iff
    | refl p => exact ⟨Iff.rfl, rfl, rfl⟩
    | symm p q _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
    | trans p q r _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, ih.2.1.trans ih'.2.1, ih.2.2.trans ih'.2.2⟩
  suffices key : ∀ p q : List (Triangles (CuspSite hS g)), FlipHomotopic p q →
      ∀ L L', IsChoiceLayout h hk R L →
      IsChoiceLayout h hk R L' → L.AgreeOff S.Γ F₀ L' → L.stageList F₀ = p →
        L'.stageList F₀ = q → Links M hS h hk R L L' from
    key _ _ hhom L L' hL hL' hoff rfl rfl
  clear hhom hoff hL hL' L L'
  intro p q hpq
  induction hpq with
  | rel p q hst =>
    intro L L' hL hL' hoff hp hq
    cases hst with
    | back l' r' hfl => exact hback L L' hL hL' F₀ hF₀ hoff l' r' hfl hp hq
    | square l' r' hsq =>
      exact fun T v T₁ v₁ hT hT₁ => isIndexLinked_of_isLaidOut_same hM hg hL'
        (hT.square hL hL' hF₀ hoff hsq hp hq) hT₁
    | pentagon l' r' hpe => exact hpent L L' hL hL' F₀ hF₀ hoff l' r' hpe hp hq
  | refl p =>
    rintro L L' hL hL' hoff rfl he T v T₁ v₁ hT hT₁
    exact isIndexLinked_of_isLaidOut_same hM hg hL hT
      (hT₁.congr hL' hL hoff.2.1.symm hoff.2.2.1.symm
        fun F hF => (hL.stageList_eq_of_agreeOff hL' hF₀ hoff he F hF).symm)
  | symm p q _ ih =>
    rintro L L' hL hL' ⟨h1, h2, h3, h4⟩ rfl rfl T v T₁ v₁ hT hT₁
    let _ := cuspAction hS
    exact (ih L' L hL' hL ⟨h1.symm, h2.symm, h3.symm, fun F hF =>
      ⟨(h4 F hF).1.symm, (h4 F hF).2.1.symm, (h4 F hF).2.2.symm⟩⟩ rfl rfl T₁ v₁ T v hT₁ hT).symm
  | trans p q s hpq' _ ih ih' =>
    rintro L L' hL hL' hoff rfl rfl T v T₁ v₁ hT hT₁
    let _ := cuspAction hS
    obtain ⟨hc, hh, hl⟩ := hvalid _ _ hpq'
    obtain ⟨L'', hL'', hoff'', rfl⟩ := exists_layout_of_isChain hS h hk hL hF₀
      (hc.1 (hL.isLayout.isChain_stageList hF₀)) hh.symm hl.symm
    obtain ⟨U, w, hU⟩ := exists_isLaidOut hM hg hR hL''
    refine (ih L L'' hL hL'' hoff'' rfl rfl T v U w hT hU).trans
      (ih' L'' L' hL'' hL' ?_ rfl rfl U w T₁ v₁ hU hT₁)
    exact ⟨hoff.1.trans hoff''.1.symm, hoff.2.1.trans hoff''.2.1.symm,
      hoff.2.2.1.trans hoff''.2.2.1.symm, fun F hF =>
      ⟨(hoff.2.2.2 F hF).1.trans (hoff''.2.2.2 F hF).1.symm,
        (hoff.2.2.2 F hF).2.1.trans (hoff''.2.2.2 F hF).2.1.symm,
        (hoff.2.2.2 F hF).2.2.trans (hoff''.2.2.2 F hF).2.2.symm⟩⟩

/-- Layouts with the same cells below and above are linked. -/
theorem links_of_below_eq {L L' : Filling.Layout (CuspSite hS g)}
    (hL : IsChoiceLayout h hk R L) (hL' : IsChoiceLayout h hk R L') (htri : L'.tri = L.tri)
    (hb : L'.below = L.below) (ha : L'.above = L.above) :
    Links M hS h hk R L L' := by
  obtain ⟨K, hK⟩ := Filling.exists_finset_twoCell (cuspSiteAction (hΓ := hS) hk h)
  suffices key : ∀ s : Finset (Finset (CuspSite hS g)), ∀ L, IsChoiceLayout h hk R L →
      L'.tri = L.tri → L'.below = L.below → L'.above = L.above →
      (∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F → (∀ γ : S.Γ, F.image (γ • ·) ∉ s) →
        L'.stageList F = L.stageList F) → Links M hS h hk R L L' from
    key K L hL htri hb ha fun F hF hno => absurd (hK F hF) fun ⟨γ, hγ⟩ => hno γ hγ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro L hL _ hb ha hs T v T₁ v₁ hT hT₁
    exact isIndexLinked_of_isLaidOut_same hM hg hL hT
      (hT₁.congr hL' hL hb.symm ha.symm fun F hF => (hs F hF fun γ => Finset.notMem_empty _).symm)
  | @insert F₀ s _ ih =>
    intro L hL htri hb ha hs T v T₁ v₁ hT hT₁
    let _ := cuspAction hS
    by_cases hF₀ : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F₀
    swap
    · refine ih L hL htri hb ha (fun F hF hno => hs F hF fun γ hγ => ?_) T v T₁ v₁ hT hT₁
      rcases Finset.mem_insert.1 hγ with h' | h'
      · exact hF₀ (h' ▸ Filling.isTwoCell_image (cuspSiteAction (hΓ := hS) hk h) hF γ)
      · exact hno γ h'
    obtain ⟨e, n, t, -, he, -, ht, -, hte, -⟩ := hL.exists_stageTrees hR hF₀
    have hne : ∀ (L : Filling.Layout (CuspSite hS g)),
        L.stageList F₀ = L.stage F₀ 0 :: (L.stageList F₀).tail := fun L => by
      simp [Filling.Layout.stageList, List.range_succ_eq_map]
    have h00 : L'.stage F₀ 0 = L.stage F₀ 0 := by
      rw [hL'.isLayout.stage_zero F₀ hF₀, hL.isLayout.stage_zero F₀ hF₀, hb, htri]
    have hlast : (L'.stageList F₀).getLast? = (L.stageList F₀).getLast? := by
      simp only [Filling.Layout.stageList, List.range_succ, List.map_append, List.map_cons,
        List.map_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        hL'.isLayout.stage_len F₀ hF₀, hL.isLayout.stage_len F₀ hF₀, ha, htri]
    have hhead : (L'.stageList F₀).head? = (L.stageList F₀).head? := by
      rw [hne L, hne L', List.head?_cons, List.head?_cons, h00]
    obtain ⟨L'', hL'', hoff, he''⟩ := exists_layout_of_isChain hS h hk hL hF₀
      (hL'.isLayout.isChain_stageList hF₀) hhead hlast
    have hhom : FlipHomotopic (L.stageList F₀) (L''.stageList F₀) := by
      have hp := hL.isLayout.isChain_stageList hF₀
      have hq := hL'.isLayout.isChain_stageList hF₀
      rw [he'', hne L, hne L']
      rw [hne L] at hp
      rw [hne L', h00] at hq
      rw [← hte] at hp hq
      rw [h00, ← hte]
      refine flipHomotopic_of_isChain he (by omega) hp hq ?_
      rw [hne L, hne L', List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some_inj] at hlast
      simp only [h00] at hlast
      simp only [← hte] at hlast
      exact hlast.symm
    obtain ⟨U, w, hU⟩ := exists_isLaidOut hM hg hR hL''
    refine
      (links_of_homotopic hS hM hg h hk hR hback hpent hL hL'' hF₀ hoff hhom T v U w hT hU).trans
      (ih L'' hL'' (htri.trans hoff.1.symm) (hb.trans hoff.2.1.symm) (ha.trans hoff.2.2.1.symm)
        (fun F hF hno => ?_) U w T₁ v₁ hU hT₁)
    by_cases horb : ∀ γ : S.Γ, F₀.image (γ • ·) ≠ F
    · have e1 := hs F hF fun γ hγ => ?_
      · rw [e1]
        simp only [Filling.Layout.stageList, (hoff.2.2.2 F horb).1, (hoff.2.2.2 F horb).2.2]
      rcases Finset.mem_insert.1 hγ with h' | h'
      · exact horb γ⁻¹ (by rw [← h', Finset.image_image]; simp [Function.comp_def])
      · exact hno γ h'
    · obtain ⟨γ, rfl⟩ := not_forall_not.1 horb
      obtain ⟨-, -, hn, -, hst⟩ := hL''.isEquivariant.twoCell γ F₀ hF₀
      obtain ⟨-, -, hn', -, hst'⟩ := hL'.isEquivariant.twoCell γ F₀ hF₀
      have h2 := congrArg (List.map (Finset.image (Finset.image (γ • ·)))) he''
      simp only [Filling.Layout.stageList, List.map_map] at h2
      simp only [Filling.Layout.stageList, hn, hn']
      exact (List.map_congr_left fun j _ => hst' j).trans
        (h2.symm.trans (List.map_congr_left fun j _ => (hst j).symm))

/-- **Two realisations of one choice are linked**, if the back and forth and the pentagon steps
link. -/
theorem isIndexLinked_of_isRealised (T : GluedTetrahedra M) (v) (T₁ : GluedTetrahedra M) (v₁)
    (hT : IsRealised h hk R T v) (hT₁ : IsRealised h hk R T₁ v₁) :
    letI := cuspAction hS
    IsIndexLinked (cuspShift hS h) hT.development hT₁.development := by
  obtain ⟨L₀, hC₀⟩ := hR.exists_isChoiceLayout
  obtain ⟨L, hL, e1, e2, e3, hTL⟩ :=
    exists_isLaidOut_of_isRealised hg hT hC₀
  obtain ⟨L', hL', e1', e2', e3', hTL'⟩ :=
    exists_isLaidOut_of_isRealised hg hT₁ hC₀
  exact links_of_below_eq hS hM hg h hk hR hback hpent hL hL' (e1'.trans e1.symm)
    (e2'.trans e2.symm) (e3'.trans e3.symm) T v T₁ v₁ hTL hTL'

end SpineCalculus

end
