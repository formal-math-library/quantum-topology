/-
The bridges of two laid-out triangulations around a pentagon.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Classification.OrbitLists
import Canon.ThreeDIndex.Invariance.Proofs.Classification.PentagonData
import Canon.ThreeDIndex.Invariance.Proofs.Lift.PentagonStep

/-!
# Fillings around a pentagon

Two triangulations laid out by layouts that agree off the orbit of a 2-cell and differ there by
the two ways around a pentagon fill the cells at infinity with lists that agree off the orbit and
are on it translates of lists that differ by two members against three.

## Main results

* `SpineCalculus.IsLaidOut.exists_isPentagonFilling`: the filling data of a pentagon step.
-/

noncomputable section

open Function Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.PolygonFlips
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

namespace PolygonFlips

variable {ι : Type*} [DecidableEq ι]

/-- The triangulation after the first `j` layers is the one at the place `j`. -/
theorem getLast?_layerSeq_take (A : Triangles ι) (l : List (Finset ι)) {j : ℕ}
    (hj : j ≤ l.length) : (layerSeq A (l.take j)).getLast? = (layerSeq A l)[j]? := by
  induction l generalizing A j with
  | nil =>
    obtain rfl : j = 0 := by simpa using hj
    simp [layerSeq]
  | cons Q l ih =>
    cases j with
    | zero => simp [layerSeq]
    | succ j =>
      have hj' : j < (layerSeq (flipAcross A Q) l).length := by
        simp only [length_layerSeq, List.length_cons] at hj ⊢
        omega
      simp only [List.take_succ_cons, layerSeq, List.getElem?_cons_succ, List.getLast?_cons,
        ih _ (by simpa using hj), List.getElem?_eq_getElem hj', Option.getD_some]

end PolygonFlips

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]
  {T T₁ : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k} {v : T.Lift S → Fin 4 → OnePoint ℂ}
  {v₁ : T₁.Lift S → Fin 4 → OnePoint ℂ}
  {R : Space → Finset (Fin 4 → CuspSite hS g)} {L L' : Filling.Layout (CuspSite hS g)}

/-- **The filling data of a pentagon step**: the bridges of two triangulations laid out by layouts
that differ on one orbit by the two ways around a pentagon. -/
theorem IsLaidOut.exists_isPentagonFilling (hT : IsLaidOut h hk R L T v)
    (hT₁ : IsLaidOut h hk R L' T₁ v₁) (hg : S.IsEqualVolumeSystem g)
    (hL : IsChoiceLayout h hk R L) (hL' : IsChoiceLayout h hk R L')
    {F₀ : Finset (CuspSite hS g)}
    (hF₀ : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F₀) (hoff : L.AgreeOff S.Γ F₀ L')
    {A B C D E : Triangles (CuspSite hS g)} {p r : List (Triangles (CuspSite hS g))}
    (hp : IsPentagon A B C D E) (he : L.stageList F₀ = p ++ A :: B :: C :: r)
    (he' : L'.stageList F₀ = p ++ A :: D :: E :: C :: r) :
    letI := cuspAction hS
    ∃ list list' tr pre post L₁ L₂ pre' post' M₁ M₂ M₃ pa pb pc pd pe,
      Development.IsPentagonFilling (cuspShape h hk L.below L.above) hT.isRealised.development
        hT₁.isRealised.development (cuspSolid hS v h hk Lift.pairEquiv) list
        (cuspSolid hS v₁ h hk Lift.pairEquiv) list' tr pre post L₁ L₂ pre' post' M₁ M₂ M₃
        pa pb pc pd pe := by
  let _ := cuspAction hS
  obtain ⟨list, hfill, hverts, hmul, hfront⟩ := hT.exists_orbitLists hg hL hF₀
  obtain ⟨list', hfill', hverts', hmul', -⟩ := hT₁.exists_orbitLists hg hL' hF₀
  rw [hoff.2.1, hoff.2.2.1] at hfill'
  obtain ⟨x₁, x₂, x₃, x₄, x₅, X, st⟩ :=
    hL.isLayout.exists_isPentagonStep hL'.isLayout hF₀ hp he he'
  set j := p.length with hj
  let i₀ : {F // Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F} := ⟨F₀, hF₀⟩
  let tr : S.Γ → {F // Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F} := fun γ =>
    ⟨F₀.image (γ • ·), isTwoCell_image_smul h hk hF₀ γ⟩
  have hlen : (list i₀).length = L.len F₀ := by
    simpa using congrArg List.length (hverts i₀)
  have hlen' : (list' i₀).length = L'.len F₀ := by
    simpa using congrArg List.length (hverts' i₀)
  have h2 := st.snd.lt
  have hn := st.len_eq
  have hget : ∀ i (hi : i < (list i₀).length),
      tetVerts hT.isRealised.development.liftVert (list i₀)[i] =
        (Filling.quadSet (L.flip F₀ i)).image (cuspOf h) := fun i hi =>
    (List.getElem_map _).symm.trans
      ((List.getElem_of_eq (hverts i₀) (i := i) (by simpa using hi)).trans (by simp [i₀]))
  have hget' : ∀ i (hi : i < (list' i₀).length),
      tetVerts hT₁.isRealised.development.liftVert (list' i₀)[i] =
        (Filling.quadSet (L'.flip F₀ i)).image (cuspOf h) := fun i hi =>
    (List.getElem_map _).symm.trans
      ((List.getElem_of_eq (hverts' i₀) (i := i) (by simpa using hi)).trans (by simp [i₀]))
  refine ⟨list, list', tr, (list i₀).take j, (list i₀).drop (j + 2),
    (list i₀)[j]'(by omega), (list i₀)[j + 1]'(by omega), (list' i₀).take j,
    (list' i₀).drop (j + 3), (list' i₀)[j]'(by omega), (list' i₀)[j + 1]'(by omega),
    (list' i₀)[j + 2]'(by omega), cuspOf h x₁, cuspOf h x₂, cuspOf h x₃, cuspOf h x₄,
    cuspOf h x₅, ?_⟩
  refine
    { shape := isShape_cuspShape hL.isLayout.cells
      filled := hfill
      filled' := hfill'
      solid_eq := fun Q => ?_
      solid_mul := fun γ Q _ hx => mul_mem_cuspSolid hT.isRealised.hasIdealVertices γ Q hx
      solid_mul' := fun γ Q _ hx => mul_mem_cuspSolid hT₁.isRealised.hasIdealVertices γ Q hx
      same := fun i hi => ?_
      injective := fun γ δ e => ?_
      list_tr := fun γ => ?_
      list_tr' := fun γ => ?_
      pre_eq := ?_
      post_eq := ?_
      nodup := st.nodup.map (cuspOf_injective h)
      verts := ?_
      verts' := ?_
      start := fun γ A₀ hA₀ => ?_ }
  · exact (hT.isRealised.image_tetVerts_cuspSolid (Lift.liftVert_cuspDevelopment hS v _ _) hg
      Lift.pairEquiv.surjective Q).trans (hT₁.isRealised.image_tetVerts_cuspSolid
        (Lift.liftVert_cuspDevelopment hS v₁ _ _) hg Lift.pairEquiv.surjective Q).symm
  · obtain ⟨hn, hflip, -⟩ := hoff.2.2.2 i.1 fun γ e => hi ⟨γ, Subtype.ext e⟩
    rw [hverts i, hverts' i, hn, hflip]
  · have e' := congrArg (Finset.image (γ⁻¹ • ·)) (congrArg Subtype.val e).symm
    exact inv_mul_eq_one.1 (eq_one_of_image_smul_eq h hk hF₀ (by
      simpa [tr, Finset.image_image, Function.comp_def, mul_smul] using e'))
  · rw [hmul γ (tr γ) i₀ rfl rfl]
    congr 1
    rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop]
  · rw [hmul' γ (tr γ) i₀ rfl rfl]
    congr 1
    rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons,
      List.take_append_drop]
  · refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
    simp only [List.length_map, List.length_take] at hi
    simp only [List.getElem_map, List.getElem_take, hget, hget', st.quadSet_below i (by omega)]
  · refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
    simp only [List.length_map, List.length_drop] at hi
    simp only [List.getElem_map, List.getElem_drop, hget, hget']
    rw [show j + 3 + i = j + 2 + i + 1 by omega,
      st.quadSet_above (j + 2 + i) (by omega) (by omega)]
  · simp [hget, st.fst.quad, st.snd.quad, Finset.image_insert]
  · have e : ({x₃, x₄, x₅, x₂} : Finset (CuspSite hS g)) = {x₂, x₃, x₄, x₅} := by
      ext y; simp; tauto
    simp [hget', st.fst'.quad, st.snd'.quad, st.trd'.quad, e, Finset.image_insert]
  obtain ⟨-, -, hn', -, hstage⟩ := hL.isEquivariant.twoCell γ F₀ hF₀
  rw [hfront (tr γ), Finset.coe_inj] at hA₀
  have hf : Injective fun u : CuspSite hS g => cuspOf h (γ • u) :=
    (cuspOf_injective h).comp (MulAction.injective γ)
  set f := fun u : CuspSite hS g => cuspOf h (γ • u) with hfdef
  have hfan : ∀ u₁ u₂ u₃ u₄ u₅, (fan u₁ u₂ u₃ u₄ u₅).image (Finset.image f) =
      fan (γ • cuspOf h u₁) (γ • cuspOf h u₂) (γ • cuspOf h u₃) (γ • cuspOf h u₄)
        (γ • cuspOf h u₅) := fun _ _ _ _ _ => by
    simp [fan, Finset.image_insert, hfdef, cuspOf_smul]
  refine ⟨X.image (Finset.image f), ?_, ?_⟩
  · simp only [← hfan, ← Finset.image_union]
    exact (Finset.disjoint_image (Finset.image_injective hf)).2 st.disjoint
  · have hpre : (((list i₀).take j).map fun x => (γ * x.1, x.2)).map
        (tetVerts hT.isRealised.development.liftVert) =
      ((List.range (L.len (tr γ).1)).map fun i =>
        (Filling.quadSet (L.flip (tr γ).1 i)).image (cuspOf h)).take j := by
      rw [← hverts, hmul γ (tr γ) i₀ rfl rfl, List.map_take, List.map_take]
    rw [hpre, hA₀, getLast?_layerSeq_take _ _ (by simp [tr, hn']; omega),
      hL.layerSeq_stage (tr γ).2, ← hfan, ← Finset.image_union, ← st.stage_eq]
    rw [List.getElem?_map, Filling.Layout.stageList, List.getElem?_map,
      List.getElem?_range (by simp [tr, hn']; omega)]
    simp only [Option.map_some, tr, hstage j, Finset.image_image]
    congr 2
    funext t
    exact Finset.image_image

end SpineCalculus

end
