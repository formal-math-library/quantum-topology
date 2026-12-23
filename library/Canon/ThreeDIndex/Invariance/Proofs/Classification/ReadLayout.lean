/-
The layout of a realisation.
-/
import Canon.Lemmas.SpineCalculus.Filling.FlipStep
import Canon.Lemmas.SpineCalculus.PolygonFlips.Renaming
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Agree
import Canon.ThreeDIndex.Invariance.Proofs.Classification.ReadOff
import Canon.ThreeDIndex.Invariance.Proofs.Transport.Subordinate

/-!
# Layouts of realisations

The bridges of a realisation on the 2-cells, chosen once in each orbit, are the flips of an
equivariant layout of the realised choice.

## Main results

* `SpineCalculus.isBridge_smul`: translates of bridges are bridges.
* `SpineCalculus.exists_isLaidOut_of_isRealised`: a realisation is laid out by a layout.
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.PolygonFlips
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

-- equality of points is decided as in the files on regular triangulations
attribute [local instance 2000] decEqPoint

namespace PolygonFlips

/-- The layers on a face of a filling are flips from the triangulation cut by the lower cell to the
one cut by the upper cell. -/
theorem IsFilledBy.isChain_layerSeq {Λ ι κ : Type*} [DecidableEq ι] {K : CellShape ι κ}
    {vert : Λ → Fin 4 → ι} {nb : Λ × Fin 4 → Λ × Fin 4} {solid : Finset ι → Set Λ}
    {list : κ → List Λ} (h : IsFilledBy K vert nb solid list) (i : κ) {A B : Triangles ι}
    (hA : IsFront vert nb (K.face i) (solid (K.fst i))
      (sidesOn vert (solid (K.fst i)) (K.face i)) A)
    (hB : IsFront vert nb (K.face i) (solid (K.snd i))
      (sidesOn vert (solid (K.snd i)) (K.face i)) B) :
    List.IsChain IsFlip (layerSeq A ((list i).map (tetVerts vert))) ∧
      (layerSeq A ((list i).map (tetVerts vert))).getLast? = some B := by
  obtain ⟨e, n, t, u, he, ht, -, hX, -⟩ := h.fronts i
  obtain ⟨Y, hl, hcap, hfin⟩ := h.exists_finish i
  obtain ⟨-, -, hch, w, -, hlast, hY⟩ :=
    hl.exists_front h.pairing he (by omega : 0 + t.leaves ≤ n) hX
  have hA' : A = t.tris e 0 := Finset.coe_injective (hA.image_eq.symm.trans hX.image_eq)
  subst hA'
  refine ⟨hch, ?_⟩
  rw [hlast, Option.some_inj]
  refine Finset.coe_injective (hY.image_eq.symm.trans (Eq.trans ?_ hB.image_eq))
  ext T
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨nb y, ⟨hcap y hy, ?_⟩, h.pairing.verts_nb y⟩
    rw [h.pairing.verts_nb]
    obtain hy' | hy' := hl.mem_start_or_mem y hy
    exacts [hy'.2, (Finset.image_subset_image (Finset.erase_subset _ _)).trans
      (h.tetVerts_subset_face hy')]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨nb s, hfin s hs, h.pairing.verts_nb s⟩

/-- The quadrilateral of a flip across four points consists of these points. -/
theorem quadSet_eq_of_isFlip {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    {w : ι → V} {A : Triangles ι} {Q : Finset ι} (hQ : Q.card = 4)
    (h : IsFlip A (flipAcross A Q)) {q : Fin 4 → ι}
    (hq : Filling.IsFlip w A (flipAcross A Q) q) : Filling.quadSet q = Q := by
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› fun a b => Classical.propDecidable (a = b)
  obtain ⟨s, t, hs, ht, hs', ht', hst⟩ := h.exists_quad hQ
  have hsub : ∀ r ∈ A, r ∉ flipAcross A Q → r ⊆ Filling.quadSet q := fun r hr hr' => by
    rw [← hq.biUnion_sdiff]
    exact Finset.subset_biUnion_of_mem id (Finset.mem_sdiff.2 ⟨hr, hr'⟩)
  exact (Finset.eq_of_subset_of_card_le (hst ▸ Finset.union_subset (hsub s hs hs') (hsub t ht ht'))
    (hQ.symm ▸ (Finset.card_image_le.trans (by simp)))).symm

end PolygonFlips

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [T2Space M] [CompactSpace M] {T : GluedTetrahedra M}
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {v : T.Lift S → Fin 4 → OnePoint ℂ}

/-- **Translates of bridges are bridges.** -/
theorem isBridge_smul (hS : S.IsOriented) (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
    (γ : S.Γ) {P P' : Set (OnePoint ℂ)} {list : List (T.Lift S)} (hl : IsBridge v P P' list) :
    IsBridge v (moebiusAtInfinity (deckMatrix hS γ) '' P)
      (moebiusAtInfinity (deckMatrix hS γ) '' P') (list.map (Lift.smul γ)) := by
  have hF : ∀ x, (S.proj (γ.1.toHomeomorph x) : M) = (Homeomorph.refl M) (S.proj x) := fun x =>
    congrArg Subtype.val (congrArg S.homeomorph.symm
      (Quotient.sound (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩)))
  have hc : ∀ L : T.Lift S, carryLift T (Homeomorph.refl M) γ.1.toHomeomorph hF L =
      Lift.smul γ L := fun L => rfl
  have hvert : carryVertices hF (deckMatrix hS γ) v = v := funext fun L => by
    obtain ⟨L, rfl⟩ := (carryLift T (Homeomorph.refl M) γ.1.toHomeomorph hF).surjective L
    rw [carryVertices_carryLift]
    exact (Lift.vertex_smul hS hv γ L).symm
  have := isBridge_carry hF (deckMatrix hS γ) v hl
  rwa [hvert, funext hc] at this

variable {k : ℕ} {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

omit [T2Space M] [CompactSpace M] in
/-- The sites are the parabolic fixed points. -/
theorem cuspOf_bijective : Function.Bijective (cuspOf (hΓ := hS) h) :=
  ⟨cuspOf_injective h, fun p => (exists_cuspPoint_eq (hΓ := hS) h p.2).imp fun _ e => Subtype.ext e⟩

variable {h hk} {R : Space → Finset (Fin 4 → CuspSite hS g)}

omit [T2Space M] [CompactSpace M] in
/-- In a realisation the trace of a choice is the trace of its solid tetrahedra. -/
theorem IsRealised.image_solidQuadruples (hT : IsRealised h hk R T v) {x : Space}
    (hx : IsVertex (cuspSites (hΓ := hS) hk h) x) :
    (solidQuadruples (hΓ := hS) v h hk x).image (fun q => Finset.univ.image q) =
      (R x).image fun q => Finset.univ.image q := by
  ext s
  simp only [Finset.mem_image]
  constructor <;> rintro ⟨q, hq, rfl⟩
  exacts [exists_image_eq_of_quadruplePoints h (hT.solid x hx) q hq,
    exists_image_eq_of_quadruplePoints h (hT.solid x hx).symm q hq]

variable {L₀ : Filling.Layout (CuspSite hS g)}

/-- **A bridge on a 2-cell is a list of flips between the traces of the choice.** -/
theorem exists_stages_of_isBridge (hg : S.IsEqualVolumeSystem g) (hT : IsRealised h hk R T v)
    (hL₀ : IsChoiceLayout h hk R L₀) {F : Finset (CuspSite hS g)}
    (hF : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F) :
    ∃ (list : List (T.Lift S)) (q : ℕ → Fin 4 → CuspSite hS g)
      (St : ℕ → Finset (Finset (CuspSite hS g))),
      IsBridge v (cuspPoint hS g '' L₀.below F) (cuspPoint hS g '' L₀.above F) list ∧
      list.map (fun Λ => Set.range (v Λ)) =
        (List.range list.length).map (fun j => cuspPoint hS g '' Filling.quadSet (q j)) ∧
      (∀ j ≤ list.length,
        Filling.IsConeTriangulation (cuspSites (hΓ := hS) hk h).site F (St j)) ∧
      (∀ j < list.length,
        Filling.IsFlip (cuspSites (hΓ := hS) hk h).site (St j) (St (j + 1)) (q j)) ∧
      St 0 = L₀.stage F 0 ∧ St list.length = L₀.stage F (L₀.len F) := by
  let _ := cuspAction hS
  have hba := hL₀.isLayout.cells
  have hv := hT.hasIdealVertices
  obtain ⟨list, hlist⟩ := exists_isBridge_of_isFilled hg hT.isFilled hba
  have hfill := isFilledBy_cuspShape hv hT.isParabolicFixedPoint hg hT.isFilled hba hlist
  let i : {F // Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F} := ⟨F, hF⟩
  let e := Lift.pairEquiv (T := T) (S := S)
  obtain ⟨hA, hB, hne, hi⟩ := hba F hF
  have h3 : 3 ≤ F.card := by
    obtain ⟨_, _, -, -, -, -, h3⟩ := id hF
    exact h3
  have hvert : ∀ L i, ((Lift.cuspDevelopment hS v hv hT.isParabolicFixedPoint).liftVert L i).1 =
      v (e L) i := fun L i => Lift.liftVert_cuspDevelopment hS v hv hT.isParabolicFixedPoint L i
  have hfst := isFront_cuspSolid hvert hg hT.isFilled hfill.pairing e.bijective hA hB hne hi h3
  have hsnd := isFront_cuspSolid hvert hg hT.isFilled hfill.pairing e.bijective hB hA hne.symm
    (Finset.inter_comm _ _ |>.trans hi) h3
  obtain ⟨hch, hlast⟩ := hfill.isChain_layerSeq i (A := _) (B := _)
    (by rw [face_cuspShape hba]; exact hfst) (by rw [face_cuspShape hba]; exact hsnd)
  set E := Equiv.ofBijective _ (cuspOf_bijective (hS := hS) h) with hEdef
  have hEc : ∀ U : Finset (CuspSite hS g), (U.image (cuspOf h)).image E.symm = U := fun U => by
    rw [Finset.image_image]
    exact (Finset.image_congr fun u _ => E.symm_apply_apply u).trans Finset.image_id'
  have hEt : ∀ U : Finset (Finset (CuspSite hS g)),
      (U.image (Finset.image (cuspOf h))).image (Finset.image E.symm) = U := fun U => by
    rw [Finset.image_image]
    exact (Finset.image_congr fun u _ => hEc u).trans Finset.image_id'
  -- the lists of the vertices of the members, as sites
  set D := Lift.cuspDevelopment hS v hv hT.isParabolicFixedPoint
  set Qs : List (Finset (CuspSite hS g)) :=
    (((list F).map e.symm).map (tetVerts D.liftVert)).map (Finset.image E.symm) with hQs
  set A := Filling.faceTrace (cuspSites (hΓ := hS) hk h).site F (L₀.tri (L₀.below F)) with hAdef
  set B := Filling.faceTrace (cuspSites (hΓ := hS) hk h).site F (L₀.tri (L₀.above F)) with hBdef
  rw [hT.image_solidQuadruples hA.centre_spec.1, ← hL₀.tri_eq _ hA] at hch hlast
  rw [hT.image_solidQuadruples hB.centre_spec.1, ← hL₀.tri_eq _ hB] at hlast
  have hseq : layerSeq A Qs =
      (layerSeq (A.image (Finset.image (cuspOf h)))
        (((list F).map e.symm).map (tetVerts D.liftVert))).map
          (Finset.image (Finset.image E.symm)) := by
    rw [← layerSeq_image E.symm.injective, hEt]
  have hchain : List.IsChain PolygonFlips.IsFlip (layerSeq A Qs) := by
    rw [hseq, List.isChain_map]
    exact hch.imp fun _ _ hf => hf.image E.symm.injective
  have hlen : Qs.length = (list F).length := by simp [hQs]
  let St : ℕ → Finset (Finset (CuspSite hS g)) := fun j => (layerSeq A Qs).getD j A
  have hSt : ∀ j, ∀ hj : j ≤ Qs.length,
      St j = (layerSeq A Qs)[j]'(by rw [length_layerSeq]; omega) := fun j hj =>
    List.getD_eq_getElem _ _ (by rw [length_layerSeq]; omega)
  have hflip : ∀ j (hj : j < Qs.length),
      PolygonFlips.IsFlip (St j) (flipAcross (St j) Qs[j]) ∧
        St (j + 1) = flipAcross (St j) Qs[j] := fun j hj => by
    have h1 := hSt j hj.le
    have h2 := hSt (j + 1) hj
    rw [getElem_layerSeq_succ A Qs hj, ← h1] at h2
    refine ⟨?_, h2⟩
    have := hchain.getElem j (by rw [length_layerSeq]; omega)
    rwa [getElem_layerSeq_succ A Qs hj, ← h1] at this
  have h0 : St 0 = A := (hSt 0 (Nat.zero_le _)).trans (getElem_layerSeq_zero A Qs)
  obtain ⟨r, hr⟩ : ∃ r, layerSeq A Qs = A :: r := by cases Qs <;> exact ⟨_, rfl⟩
  have hrlen : r.length = Qs.length := by simpa [hr] using length_layerSeq A Qs
  obtain ⟨q, hcone, hf⟩ := hF.exists_flips (quad_site_cuspSites h hk) (T := A) (l := r)
    (by rw [hAdef, ← hL₀.isLayout.stage_zero F hF]
        exact hL₀.isLayout.isTriangulation F hF 0 (Nat.zero_le _)) (hr ▸ hchain)
  rw [← hr, hrlen] at hcone hf
  have hq : ∀ j, ∀ hj : j < Qs.length, Filling.quadSet (q j) = Qs[j] := fun j hj => by
    have hfj : Filling.IsFlip (cuspSites (hΓ := hS) hk h).site (St j) (St (j + 1)) (q j) := hf j hj
    refine quadSet_eq_of_isFlip ?_ (hflip j hj).1 ((hflip j hj).2 ▸ hfj)
    simp only [hQs, List.getElem_map]
    rw [Finset.card_image_of_injective _ E.symm.injective, tetVerts,
      Finset.card_image_of_injective _ (hfill.pairing.injective _)]
    rfl
  refine ⟨list F, q, St, hlist F hF, ?_, fun j hj => hcone j (hlen ▸ hj),
    fun j hj => hf j (hlen ▸ hj), h0.trans (hL₀.isLayout.stage_zero F hF).symm, ?_⟩
  · refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range]
    have hj : j < Qs.length := by simpa [hlen] using h₁
    rw [hq j hj]
    simp only [hQs, List.getElem_map, tetVerts, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      ← Set.range_comp]
    refine congrArg Set.range (funext fun c => ?_)
    show _ = (cuspOf h (E.symm _)).1
    rw [show cuspOf h (E.symm (D.liftVert (e.symm (list F)[j]) c)) =
      D.liftVert (e.symm (list F)[j]) c from E.apply_symm_apply _, hvert, e.apply_symm_apply]
  · rw [hlen.symm, hSt _ le_rfl, hL₀.isLayout.stage_len F hF, ← hBdef]
    have hl : (layerSeq A Qs).getLast? = some B := by
      rw [hseq, List.getLast?_map]
      exact (congrArg _ hlast).trans (congrArg some (hEt B))
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hl
    obtain ⟨_, hl⟩ := hl
    simp only [length_layerSeq, Nat.add_sub_cancel] at hl
    exact hl

/-- **Every realisation is laid out by a layout** with the given cells below and above. -/
theorem exists_isLaidOut_of_isRealised (hg : S.IsEqualVolumeSystem g) (hT : IsRealised h hk R T v)
    (hL₀ : IsChoiceLayout h hk R L₀) :
    ∃ L : Filling.Layout (CuspSite hS g), IsChoiceLayout h hk R L ∧ L.tri = L₀.tri ∧
      L.below = L₀.below ∧ L.above = L₀.above ∧ IsLaidOut h hk R L T v := by
  set C := cuspSites (hΓ := hS) hk h
  set ρ := cuspSiteAction (hΓ := hS) hk h
  let act : S.Γ → List (T.Lift S) × (ℕ → Fin 4 → CuspSite hS g) ×
      (ℕ → Finset (Finset (CuspSite hS g))) → List (T.Lift S) × (ℕ → Fin 4 → CuspSite hS g) ×
      (ℕ → Finset (Finset (CuspSite hS g))) :=
    fun γ d => (d.1.map (Lift.smul γ), fun j i => γ • d.2.1 j i,
      fun j => (d.2.2 j).image (Finset.image (γ • ·)))
  let _ : MulAction S.Γ (Finset (CuspSite hS g)) :=
    { smul := fun γ F => F.image (γ • ·)
      one_smul := fun F => show F.image _ = F by simp
      mul_smul := fun γ δ F => show F.image _ = (F.image _).image _ by
        simp [Finset.image_image, Function.comp_def, mul_smul] }
  have : Nonempty (List (T.Lift S) × (ℕ → Fin 4 → CuspSite hS g) ×
      (ℕ → Finset (Finset (CuspSite hS g)))) :=
    ⟨([], fun _ _ => Orbit.of 1 ⟨0, hk⟩, fun _ => ∅)⟩
  have hE := hL₀.isEquivariant
  have hL := hL₀.isLayout
  obtain ⟨f, hfmove, hf⟩ := Filling.exists_equivariant_choice
    (D := {F | Filling.IsTwoCell C F})
    (fun γ F hF => isTwoCell_image_smul h hk hF γ)
    (fun γ F hF he => eq_one_of_image_smul_eq h hk hF he)
    act
    (fun γ δ d => by
      simp [act, Finset.image_image, Function.comp_def, mul_smul, List.map_map,
        Lift.mul_smul])
    (fun F d =>
      IsBridge v (cuspPoint hS g '' L₀.below F) (cuspPoint hS g '' L₀.above F) d.1 ∧
      d.1.map (fun Λ => Set.range (v Λ)) =
        (List.range d.1.length).map (fun j => cuspPoint hS g '' Filling.quadSet (d.2.1 j)) ∧
      (∀ j ≤ d.1.length, Filling.IsConeTriangulation C.site F (d.2.2 j)) ∧
      (∀ j < d.1.length, Filling.IsFlip C.site (d.2.2 j) (d.2.2 (j + 1)) (d.2.1 j)) ∧
      d.2.2 0 = L₀.stage F 0 ∧ d.2.2 d.1.length = L₀.stage F (L₀.len F))
    (fun γ F hF ⟨list, q, St⟩ ⟨hb, hr, hc, hq, h0, hn⟩ => by
      obtain ⟨e₁, e₂, e₃, -, e₅⟩ := hE.twoCell γ F hF
      show IsBridge v (cuspPoint hS g '' L₀.below (F.image (γ • ·)))
          (cuspPoint hS g '' L₀.above (F.image (γ • ·))) (list.map (Lift.smul γ)) ∧ _
      refine ⟨?_, ?_, ?_⟩
      · rw [e₁, e₂, ← moebius_image_cuspPoint, ← moebius_image_cuspPoint]
        exact isBridge_smul hS hT.hasIdealVertices γ hb
      · refine List.ext_getElem (by simp [act]) fun j h₁ h₂ => ?_
        have hj : j < list.length := by simpa [act] using h₁
        have := List.getElem_of_eq hr (i := j) (by simpa using hj)
        simp only [List.getElem_map, List.getElem_range] at this
        simp only [act, List.getElem_map, List.getElem_range, Lift.vertex_smul hS
          hT.hasIdealVertices, Filling.quadSet]
        rw [← Function.comp_def (moebiusAtInfinity (deckMatrix hS γ)), Set.range_comp, this,
          moebius_image_cuspPoint, Filling.quadSet, Finset.image_image]
        rfl
      · simp only [act, List.length_map]
        show _ ∧ _ ∧ _ = L₀.stage (F.image (γ • ·)) 0 ∧
          _ = L₀.stage (F.image (γ • ·)) (L₀.len (F.image (γ • ·)))
        exact ⟨fun j hj => Filling.isConeTriangulation_move γ (hc j hj) ρ,
          fun j hj => CellFlips.isFlip_move ρ γ (hq j hj),
          by rw [e₅, ← h0], by rw [e₃, e₅, ← hn]⟩)
    fun F hF => by
      obtain ⟨list, q, St, h'⟩ := exists_stages_of_isBridge hg hT hL₀ hF
      exact ⟨(list, q, St), h'⟩
  have hfm : ∀ (γ : S.Γ) F, Filling.IsTwoCell C F → f (F.image (γ • ·)) = act γ (f F) :=
    fun γ F hF => hfmove γ F hF
  refine ⟨⟨L₀.tri, L₀.below, L₀.above, fun F => (f F).1.length, fun F => (f F).2.1,
    fun F => (f F).2.2⟩, ⟨⟨hL.null, hL.tri_isTriangulation, hL.cells,
      fun F hF => (hf F hF).2.2.1, fun F hF => (hf F hF).2.2.2.1,
      fun F hF => (hf F hF).2.2.2.2.1.trans (hL.stage_zero F hF),
      fun F hF => (hf F hF).2.2.2.2.2.trans (hL.stage_len F hF)⟩,
    ⟨hE.tri, fun γ F hF => ?_, hE.det_pos⟩, hL₀.tri_eq⟩, rfl, rfl, rfl,
    hT, fun F hF => ⟨(f F).1, (hf F hF).1, (hf F hF).2.1⟩⟩
  show L₀.below _ = _ ∧ L₀.above _ = _ ∧ (f _).1.length = _ ∧
    (∀ j i, (f (F.image (γ • ·))).2.1 j i = _) ∧ ∀ j, (f (F.image (γ • ·))).2.2 j = _
  rw [hfm γ F hF]
  exact ⟨(hE.twoCell γ F hF).1, (hE.twoCell γ F hF).2.1, List.length_map _,
    fun _ _ => rfl, fun _ => rfl⟩

end SpineCalculus

end
