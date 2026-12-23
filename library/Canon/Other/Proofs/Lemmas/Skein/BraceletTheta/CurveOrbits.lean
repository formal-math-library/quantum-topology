import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.BangleDiagram
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.ColourClass
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.ComponentColouring
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.LoopProduct
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.NormalColourLead
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.ParallelOrbit
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.InjectiveNormal
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Select

/-!
# The strands of the colouring of a bangle

A bangle has a normal diagram of parallel copies of its curves. Its colouring is the weighted sum
of the colourings of the curves, and the strand through a spot tells the curve: the spots of a
loop form weight many closed strands, each with the colouring of the loop, those of the arcs reach
the boundary. Closed strands that run in parallel have one colouring, so belong to one loop, two
loops with one colouring being isotopic. The colouring of one loop is one closed strand, and that
of the arcs has no closed strand.

## Main results

* `Canon.MarkedSurface.IntegerLamination.exists_componentLabelling`
* `Canon.MarkedSurface.IntegerLamination.forall_or_forall_not_of_loop`
* `Canon.MarkedSurface.IntegerLamination.not_of_invariant_arcs`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon

open Skein TriangleGluing

namespace MarkedSurface

variable {S : MarkedSurface}

namespace ShiftBoxes

variable {B : ShiftBoxes S} {T : IdealTriangulation S}

variable {D : CurveDiagram S}

/-- The slid image of one curve. -/
private lemma slidImage_single (k : Fin D.numCurves) :
    B.slidImage (D.single k) = B.slidePunctured D k '' paramDomain (D.isArc k) :=
  show (⋃ _ : Fin 1, B.slidePunctured D k '' paramDomain (D.isArc k)) = _ from iUnion_const _

/-- The strands of an embedded diagram over a slid diagram are its curves. -/
private lemma exists_curveEquiv (hD : D.IsCrossingless) {α : Skein.Tangle S.punctured}
    (hd : α.IsEmbeddedDiagram) (himg : Prod.fst '' α.image = B.slidImage D) :
    ∃ e : Fin D.numCurves ≃ Fin α.numLoops ⊕ Fin α.numArcs, ∀ k,
      strandPos α (e k) '' times (e k) = B.slidePunctured D k '' paramDomain (D.isArc k) ∧
        (e k).isRight = D.isArc k := by
  classical
  obtain ⟨K, hK⟩ := exists_shiftField B hD.flatLink
  have H := hK.isShiftHeight.toIsLinkHeight
  obtain ⟨κ, hκ⟩ := hd.exists_strandEquiv
    (B.isEmbeddedDiagram_shiftTangle (L := hD.flatLink) hD H)
    ((B.fst_image_shiftTangle H).trans himg.symm)
  let L := hD.flatLink
  let σ : Fin (B.shiftTangle L _ H).numLoops ⊕ Fin (B.shiftTangle L _ H).numArcs ≃
      Fin D.numCurves :=
    ((Fintype.equivFin (LoopIndex L)).symm.sumCongr (Fintype.equivFin (ArcIndex L)).symm).trans
      ((Equiv.sumComm _ _).trans <|
        (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun i => by simp)).trans
          (Equiv.sumCompl fun i : Fin D.numCurves => L.isArc i = true))
  refine ⟨σ.symm.trans κ, fun k => ?_⟩
  obtain ⟨s, rfl⟩ := σ.surjective k
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  refine ⟨(hκ s).1.trans ?_, (hκ s).2.trans ?_⟩
  · rcases s with i | i
    · rw [show D.isArc (σ (.inl i)) = false from loopOf_isArc L i]
      rfl
    · rw [show D.isArc (σ (.inr i)) = true from arcOf_isArc L i]
      rfl
  · rcases s with i | i
    exacts [(loopOf_isArc L i).symm, (arcOf_isArc L i).symm]

variable {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)

include htri hG in
/-- A colouring that adds up to the points on the edges of a loop of a normal slid diagram is the
colouring of that loop. -/
private lemma hasNormalColour_single (hD : D.IsCrossingless) {α : Skein.Tangle S.punctured}
    {β : ∀ k, Skein.Tangle (G.piece k).punctured} (hn : G.IsNormal Tp α β)
    {k : Fin D.numCurves} {i : Fin α.numLoops}
    (hi : strandPos α (.inl i) '' univ = B.slidePunctured D k '' paramDomain (D.isArc k))
    {d : Fin T.numFaces × Fin 3 → ℕ} (hd : ∀ h : Fin T.numFaces × Fin 3,
      (ShiftBoxes.edgePoints T (B.slidImage (D.single k)) (T.gluing.side h.1 h.2) : ℤ) =
        sideTotal d h) : B.HasNormalColour T (D.single k) d := by
  obtain ⟨β', hn'⟩ := hn.exists_isNormal_select (f := fun _ : Fin 1 => i)
    (g := (Fin.elim0 : Fin 0 → Fin α.numArcs)) (hf := fun a b _ => Subsingleton.elim a b)
    (hg := fun a => a.elim0)
  let γ : StatedTangle S.punctured :=
    ⟨α.select (fun _ : Fin 1 => i) Fin.elim0 (fun a b _ => Subsingleton.elim a b)
      (fun a => a.elim0), fun _ => 1⟩
  have himg : Prod.fst '' γ.image = B.slidImage (D.single k) := by
    rw [slidImage_single, ← hi]
    ext x
    rw [Skein.Tangle.mem_fst_image_iff]
    refine ⟨?_, fun ⟨t, ht, e⟩ => ⟨.inl ⟨0, Nat.one_pos⟩, t, ht, e⟩⟩
    rintro ⟨j | j, t, ht, e⟩
    exacts [⟨t, trivial, e⟩, Fin.elim0 j]
  have huniq : ∀ δ : StatedTangle S.punctured, δ.IsEmbeddedDiagram →
      Prod.fst '' δ.image = B.slidImage (D.single k) → δ.IsIsotopic γ := fun δ hδ hX => by
    have := S.secondCountableTopology_carrier
    have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
    exact StatedTangle.isIsotopic_of_shadow_eq hδ hn'.isEmbeddedDiagram (hX.trans himg.symm)
      (fun _ q => Fin.elim0 q.1) fun _ _ q => Fin.elim0 q.1
  obtain ⟨K, hK⟩ := exists_shiftField B (hD.single k).flatLink
  refine ⟨hD.single k, _, hK.isShiftHeight, γ,
    huniq _ (B.isEmbeddedDiagram_shiftTangle (L := (hD.single k).flatLink) (hD.single k)
      hK.isShiftHeight.toIsLinkHeight) (B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight),
    fun _ => rfl, ⟨⟨G, Tp, π, β', htri, hG, hn'⟩, fun h => ?_⟩⟩
  rw [← hd h, IdealTriangulation.crossingCount, ShiftBoxes.edgePoints, ← himg, image_image]

end ShiftBoxes

namespace IntegerLamination

variable (μ : IntegerLamination S) (hS : S.BoundaryMarked) (B : ShiftBoxes S)
  (T : IdealTriangulation S) {cs : Fin μ.numCurves → Fin T.numFaces × Fin 3 → ℕ}
  (hcs : ∀ i, B.HasNormalColour T (μ.toCurveDiagram.single i) (cs i))

include hS hcs in
/-- A bangle has a normal diagram of copies of the curves; its colouring is the weighted sum of
theirs. -/
private lemma exists_normalBangle (u : Fin μ.numCurves → ℕ) :
    ∃ (D : CurveDiagram S) (ρ : Fin D.numCurves → Fin μ.numCurves) (α : Skein.Tangle S.punctured)
      (β : ∀ k, Skein.Tangle (T.faceGluing.piece k).punctured),
      D.IsIrreducible ∧ (∀ k, (D.single k).IsIsotopic (μ.toCurveDiagram.single (ρ k))) ∧
      (∀ i, (Finset.univ.filter fun k => ρ k = i).card = u i) ∧
      T.faceGluing.IsNormal (fun _ => triangleTriangulation) α β ∧
      Prod.fst '' α.image = B.slidImage D ∧
      T.IsNormalWithColour α fun l => ∑ i, u i * cs i l := by
  classical
  obtain ⟨D₀, hD₀, hcol₀, ⟨ρ, hρ, hcard⟩, -⟩ := exists_hasNormalColour_prod.{0} μ u hS hcs
  -- moved to have a normal slid shadow
  obtain ⟨Φ, ⟨hΦ, h0, hland⟩, hN⟩ := B.exists_isNormalShadow_slideMotion
    T.isIdealTriangle_faceGluing T.isCompatible_faceGluing hD₀
  obtain ⟨D, hD, hiso, himg₀, -⟩ := B.exists_diagram_of_slide_motion Φ hΦ hD₀.1 h0 hland
  obtain ⟨-, ε, hε⟩ := hiso.exists_matching hD₀.1
  obtain ⟨K, hK⟩ := exists_shiftField B hD.flatLink
  obtain ⟨α, β, hi, hp, hn, himg⟩ := (himg₀ ▸ hN :) _
    (B.isPlus_shiftTangle hK.isShiftHeight.toIsLinkHeight)
    (B.isEmbeddedDiagram_shiftTangle (L := hD.flatLink) hD hK.isShiftHeight.toIsLinkHeight)
    (B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight)
  obtain ⟨c, hc⟩ :=
    hn.exists_isNormalWithColour T.isIdealTriangle_faceGluing T.isCompatible_faceGluing
  refine ⟨D, ρ ∘ ε.symm, α.toTangle, β, hD₀.of_isIsotopic hiso, fun k => ?_, fun i => ?_, hn,
    himg, ?_⟩
  · have := hε.single_isIsotopic (ε.symm k)
    rw [ε.apply_symm_apply] at this
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ this) (hρ _)
  · rw [← hcard i]
    exact Finset.card_equiv ε.symm fun k => by simp
  · have hcol : B.HasNormalColour T D c := ⟨hD, _, hK.isShiftHeight, α, hi, hp, hc⟩
    rw [hcol.eq_of_isIsotopic hcol₀ (Relation.EqvGen.symm _ _ hiso)] at hc
    convert hc using 1
    funext l
    simp [Finset.sum_apply]

open scoped Classical in
include hS hcs in
/-- **The labelled strands of a bangle.** The spots of the colouring of a bangle are labelled by
the loops and by the arcs together, a loop has weight many times its colouring, is closed, has a
spot and contains every strand parallel to one of its own. -/
theorem exists_componentLabelling {c : Option μ.Loop → Fin T.numFaces × Fin 3 → ℕ}
    (hcnone : c none = fun l => ∑ i ∈ μ.arcIndices, μ.weight i * cs i l)
    (hcsome : ∀ j : μ.Loop, c (some j) = cs j) :
    ∃ (hcW : T.gluing.IsCornerData fun l => ((∑ i, μ.weight i * cs i l : ℕ) : ℤ))
      (lab : Spot (fun l => ∑ i, μ.weight i * cs i l) → Option μ.Loop),
      IsComponentLabelling hcW (fun o => o.elim 1 fun j => μ.weight j) c lab ∧
      (∀ q j, lab q = some j → ¬T.gluing.IsBoundarySide q.1) ∧
      (∀ p q, lab q ≠ none →
        (∀ i, ((strandStep hcW)^[i] p).1 = ((strandStep hcW)^[i] q).1) → lab p = lab q) ∧
      ∀ j, ∃ q, lab q = some j := by
  obtain ⟨D, ρ, α, β, hD, hiso, hcard, hn, himg, hc⟩ :=
    μ.exists_normalBangle hS B T hcs μ.weight
  obtain ⟨cW, hcW'⟩ : ∃ cW, cW = fun l => ∑ i, μ.weight i * cs i l := ⟨_, rfl⟩
  show ∃ (hcW : T.gluing.IsCornerData fun l => (((fun l => ∑ i, μ.weight i * cs i l) l : ℕ) : ℤ))
    (lab : TriangleGluing.Spot (fun l => ∑ i, μ.weight i * cs i l) → Option μ.Loop), _
  rw [← hcW'] at hc ⊢
  obtain ⟨lab', hglue, hother, htrans, hbd, harc, hsurj, hside⟩ :=
    hn.exists_strandLabel T.isIdealTriangle_faceGluing T.isCompatible_faceGluing hc
  obtain ⟨e, he⟩ := ShiftBoxes.exists_curveEquiv hD.1 hn.isEmbeddedDiagram himg
  have hkind : ∀ k, μ.isArc (ρ k) = (e k).isRight := fun k =>
    ((he k).2.trans (CurveDiagram.isArc_eq_of_single_isIsotopic (hiso k))).symm
  set hcd := hc.isCornerData
  -- the colouring of each strand
  let d : Fin α.numLoops ⊕ Fin α.numArcs → Fin T.numFaces × Fin 3 → ℕ := fun s l =>
    (Finset.univ.filter fun j : Fin (cW l) => lab' (strandEnd cW (⟨l, j⟩, true)) = s).card
  have hlab' : IsComponentLabelling hcd (fun _ => 1) d lab' :=
    ⟨hglue, hother, fun s l => by rw [one_mul]; convert rfl⟩
  have hpts : ∀ k (h : Fin T.numFaces × Fin 3),
      (ShiftBoxes.edgePoints T (B.slidImage (D.single k)) (T.gluing.side h.1 h.2) : ℤ) =
        sideTotal (d (e k)) h := fun k h => by
    have := hlab'.card_side {e k} h
    simp only [Finset.sum_singleton, one_mul, Finset.mem_singleton] at this
    rw [Finset.filter_filter] at this
    have hside' := (hside h (e k)).symm.trans
      ((congrArg Finset.card (Finset.ext fun q => by simp [and_comm])).trans this)
    rw [ShiftBoxes.edgePoints, ShiftBoxes.slidImage_single, ← (he k).1, ← image_comp, sideTotal]
    exact_mod_cast hside' 
  have hloop : ∀ k, μ.isArc (ρ k) = false →
      d (e k) = cs (ρ k) := fun k hk => by
    have hk' := (hkind k).symm.trans hk
    obtain ⟨i, hi⟩ : ∃ i, e k = .inl i := by
      generalize e k = s at hk'
      rcases s with i | i
      exacts [⟨i, rfl⟩, by simp at hk']
    have hset := (he k).1
    rw [hi] at hset
    exact (ShiftBoxes.hasNormalColour_single T.isIdealTriangle_faceGluing
      T.isCompatible_faceGluing hD.1 hn hset (hpts k)).eq_of_isIsotopic (hcs (ρ k)) (hiso k)
  let cls : Fin D.numCurves → Option μ.Loop := fun k =>
    if h : μ.isArc (ρ k) = false then some ⟨ρ k, h⟩ else none
  have hcls : ∀ {k j}, cls k = some j ↔ ρ k = j.1 := fun {k j} => by
    simp only [cls]
    refine ⟨fun h => ?_, fun h => by rw [dif_pos (h ▸ j.2)]; exact congrArg some (Subtype.ext h)⟩
    split_ifs at h with h'
    exact congrArg Subtype.val (Option.some.inj h)
  let lab : Spot cW → Option μ.Loop := fun q => cls (e.symm (lab' q))
  have hint : ∀ q j, lab q = some j → ¬T.gluing.IsBoundarySide q.1 := fun q j hq hb => by
    have h := hkind (e.symm (lab' q))
    rw [hcls.1 hq, e.apply_symm_apply, hbd q hb, j.2] at h
    exact Bool.false_ne_true h
  refine ⟨hcd, lab, ⟨fun q => by simp only [lab, hglue], fun q => by simp only [lab, hother],
    ?_⟩, hint, fun p q hq hpar => ?_, fun j => ?_⟩
  · -- the segments at a corner
    intro o l
    have hsome : ∀ j : μ.Loop, (Finset.univ.filter fun x : Fin (cW l) =>
        lab (strandEnd cW (⟨l, x⟩, true)) = some j).card = μ.weight j * cs j l := fun j => by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun x => e.symm (lab' (strandEnd cW (⟨l, x⟩, true))))
        (t := Finset.univ.filter fun k => ρ k = j.1) fun x hx => Finset.mem_filter.2
          ⟨Finset.mem_univ _, hcls.1 (Finset.mem_filter.1 hx).2⟩,
        ← hcard j.1, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (Finset.mem_filter.1 hk).2
      rw [← hk', ← hloop k (hk' ▸ j.2)]
      refine congrArg Finset.card (Finset.ext fun x => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_eq]
      exact ⟨fun h => h.2, fun h => ⟨hcls.2 (by rw [h, e.symm_apply_apply, hk']), h⟩⟩
    rcases o with _ | j
    swap
    · simp only [Option.elim_some, hcsome]
      convert hsome j using 3
    have htot := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := fun x : Fin (cW l) => lab (strandEnd cW (⟨l, x⟩, true))) fun x _ => Finset.mem_univ _
    rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_option,
      Finset.sum_congr rfl fun j _ => hsome j] at htot
    have hsplit : cW l = c none l + ∑ j : μ.Loop, μ.weight j * cs j l := by
      simp only [hcnone, hcW']
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        fun i => μ.isArc i = true]
      refine congrArg₂ (· + ·) rfl ?_
      exact (Finset.sum_subtype (Finset.univ.filter fun i => ¬μ.isArc i = true)
        (p := fun i => μ.isArc i = false) (fun i => by simp) fun i => μ.weight i * cs i l)
    simp only [Option.elim_none, one_mul]
    convert Nat.add_right_cancel (htot.symm.trans hsplit) using 3
  · -- parallel closed strands
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hq
    set σ := strandStep hcd with hσ
    have hq' : ∀ r, lab' r = lab' q → ¬T.gluing.IsBoundarySide r.1 := fun r hr =>
      hint r j (by simp only [lab, hr]; exact hj)
    have hσl : ∀ (x : Spot cW) i, lab' (σ^[i] x) = lab' x := fun x i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', hσ, strandStep, hglue, hother]; exact ih
    have hint' : ∀ i, ¬T.gluing.IsBoundarySide (otherEnd cW (σ^[i] q)).1 := fun i =>
      hq' _ (by rw [hother, hσl])
    set A := IsAlongStrand hcd p
    have hA : ∀ r, A r → lab' r = lab' p ∧ ¬T.gluing.IsBoundarySide r.1 := by
      rintro r ⟨i, h | h⟩
      · refine ⟨by rw [← h, hσl], ?_⟩
        rw [← h, hpar i]
        exact hq' _ (hσl q i)
      · rw [← involutive_otherEnd cW r, ← h]
        refine ⟨by rw [hother, hσl], ?_⟩
        rw [otherEnd_fst_of_parallel hcd hpar i]
        exact hint' i
    have hAiff : ∀ r, A r ↔ lab' r = lab' p := fun r => ⟨fun h => (hA r h).1, fun h =>
      htrans A (fun _ => isAlongStrand_otherEnd_iff hcd) (fun _ => isAlongStrand_glueSpot_iff hcd)
        p r h ⟨0, .inl rfl⟩⟩
    -- the strand of `p` is closed, so a loop
    have hk : μ.isArc (ρ (e.symm (lab' p))) = false := by
      rw [hkind, e.apply_symm_apply]
      rcases hp : lab' p with i | i
      · rfl
      obtain ⟨r, hr, hrb⟩ := harc i
      exact absurd hrb (hA r ((hAiff r).2 (hr.trans hp.symm))).2
    have hkq : μ.isArc (ρ (e.symm (lab' q))) = false := by rw [hcls.1 hj]; exact j.2
    have hAq : ∀ r, IsAlongStrand hcd q r ↔ lab' r = lab' q := fun r => by
      refine ⟨?_, fun h => ?_⟩
      · rintro ⟨i, h | h⟩
        · rw [← h, hσl]
        · rw [← involutive_otherEnd cW r, ← h, hother, hσl]
      · exact htrans _ (fun _ => isAlongStrand_otherEnd_iff hcd)
          (fun _ => isAlongStrand_glueSpot_iff hcd) q r h ⟨0, .inl rfl⟩
    have hd : d (e (e.symm (lab' p))) = d (e (e.symm (lab' q))) := by
      funext l
      have := congrFun (weightCorner_alongStrand_eq hcd hint' hpar) l
      simp only [weightCorner, Finset.sum_boole,
        fun r => show IsAlongStrand hcd p r ↔ _ from hAiff r, hAq] at this
      simp only [e.apply_symm_apply, d]
      exact_mod_cast this
    have hρ : ρ (e.symm (lab' p)) = j.1 := (μ.injective_of_hasNormalColour hS hcs
      ((hloop _ hk).symm.trans (hd.trans (hloop _ hkq)))).trans (hcls.1 hj)
    rw [hj]
    exact hcls.2 hρ
  · obtain ⟨k, hk⟩ := Finset.card_pos.1 ((μ.weight_pos j.1).trans_eq (hcard j.1).symm)
    obtain ⟨q, hq⟩ := hsurj (e k)
    refine ⟨q, hcls.2 ?_⟩
    rw [hq, e.symm_apply_apply]
    exact (Finset.mem_filter.1 hk).2

include hcs in
/-- **A loop is one strand.** A set of spots of the colouring of a loop that is invariant along
the strands contains all spots or none. -/
theorem forall_or_forall_not_of_loop (j : μ.Loop)
    (hc : T.gluing.IsCornerData fun l => (cs j l : ℤ)) (A : Spot (cs j) → Prop)
    (h₁ : ∀ q, A (otherEnd _ q) ↔ A q) (h₂ : ∀ q, A (glueSpot hc q) ↔ A q) :
    (∀ q, A q) ∨ ∀ q, ¬A q := by
  obtain ⟨hD, h, H, α, hi, -, hn⟩ := hcs j
  obtain ⟨G, Tp, π, β, htri, hG, hN⟩ := hn.exists_isNormal
  obtain ⟨lab, -, -, htrans, -, -, -, -⟩ := hN.exists_strandLabel htri hG hn
  obtain ⟨f, -⟩ := hi.exists_endEquiv
  have harcs := Fintype.card_congr f
  have : Subsingleton (Fin α.numLoops ⊕ Fin α.numArcs) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, ← hi.numLoops_eq]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at harcs
    rw [← Nat.eq_of_mul_eq_mul_right two_pos harcs]
    show Fintype.card (ShiftBoxes.LoopIndex hD.flatLink) +
      Fintype.card (ShiftBoxes.ArcIndex hD.flatLink) ≤ 1
    rw [← Fintype.card_sum, Fintype.card_congr ((Equiv.sumComm _ _).trans <|
      (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun i => by simp)).trans
        (Equiv.sumCompl fun i : Fin hD.flatLink.numCurves => hD.flatLink.isArc i = true))]
    exact le_of_eq (Fintype.card_fin 1)
  by_cases hA : ∀ q, ¬A q
  · exact .inr hA
  push Not at hA
  obtain ⟨q, hq⟩ := hA
  exact .inl fun r => htrans A h₁ h₂ q r (Subsingleton.elim _ _) hq

include hS hcs in
/-- **The arcs have no closed strand.** A set of interior spots of the colouring of the arcs that
is invariant along the strands is empty. -/
theorem not_of_invariant_arcs {c₀ : Fin T.numFaces × Fin 3 → ℕ}
    (hc₀ : c₀ = fun l => ∑ i ∈ μ.arcIndices, μ.weight i * cs i l)
    (hc : T.gluing.IsCornerData fun l => (c₀ l : ℤ)) (A : Spot c₀ → Prop)
    (h₁ : ∀ q, A (otherEnd _ q) ↔ A q) (h₂ : ∀ q, A (glueSpot hc q) ↔ A q)
    (h₃ : ∀ q, T.gluing.IsBoundarySide q.1 → ¬A q) (q : Spot c₀) : ¬A q := by
  obtain ⟨D, ρ, α, β, hD, hiso, hcard, hn, himg, hcol⟩ :=
    μ.exists_normalBangle hS B T hcs fun i => if μ.isArc i = true then μ.weight i else 0
  obtain ⟨e, he⟩ := ShiftBoxes.exists_curveEquiv hD.1 hn.isEmbeddedDiagram himg
  obtain rfl : c₀ = fun l => ∑ i, (if μ.isArc i = true then μ.weight i else 0) * cs i l := by
    rw [hc₀]
    funext l
    simp only [ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  obtain ⟨lab, -, -, htrans, -, harc, -, -⟩ :=
    hn.exists_strandLabel T.isIdealTriangle_faceGluing T.isCompatible_faceGluing hcol
  intro hq
  obtain ⟨i, hi⟩ : ∃ i, lab q = .inr i := by
    rcases hl : lab q with i | i
    · exfalso
      have hk := (he (e.symm (.inl i))).2
      rw [e.apply_symm_apply, CurveDiagram.isArc_eq_of_single_isIsotopic (hiso _)] at hk
      have hne : (Finset.univ.filter fun k => ρ k = ρ (e.symm (.inl i))).card ≠ 0 :=
        Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      rw [hcard, ← hk] at hne
      exact hne (if_neg Bool.false_ne_true)
    · exact ⟨i, rfl⟩
  obtain ⟨r, hr, hb⟩ := harc i
  exact h₃ r hb (htrans A h₁ h₂ q r (hr.trans hi.symm) hq)

end IntegerLamination

end MarkedSurface

end Canon

end
