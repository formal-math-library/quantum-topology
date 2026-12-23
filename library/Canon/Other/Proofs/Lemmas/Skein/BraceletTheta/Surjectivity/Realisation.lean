import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Surjectivity.BoundaryArcs
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Surjectivity.LandingTargets
import Canon.Other.Proofs.Lemmas.Skein.MarkedCapping.Support
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftOrder
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.MotionIsotopy
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Realisation.Normal

/-!
# A colouring and the boundary curves in one diagram

A colouring is that of a link in normal position. Small semicircles about the marked points miss
this link, one motion carries all ends onto landing intervals, and with the slide undone this is
one diagram without crossing: some of its curves have the colouring, the others hold a boundary
curve on each boundary edge.

## Main results

* `Canon.MarkedSurface.IsProperCurveFamily.exists_slid_diagram`
* `Canon.IdealTriangulation.exists_realisation`
-/

noncomputable section

open Set Function MulOpposite
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

namespace MarkedSurface

open Skein TriangleGluing BasedQuantumTorus IdealTriangulation

variable {S : MarkedSurface}

/-- A proper family of curves is, after a motion with compact support and with the slide undone, a
diagram without crossing. -/
theorem IsProperCurveFamily.exists_slid_diagram {ι : Type*} [Finite ι] {a : ι → Bool}
    {γ : ι → ℝ → S.punctured} (h : IsProperCurveFamily a γ) (T : IdealTriangulation S)
    (B : ShiftBoxes S) :
    ∃ (G : CurveDiagram S) (e : ι ≃ Fin G.numCurves)
      (Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ z, Φ 0 z = z) ∧ (∃ K, IsCompact K ∧ ∀ r z, z ∉ K → Φ r z = z) ∧ G.IsCrossingless ∧
      ∀ i, G.isArc (e i) = a i ∧
        (∀ t ∈ paramDomain (a i), B.slideCurve G (e i) t = Φ 1 (γ i t)) ∧
        (a i = true → ∀ b, ∃ p, (Φ 1 (γ i (endParam b)) : S.carrier) ∈ B.landing p) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hinj : Injective fun p : {i // a i = true} × Bool => γ p.1.1 (endParam p.2) := by
    rintro ⟨⟨i, hi⟩, b⟩ ⟨⟨j, hj⟩, c⟩ e
    have hm : ∀ {k} (hk : a k = true) (d : Bool), endParam d ∈ paramDomain (a k) := fun hk d => by
      cases d <;> simp [hk, paramDomain, endParam]
    obtain ⟨rfl, -, hbc⟩ := h.meet i j _ (hm hi b) _ (hm hj c) e
    have := hbc hi
    cases b <;> cases c <;> simp [endParam] at this ⊢
  obtain ⟨Φ, hΦ, h0, hK, hl⟩ := T.exists_family_landing B
    (fun p : {i // a i = true} × Bool => h.isBoundaryPoint p.1.1 p.1.2 p.2) hinj
  choose p hp using hl
  set E := Fintype.equivFin ι
  have hfam := (h.map (Φ 1)).comp E.symm.injective
  let P : Fin (Fintype.card ι) → Bool → S.carrier := fun k b =>
    if hk : a (E.symm k) = true then (p (⟨E.symm k, hk⟩, b) : S.carrier) else γ (E.symm k) 0
  have hs := hfam.isSlidFamily (B := B) (P := P) fun k hk b => by
    have e : P k b = p (⟨E.symm k, hk⟩, b) := dif_pos hk
    exact ⟨e ▸ (p _).2, by simpa only [e, Function.comp_apply] using hp (⟨E.symm k, hk⟩, b)⟩
  refine ⟨hs.diagram 0, E, Φ, hΦ, h0, hK, hs.isCrossingless_diagram 0, fun i => ?_⟩
  have hi : (hs.diagram 0).isArc (E i) = a i := congrArg a (E.symm_apply_apply i)
  refine ⟨hi, fun t ht => ?_, fun ha b => ⟨_, hp (⟨i, ha⟩, b)⟩⟩
  refine (hs.slideCurve_diagram 0 (E i) (t := t) ?_).trans (by simp)
  simpa using ht

namespace ShiftBoxes

variable {B : ShiftBoxes S} {T : IdealTriangulation S} {c : Fin T.numFaces × Fin 3 → ℕ}

/-- A diagram whose slide a motion carries onto a positively ordered normal link with a colouring
has this colouring. -/
theorem hasNormalColour_of_slidImage_eq {D : CurveDiagram S} (hD : D.IsCrossingless)
    {α : StatedTangle S.punctured} (hp : α.IsPlus) (ho : α.toTangle.IsPositivelyOrdered)
    (hα : T.IsNormalWithColour α.toTangle c)
    {Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × S.punctured => Φ q.1 q.2)
    (h0 : ∀ z, Φ 0 z = z) (himg : B.slidImage D = Φ 1 '' (Prod.fst '' α.toTangle.image)) :
    B.HasNormalColour T D c := by
  obtain ⟨K, hK⟩ := exists_shiftField B hD.flatLink
  have hm : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x :=
    fun x hx => T.exists_marked_mem_boundary hx
  obtain ⟨A, s⟩ := α
  obtain rfl : s = fun _ => 1 := funext hp
  refine ⟨hD, _, hK.isShiftHeight, ⟨A, fun _ => 1⟩, isIsotopic_plus ?_, hp, hα⟩
  refine (Tangle.isIsotopic_of_motion hm hα.isEmbeddedDiagram
    (B.isEmbeddedDiagram_shiftTangle (L := hD.flatLink) hD hK.isShiftHeight.toIsLinkHeight) ho
    (B.isPositivelyOrdered_shiftTangle hm hK.isShiftHeight) hΦ h0 fun x => ?_).symm _ _
  rw [B.fst_image_shiftTangle, show B.slidImage hD.flatLink.toCurveDiagram = _ from himg]
  exact (Φ 1).injective.mem_set_image

/-- A colouring of an edge link has the shifted edge as crossing numbers. -/
theorem HasNormalColour.edgeSum_eq_edgeVector {D : CurveDiagram S} (h : B.HasNormalColour T D c)
    {e : Fin T.numEdges} (hL : T.IsEdgeLink e h.1.flatLink) :
    (T.gluing.edgeSum fun a => (c a : ℤ)) = T.gluing.edgeVector e := by
  obtain ⟨μ, -, -, hlead, -, -, hedge, -⟩ := exists_colourTrace B T halfVariable
  obtain ⟨z, hz⟩ := hedge e
  have hu := (hlead D h.1 c h).1
  rw [hz _ hL, unop_op, map_smul, Finsupp.smul_apply, smul_eq_mul, ← basis_apply,
    Module.Basis.repr_self] at hu
  exact (Finsupp.single_apply_ne_zero.1 (isUnit_of_mul_isUnit_right hu).ne_zero).1

end ShiftBoxes

/-- An edge link without crossing is irreducible. -/
theorem CurveDiagram.isIrreducible_single_of_isEdgeLink (hS : S.BoundaryMarked)
    (B : ShiftBoxes S) {T : IdealTriangulation S} {G : CurveDiagram S} {i : Fin G.numCurves}
    {hG : (G.single i).IsCrossingless} {e : Fin T.numEdges}
    (hL : T.IsEdgeLink e hG.flatLink) : (G.single i).IsIrreducible := by
  refine ⟨hG, fun j ⟨f, hf, hcomp, _⟩ => ?_⟩
  obtain ⟨z, -, hz⟩ := hG.exists_mk_single_eq_smul_one hS hf hcomp (hG.single j)
    ℤ[T;T⁻¹] halfVariable
  obtain ⟨μ, -, -, -, -, -, hedge, -⟩ := ShiftBoxes.exists_colourTrace B T halfVariable
  obtain ⟨n, hn⟩ := hedge e
  have h1 : (1 : T.gluing.ChekhovFockAlgebra halfVariable⁻¹) = basis _ _ 0 := by
    rw [basis_apply, monomial_zero]
  have hne : T.gluing.edgeVector e ≠ 0 :=
    (T.gluing.edgeVector_linearIndependent (T.not_transGen_nextCorner hS)).ne_zero e
  have h := hn _ hL
  rw [show MullerAlgebra.mk _ _ hG.flatLink = z • 1 from hz, map_smul, map_one] at h
  have h' := congrArg (fun x => (basis _ T.gluing.skewAdjacency).repr (unop x)
    (T.gluing.edgeVector e)) h
  simp only [unop_smul, unop_one, unop_op, map_smul, Finsupp.smul_apply, h1, ← basis_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, smul_eq_mul,
    mul_zero, mul_one] at h'
  exact Units.ne_zero _ h'.symm

end MarkedSurface

namespace IdealTriangulation

open MarkedSurface Skein

variable {S : MarkedSurface}

/-- A diagram without crossing holds curves whose colourings sum to a given one and, besides
them, a boundary curve on each boundary edge. -/
theorem exists_realisation (hb : S.BoundaryMarked) (B : ShiftBoxes S) (T : IdealTriangulation S)
    {a : Fin T.numFaces × Fin 3 → ℕ} (ha : T.gluing.IsCornerData fun k => (a k : ℤ)) :
    ∃ (G : CurveDiagram S) (c : Fin G.numCurves → Fin T.numFaces × Fin 3 → ℕ)
      (A : Finset (Fin G.numCurves)),
      G.IsCrossingless ∧ (∀ i, B.HasNormalColour T (G.single i) (c i)) ∧ ∑ i ∈ Aᶜ, c i = a ∧
      ∀ e, (T.edge e).IsBoundary → ∃ i ∈ A, (G.single i).IsBoundaryCurve ∧
        T.gluing.edgeSum (fun l => (c i l : ℤ)) = T.gluing.edgeVector e := by
  classical
  obtain ⟨α, hα, ho, hn⟩ := T.exists_isLink_isNormalWithColour a ha
  set s := tangleShadow α.toTangle
  have hsh := isProperCurveFamily_tangleShadow hn.isEmbeddedDiagram
  -- semicircles off the shadow
  have hKc : IsCompact (⋃ i, s i '' Icc 0 1) := isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn ((hsh.contMDiffOn i).continuousOn.mono fun t ht => by
      cases i <;> simp [paramDomain, ht.1, ht.2])
  obtain ⟨ρ, hρ, hmiss⟩ := B.exists_boxArc_notMem hKc
  have hall := hsh.sum (B.isProperCurveFamily_boxArc hρ) fun i u hu q t ht e => by
    refine hmiss q t ht (mem_iUnion.2 ⟨i, ?_⟩)
    rw [← e]
    rcases i with i | i
    · rw [← zero_add (1 : ℝ), (hsh.periodic (.inl i) rfl).image_Icc one_pos 0]
      exact mem_range_self u
    · exact mem_image_of_mem _ hu
  obtain ⟨G, E, Φ, hΦ, h0, ⟨K, hK, hout⟩, hG, hE⟩ := hall.exists_slid_diagram T B
  -- the curves of the link
  set σ := (Fintype.equivFin (Fin α.numLoops ⊕ Fin α.numArcs)).symm
  let f := fun k => E (.inl (σ k))
  have hf : Injective f := E.injective.comp (Sum.inl_injective.comp σ.injective)
  have himg : B.slidImage (G.select f hf) = Φ 1 '' (Prod.fst '' α.toTangle.image) := by
    rw [← iUnion_tangleShadow, image_iUnion, ← σ.surjective.iUnion_comp]
    refine iUnion_congr fun k => ?_
    obtain ⟨hi, ht, -⟩ := hE (.inl (σ k))
    rw [image_image]
    show B.slidePunctured (G.select f hf) k '' paramDomain (G.isArc (f k)) = _
    rw [show G.isArc (f k) = (σ k).isRight from hi]
    exact image_congr fun t h => Subtype.ext (ht t h)
  have hD := B.hasNormalColour_of_slidImage_eq (D := G.select f hf) (hG.select hf) hα.1 ho hn hΦ
    h0 himg
  -- the boundary curves
  have hbox : ∀ {q : S.marked} {e}, (T.edge e).IsBoundary →
      MapsTo (B.tailPath q) (Ico (-2) 0) (T.edge e).inner →
      T.IsEdgeLink e (hG.single (E (.inr q))).flatLink ∧
        (G.single (E (.inr q))).IsBoundaryCurve := fun {q e} heb he =>
    T.isEdgeLink_isBoundaryCurve_of_boxArc hb hG (hE (.inr q)).1 hρ hK (hout 1)
      ((hE (.inr q)).2.2 rfl) (fun t ht => (hE (.inr q)).2.1 t ht) heb he
  have hcol : ∀ i, ∃ c, B.HasNormalColour T (G.single i) c := fun i => by
    obtain ⟨j, rfl⟩ := E.surjective i
    refine ShiftBoxes.exists_hasNormalColour ?_
    rcases j with j | q
    · obtain ⟨k, rfl⟩ := σ.surjective j
      exact ⟨hG.single _, fun l => (hD.isIrreducible hb).2 k⟩
    · obtain ⟨e, heb, he⟩ : ∃ e, (T.edge e).IsBoundary ∧
          MapsTo (B.tailPath q) (Ico (-2) 0) (T.edge e).inner := by
        obtain ⟨h, hh, hs, -⟩ := B.exists_side_headPath q T
        exact ⟨_, hh, hs⟩
      exact CurveDiagram.isIrreducible_single_of_isEdgeLink hb B (hbox heb he).1
  choose c hc using hcol
  refine ⟨G, c, (Finset.univ.map ⟨f, hf⟩)ᶜ, hG, hc, ?_, fun e he => ?_⟩
  · rw [compl_compl, Finset.sum_map]
    exact (hD.eq_sum hb fun k => hc (f k)).symm
  · obtain ⟨q, hq⟩ := B.exists_headPath_mapsTo_inner T he
    refine ⟨E (.inr q), ?_, (hbox he hq).2, (hc _).edgeSum_eq_edgeVector (hbox he hq).1⟩
    simp [f]

end IdealTriangulation

end Canon

end
