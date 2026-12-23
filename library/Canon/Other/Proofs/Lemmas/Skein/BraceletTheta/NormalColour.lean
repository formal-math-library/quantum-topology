import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.SigningSupport
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.StateExponents.ConstantState
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.StateExponents.Support
import Canon.Other.Proofs.Lemmas.Skein.MarkedArcCount
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Balanced
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Colour
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.CuttingChange
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FaceArcs

/-!
# The colouring of a crossingless diagram

A crossingless diagram with marked points on the boundary, slid off them with all signs `+`, is
isotopic to a diagram in normal position; its colouring is the colouring of the diagram. The trace
of the Muller algebra of the triangulation gives the class of such a diagram the crossing numbers
of its colouring as unit lead, so the colouring is unique and depends on the class only, and its
other exponents come from dominated signings of the colouring, and the exponents of all signings
occur.

## Main definitions

* `Canon.MarkedSurface.ShiftBoxes.HasNormalColour`

## Main results

* `Canon.MarkedSurface.ShiftBoxes.exists_hasNormalColour`
* `Canon.MarkedSurface.ShiftBoxes.exists_colourTrace`
-/

noncomputable section

open MulOpposite
open scoped TensorProduct Manifold

namespace Canon

open Skein TriangleGluing BasedQuantumTorus IdealTriangulation

namespace MarkedSurface.ShiftBoxes

variable {S : MarkedSurface} (B : ShiftBoxes S) (T : IdealTriangulation S)

/-- The slid diagram, all signs `+` and the ends in positive order, is isotopic to a diagram in
normal position with the colouring `c`. -/
def HasNormalColour (D : CurveDiagram S) (c : Fin T.numFaces × Fin 3 → ℕ) : Prop :=
  ∃ (hD : D.IsCrossingless) (h : Fin hD.flatLink.numCurves → ℝ → ℝ)
    (H : IsShiftHeight B hD.flatLink h) (α : StatedTangle S.punctured),
    (B.shiftTangle hD.flatLink h H.toIsLinkHeight).IsIsotopic α ∧ α.IsPlus ∧
      T.IsNormalWithColour α.toTangle c

variable {B T} {D : CurveDiagram S} {c : Fin T.numFaces × Fin 3 → ℕ}

/-- The colouring of a diagram is a corner datum. -/
theorem HasNormalColour.isCornerData (h : B.HasNormalColour T D c) :
    T.gluing.IsCornerData fun k => (c k : ℤ) :=
  let ⟨_, _, _, _, _, _, hα⟩ := h
  hα.isCornerData

/-- An irreducible diagram has a colouring. -/
theorem exists_hasNormalColour (hD : D.IsIrreducible) : ∃ c, B.HasNormalColour T D c := by
  obtain ⟨Φ, hΦ, hN⟩ :=
    B.exists_isNormalShadow_slideMotion T.isIdealTriangle_faceGluing T.isCompatible_faceGluing hD
  obtain ⟨K, hK⟩ := exists_shiftField B hD.1.flatLink
  obtain ⟨α, β, hi, hp, hn, -⟩ :=
    hN ((B.shiftTangle hD.1.flatLink _ hK.isShiftHeight.toIsLinkHeight).map (Φ 1))
      (fun _ => rfl)
      ((B.isEmbeddedDiagram_shiftTangle (L := hD.1.flatLink) hD.1
        hK.isShiftHeight.toIsLinkHeight).map (Φ 1))
      (by
        rw [StatedTangle.fst_image_map, B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight]
        rfl)
  obtain ⟨c, hc⟩ :=
    hn.exists_isNormalWithColour T.isIdealTriangle_faceGluing T.isCompatible_faceGluing
  exact ⟨c, hD.1, _, hK.isShiftHeight, α,
    .trans _ _ _ (StatedTangle.isIsotopic_map_family hΦ.1 hΦ.2.1 _) hi, hp, hc⟩

open IdealTriangulation in
open scoped Classical in
/-- The balanced trace of a triangulation gives the class of a diagram with a colouring the
exponents of the colouring as unit lead, and as exponents only the crossing numbers less twice the
numbers of negative places of dominated signings. The coefficient at the lead is a power of `v`,
for closed curves also at its negative. The links of an edge have as value a power of `v` times
the monomial of the shifted edge. A homomorphism to a ring of characteristic zero that sends `v` to
one sends the coefficient at the exponent of a signing of the colouring to a non-zero number. -/
theorem exists_colourTrace (B : ShiftBoxes S) (T : IdealTriangulation S) {k : Type} [CommRing k]
    (v : kˣ) :
    ∃ μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ,
      Function.Injective μ ∧ (∀ x, unop (μ x) ∈ T.gluing.balancedAlgebra v⁻¹) ∧
      (∀ (D : CurveDiagram S) (hD : D.IsCrossingless) c, B.HasNormalColour T D c →
        HasUnitLead (unop (μ (MullerAlgebra.mk k v hD.flatLink)))
          (T.gluing.edgeSum fun a => (c a : ℤ))) ∧
      (∀ (D : CurveDiagram S) (hD : D.IsCrossingless) c, B.HasNormalColour T D c → ∀ a,
        (basis v⁻¹ T.gluing.skewAdjacency).repr (unop (μ (MullerAlgebra.mk k v hD.flatLink)))
          a ≠ 0 →
          ∃ (M M' : Fin T.numFaces × Fin 3 → ℕ → Prop) (n : Fin T.numEdges → ℕ),
            T.gluing.IsDominatedSigning c M M' ∧
            (∀ h, n (T.gluing.side h.1 h.2) =
              ((Finset.range (sideCount c h)).filter (M h)).card) ∧
            a = fun e => T.gluing.edgeSum (fun l => (c l : ℤ)) e - 2 * n e) ∧
      (∀ (D : CurveDiagram S) (hD : D.IsCrossingless) c, B.HasNormalColour T D c → ∀ ε : ℤˣ,
        (ε = 1 ∨ ∀ i, D.isArc i = false) →
        ∃ z : ℤ, (basis v⁻¹ T.gluing.skewAdjacency).repr
          (unop (μ (MullerAlgebra.mk k v hD.flatLink)))
          (fun e => (ε : ℤ) * T.gluing.edgeSum (fun l => (c l : ℤ)) e) = ((v ^ z : kˣ) : k)) ∧
      (∀ i, ∃ z : ℤ, ∀ L, T.IsEdgeLink i L → μ (MullerAlgebra.mk k v L) =
        op (((v ^ z : kˣ) : k) •
          monomial v⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i))) ∧
      ∀ (R' : Type) [CommRing R'] [CharZero R'] (ψ : k →+* R'),
        Units.map (ψ : k →* R') v = 1 →
        ∀ (D : CurveDiagram S) (hD : D.IsCrossingless) c, B.HasNormalColour T D c →
          ∀ (M : Fin T.numFaces × Fin 3 → ℕ → Prop) (n : Fin T.numEdges → ℕ),
            T.gluing.IsSigning c M →
            (∀ h, n (T.gluing.side h.1 h.2) =
              ((Finset.range (sideCount c h)).filter (M h)).card) →
            ψ ((basis v⁻¹ T.gluing.skewAdjacency).repr (unop (μ (MullerAlgebra.mk k v hD.flatLink)))
              fun e => T.gluing.edgeSum (fun l => (c l : ℤ)) e - 2 * n e) ≠ 0 := by
  obtain ⟨f, hf⟩ := QuantumTrace.exists_isQuantumTrace (ω := v⁻¹) T
  obtain ⟨G, Tp, π, g, φ, μ, htri, hG, hcorner, hsum, hinj, hbal, hval⟩ :=
    MullerAlgebra.exists_balancedTrace B T (B.shiftHom v)
      (fun D hD h H => ⟨_,
        (B.shiftHom_mk v _).trans (B.shiftValue_eq_smul_mk_of_order v H)⟩)
      hf (fun α hα => hf.apply_badArc_eq_zero hα)
      fun P hP T' g hg γ => exists_value_eq_smul_monomial_endEdge hP T' g hg γ
  -- a diagram is up to a power of `v` a diagram in normal position with positive signs
  have hred : ∀ (D : CurveDiagram S) (hD : D.IsCrossingless) c, B.HasNormalColour T D c →
      ∃ (α : StatedTangle S.punctured) (β : ∀ j, Skein.Tangle (G.piece j).punctured) (z : ℤ),
        α.IsPlus ∧ G.IsNormal Tp α.toTangle β ∧ T.IsNormalWithColour α.toTangle c ∧
        ((∀ i, D.isArc i = false) → α.numArcs = 0) ∧
        unop (μ (MullerAlgebra.mk k v hD.flatLink)) = ((v ^ z : kˣ) : k) •
          φ (StatedSkeinAlgebra.mk S.puncturedOrientation (v⁻¹)⁻¹ α) := fun D hD c hc => by
    obtain ⟨hD', h, H, α, hi, hp, hc⟩ := hc
    obtain ⟨G', Tp', π', β', htri', hG', hn'⟩ := hc.exists_isNormal
    obtain ⟨β, hn⟩ := hn'.exists_isNormal_of_isCompatible htri' hG' htri hG
    obtain ⟨z, hz⟩ := hval D hD h H
    refine ⟨α, β, z, hp, hn, hc, fun harc => ?_,
      hz.trans (by rw [StatedSkeinAlgebra.mk_eq_of_isIsotopic hi])⟩
    rw [← numArcs_eq hi]
    show Fintype.card (ArcIndex hD'.flatLink) = 0
    refine Fintype.card_eq_zero_iff.2 ⟨?_⟩
    rintro ⟨i, hi'⟩
    exact Bool.false_ne_true ((harc i).symm.trans hi')
  have hpow : ∀ (D : CurveDiagram S) (hD : D.IsCrossingless) c, B.HasNormalColour T D c →
      ∀ ε : ℤˣ, (ε = 1 ∨ ∀ i, D.isArc i = false) → ∃ z : ℤ,
        (basis v⁻¹ T.gluing.skewAdjacency).repr (unop (μ (MullerAlgebra.mk k v hD.flatLink)))
          (fun e => (ε : ℤ) * T.gluing.edgeSum (fun l => (c l : ℤ)) e) = ((v ^ z : kˣ) : k) :=
    fun D hD c hc ε hε => by
      obtain ⟨α, β, z, hp, hn, hc, harc, hx⟩ := hred D hD c hc
      obtain ⟨z', hz'⟩ := hn.exists_repr_eq_zpow_of_forall_state_eq (g := g) htri hG hcorner
        (ε := ε) (fun q => by
          rcases hε with rfl | h
          · exact hp q
          · exact (Fin.cast (harc h) q.1).elim0) hc (hsum α β hn.isPreimage)
      refine ⟨z - z', ?_⟩
      rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul, hz', inv_zpow', ← Units.val_mul,
        ← zpow_add, sub_eq_add_neg]
  refine ⟨μ, hinj, hbal, fun D hD c hc => ?_, fun D hD c hc a ha => ?_, hpow, fun i => ?_,
    fun R' _ _ ψ hψ D hD c hc M n hM hn' => ?_⟩
  rotate_right
  · obtain ⟨α, β, z, hp, hn, hc, -, hx⟩ := hred D hD c hc
    rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
      show ψ ((v ^ z : kˣ) : k) = 1 from congrArg Units.val
        (show Units.map (ψ : k →* R') (v ^ z) = 1 by rw [map_zpow, hψ, one_zpow]), one_mul]
    exact hn.map_repr_ne_zero_of_isSigning (g := g) ψ (by rw [map_inv, hψ, inv_one]) htri hG hcorner
      hp hc (hsum α β hn.isPreimage) hM n hn'
  · obtain ⟨α, β, z, hp, hn, hc, -, hx⟩ := hred D hD c hc
    rw [hx]
    refine HasUnitLead.smul ?_ (Units.isUnit (v ^ z))
    convert hn.hasUnitLead_of_hasCornerValues (g := g) htri hG hcorner
      (fun j => exists_value_eq_smul_monomial_endEdge (htri j) (Tp j) (g j) (hcorner j)) hp
      (hsum _ β hn.isPreimage) using 1
    funext e
    obtain ⟨a, rfl⟩ := T.gluing.exists_side_eq e
    rw [edgeSum_side hc.isCornerData a, hc.crossingCount_side a]
    rfl
  · obtain ⟨α, β, z, hp, hn, hc, -, hx⟩ := hred D hD c hc
    rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul] at ha
    exact hn.exists_isDominatedSigning_of_repr_ne_zero (g := g) htri hG hcorner hp hc
      (hsum α β hn.isPreimage) (right_ne_zero_of_mul ha)
  -- the value on the links of an edge is the coefficient at the lead of a normal arc
  obtain ⟨u, hu⟩ := MullerAlgebra.exists_value_of_isEdgeLink B htri hG μ
    (fun α => φ (StatedSkeinAlgebra.mk S.puncturedOrientation (v⁻¹)⁻¹ α))
    (fun α α' h => by rw [StatedSkeinAlgebra.mk_eq_of_isIsotopic h])
    (fun D hD h H => let ⟨z, e⟩ := hval D hD h H; ⟨_, Units.isUnit (v ^ z), e⟩)
    (fun α β hp hn hloop j hj τ hτ =>
      hn.exists_isUnit_eq_smul_monomial_of_turnsTwice htri hG hcorner hsum hp hloop hj hτ) i
  by_cases hex : ∃ L, T.IsEdgeLink i L
  swap
  · exact ⟨0, fun L hL => absurd ⟨L, hL⟩ hex⟩
  obtain ⟨L, hL⟩ := hex
  obtain ⟨D, hD, hmk, hN, i₀, hi₀, hi, b, hb⟩ :=
    B.exists_normal_of_isEdgeLink (k := k) (v := v) htri hG hL
  obtain ⟨⟨f, n⟩, rfl⟩ := T.exists_side_eq i
  obtain ⟨K, hK⟩ := exists_shiftField B hD.flatLink
  obtain ⟨α, β, hi', hp, hn, himg⟩ := hN _
    (B.isPlus_shiftTangle hK.isShiftHeight.toIsLinkHeight)
    (B.isEmbeddedDiagram_shiftTangle (L := hD.flatLink) hD hK.isShiftHeight.toIsLinkHeight)
    (B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight)
  obtain ⟨c, hc⟩ := hn.exists_isNormalWithColour htri hG
  obtain ⟨z, hz⟩ := hpow D hD c ⟨hD, _, hK.isShiftHeight, α, hi', hp, hc⟩ 1 (.inl rfl)
  have hvec : (fun e => ((1 : ℤˣ) : ℤ) * T.gluing.edgeSum (fun l => (c l : ℤ)) e) =
      T.gluing.edgeVector (T.side f n) := funext fun e => by
    obtain ⟨a, rfl⟩ := T.gluing.exists_side_eq e
    rw [← (B.crossingCount_and_turnsTwice htri hG hi₀ hi hb hn himg).1, Units.val_one, one_mul,
      edgeSum_side hc.isCornerData a, hc.crossingCount_side a]
    rfl
  rw [hvec, ← hmk, hu L hL, unop_op, map_smul, basis_repr_monomial, Finsupp.smul_single,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at hz
  exact ⟨z, fun L hL => hz ▸ hu L hL⟩

end MarkedSurface.ShiftBoxes

end Canon

end
