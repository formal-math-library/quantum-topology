import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Canon.Other.Proofs.Lemmas.Knot.FramingClassification
import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FirstBetti
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.BandSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.KirbyInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SplitUnion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TauThreeUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.QuantumInvariant.Broda

/-!
# Broda's number of a link which presents what a zero-framed unlink presents

A diagram without crossings draws the unlink framed zero, so its number under the formula of
Reshetikhin and Turaev is `D ^ n / D` for `n` circles. If surgery on a framed link gives what
surgery on such an unlink gives, then both have the nullity `n`, and Broda's number of the link is
the power of `p⁺/D` by the signature of its linking matrix.

## Main results

* `Canon.Modular.linkValue_of_toLink_eq_unlink`
* `Canon.brodaFormula_eq_zpow_signature`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

open SlicedTangle

universe w v u

/-- A diagram without crossings is a diagram of circles. -/
theorem LinkDiagram.isIso_circles_of_numCrossings_eq_zero (D : LinkDiagram)
    (h : D.numCrossings = 0) : D.IsIso (LinkDiagram.circles D.numFreeCircles) :=
  ⟨rfl, finCongr h, fun c => (finCongr h c).elim0, fun x => (finCongr h x.1).elim0⟩

namespace SpatialFramedLink

/-- An unlink framed zero is drawn by circles without crossings. -/
theorem representsFramed_circles_of_toLink_eq_unlink {U : SpatialFramedLink}
    (h : U.toLink = Link.unlink U.numComponents) (h0 : ∀ i, U.framingNumber i = 0) :
    (LinkDiagram.circles U.numComponents).RepresentsFramed U := by
  set n := U.numComponents
  have hP := KnotExample.circles_isProjectionOf_unlink n
  refine ⟨Link.unlink n, hP,
    (isIsotopic_blackboard_of_framingNumber_eq hP.1.immersed (h ▸ Link.isIsotopic_refl _)
      (fun i => ⟨0, fun s hs => ?_⟩) fun i j => ?_).symm⟩
  · have h₁ := congrArg Prod.fst hs
    have h₂ := congrArg Prod.snd hs
    simp [Link.shadow, Link.unlink, Link.unitCircleAt] at h₁ h₂
    exact exists_int_of_cos_sin (by simpa using h₁.symm) (by simpa using h₂.symm)
  · obtain ⟨comp, -, hf⟩ := hP.exists_framingNumber_blackboard
    rw [h0, hf j]
    exact (Finset.sum_eq_zero fun c _ => c.elim0).symm

/-- The linking matrix of a link drawn without crossings vanishes. -/
theorem linkingMatrix_eq_zero_of_numCrossings_eq_zero {U : SpatialFramedLink} {D : LinkDiagram}
    (hD : D.RepresentsFramed U) (h : D.numCrossings = 0) : U.linkingMatrix = 0 := by
  obtain ⟨κ, hκ⟩ := hD.exists_componentEquiv
  ext i j
  obtain ⟨x, rfl⟩ := κ.surjective i
  obtain ⟨y, rfl⟩ := κ.surjective j
  have h2 : D.doubledLinkingMatrix x y = 0 := by
    have : IsEmpty (Fin D.numCrossings) := by rw [h]; infer_instance
    simp [LinkDiagram.doubledLinkingMatrix]
  have := hκ x y
  rw [h2] at this
  simpa using this.symm

/-- The nullity of the linking matrix is what the two indices of inertia leave. -/
theorem linkingNullity_eq (L : SpatialFramedLink) :
    (L.linkingNullity : ℤ) = L.numComponents - L.sigmaPos - L.sigmaNeg := by
  have h := IntegralForm.sigPos_add_sigPos_neg_eq_rank L.isSymm_linkingMatrix
  have hQ : (L.linkingMatrix.map (Int.cast : ℤ → ℚ)).rank = L.linkingMatrix.rank :=
    rank_map_intCast L.linkingMatrix
  have hle := Matrix.rank_le_card_width (L.linkingMatrix.map (Int.cast : ℤ → ℚ))
  rw [Fintype.card_fin] at hle
  rw [linkingNullity, hQ] at *
  simp only [sigmaPos, sigmaNeg, sigNeg] at *
  omega

end SpatialFramedLink

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]

namespace Modular

/-- Some labelled diagram draws `n` circles, and every link that it draws has the number
`D ^ n / D`. -/
theorem exists_circlesTangle {D : k} (hD : D ^ 2 = sphericalDim k C) (hD0 : D ≠ 0) (n : ℕ) :
    ∃ (d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []), d.IsComponentLabelled ∧
      d.linkDiagram.numCrossings = 0 ∧ d.linkDiagram.numFreeCircles = n ∧
      ∀ L : SpatialFramedLink, d.linkDiagram.RepresentsFramed L →
        linkValue k C D L = D ^ n * D⁻¹ := by
  have hp := gaussSumInv_ne_zero (IsModularCategory.isUnit_sMatrix (k := k) (C := C))
  induction n with
  | zero =>
    refine ⟨⟨[], rfl⟩, by unfold IsComponentLabelled; decide +kernel, by decide +kernel,
      by decide +kernel, fun L hL => ?_⟩
    have h0 : L.numComponents = 0 := hL.represents.numComponents_eq.symm.trans (by decide +kernel)
    rw [linkValue_of_numComponents_eq_zero D h0, pow_zero, one_mul]
  | succ n ih =>
    obtain ⟨d, hd, hc, hf, hv⟩ := ih
    have he : (circleDiagram (0 : Fin 1)).IsComponentLabelled := by
      unfold IsComponentLabelled; decide +kernel
    have hrep : (circleDiagram (0 : Fin 1)).linkDiagram.RepresentsFramed
        CircleFraming.flatUnknot :=
      BottomTangleExamples.circles_one_representsFramed.of_isIso ⟨by decide +kernel,
        finCongr (by decide +kernel), by decide +kernel, by decide +kernel⟩
    obtain ⟨hfree, e, -⟩ := linkDiagram_stackLabelled_isIso d (circleDiagram (0 : Fin 1))
    refine ⟨d.stackLabelled (circleDiagram 0), hd.stack he, ?_, ?_, fun L hL => ?_⟩
    · refine (Fin.equiv_iff_eq.1 ⟨e⟩).trans ?_
      show d.linkDiagram.numCrossings + _ = 0
      rw [hc]
      decide +kernel
    · refine hfree.trans ?_
      show d.linkDiagram.numFreeCircles + _ = n + 1
      rw [hf]
      congr 1
    · have hA : d.linkDiagram.RepresentsFramed ((Link.unlink n).blackboard
          (KnotExample.circles_isProjectionOf_unlink n).1.immersed) := by
        have := d.linkDiagram.isIso_circles_of_numCrossings_eq_zero hc
        rw [hf] at this
        exact LinkDiagram.RepresentsFramed.of_isIso
          ⟨_, KnotExample.circles_isProjectionOf_unlink n, SpatialFramedLink.isIsotopic_refl _⟩
          this.symm
      obtain ⟨L', hL'⟩ := SpatialFramedLink.exists_isSplitUnion ((Link.unlink n).blackboard
        (KnotExample.circles_isProjectionOf_unlink n).1.immersed) CircleFraming.flatUnknot
      have hrep' := LinkDiagram.RepresentsFramed.of_isIso
        (hL'.representsFramed_disjointUnion hA hrep)
        (linkDiagram_stackLabelled_isIso d (circleDiagram (0 : Fin 1))).symm
      have hsame : linkValue k C D L = linkValue k C D L' := by
        rw [linkValue_eq D (hd.stack he) hL, linkValue_eq D (hd.stack he) hrep',
          reshetikhinTuraevFormula, reshetikhinTuraevFormula]
        simp only [SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg,
          ← hL.indices_eq_inertia.1, ← hL.indices_eq_inertia.2, ← hrep'.indices_eq_inertia.1,
          ← hrep'.indices_eq_inertia.2]
      rw [hsame, linkValue_splitUnion_flatUnknot D hD hD0 hp hL', hv _ hA, pow_succ]
      ring

/-- The number of an unlink of `n` components framed zero is `D ^ n / D`. -/
theorem linkValue_of_toLink_eq_unlink {D : k} (hD : D ^ 2 = sphericalDim k C) (hD0 : D ≠ 0)
    {U : SpatialFramedLink} (h : U.toLink = Link.unlink U.numComponents)
    (h0 : ∀ i, U.framingNumber i = 0) :
    linkValue k C D U = D ^ U.numComponents * D⁻¹ := by
  obtain ⟨d, -, hc, hf, hv⟩ := exists_circlesTangle (k := k) (C := C) hD hD0 U.numComponents
  have hiso := d.linkDiagram.isIso_circles_of_numCrossings_eq_zero hc
  rw [hf] at hiso
  exact hv U ((SpatialFramedLink.representsFramed_circles_of_toLink_eq_unlink h h0).of_isIso
    hiso.symm)

end Modular

/-- If surgery on a framed link gives what surgery on a zero-framed unlink gives, then Broda's
number of the link is the power of the central charge `p⁺/D` by the signature of its linking
matrix. -/
theorem brodaFormula_eq_zpow_signature {D : k} (hD : D ^ 2 = sphericalDim k C)
    {F U : SpatialFramedLink} {N : ClosedOrientedManifold 3}
    (hU : U.toLink = Link.unlink U.numComponents) (hU0 : ∀ i, U.framingNumber i = 0)
    (hFN : F.IsSurgeryPresentation N.orientation) (hUN : U.IsSurgeryPresentation N.orientation)
    {m : ℕ} {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []} (hd : d.IsComponentLabelled)
    (hrep : d.linkDiagram.RepresentsFramed F) :
    brodaFormula k C D F d hd = (gaussSum k C / D) ^ ((F.sigmaPos : ℤ) - F.sigmaNeg) := by
  have hS := IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  have hpm := (gaussSum_mul_gaussSumInv hS).trans hD.symm
  have hp := gaussSum_ne_zero hS
  have hpi := gaussSumInv_ne_zero hS
  have hD0 : D ≠ 0 := fun h0 => mul_ne_zero hp hpi (by rw [hpm, h0, zero_pow two_ne_zero])
  have hm : F.numComponents = m := hrep.represents.numComponents_eq.symm.trans hd.1
  -- both links have one nullity, that of the unlink being all its components
  have hM : U.linkingMatrix = 0 := SpatialFramedLink.linkingMatrix_eq_zero_of_numCrossings_eq_zero
    (SpatialFramedLink.representsFramed_circles_of_toLink_eq_unlink hU hU0) rfl
  have hnull : (F.linkingNullity : ℤ) = U.numComponents := by
    have h1 := ClosedOrientedManifold.IsPresentedBy.nullity_eq (M := N)
      ⟨N, hFN, AreOrientedHomeomorphic.refl _⟩ ⟨N, hUN, AreOrientedHomeomorphic.refl _⟩
    have h2 := SpatialFramedLink.linkingNullity_eq U
    have h3 : U.linkingNullity = U.numComponents := by
      simp [SpatialFramedLink.linkingNullity, hM]
    rw [SpatialFramedLink.linkingNullity_eq]
    simp only [SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg] at h2 ⊢
    omega
  have h := Modular.linkValue_eq_of_isKirbyEquivalent_of_slide hD
    (fun _ _ => Modular.linkValue_eq_of_isBandSlide D)
    ((hFN.areOrientedHomeomorphic_iff_isKirbyEquivalent hUN).1 (AreOrientedHomeomorphic.refl _))
  rw [Modular.linkValue_eq D hd hrep, Modular.linkValue_of_toLink_eq_unlink hD hD0 hU hU0,
    reshetikhinTuraevFormula] at h
  have hxy : gaussSumInv k C / D = (gaussSum k C / D)⁻¹ := by
    rw [inv_div, div_eq_div_iff hD0 hp, mul_comm, hpm, sq]
  rw [hxy, inv_zpow, mul_assoc, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hD0),
    inv_mul_eq_iff_eq_mul₀ (zpow_ne_zero _ (div_ne_zero hp hD0))] at h
  rw [brodaFormula, h, hnull, ← hD, zpow_sub₀ hD0, zpow_neg, zpow_natCast, zpow_natCast,
    zpow_natCast, pow_succ]
  field_simp
  ring

end Canon

end
