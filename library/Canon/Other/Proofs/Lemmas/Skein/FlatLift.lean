import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Skein.CurveLift

/-!
# Flat lifts of isotopic curves

An isotopy of disjoint simple closed curves lifts to an isotopy of their flat lifts, and a flat
lift depends only on the set of points of the curves. So isotopic diagrams have isotopic lifts.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- A smooth family of disjoint simple closed curves gives a smooth family of flat lifts. -/
theorem isSmoothFamily_flatBand {n : ℕ} (Φ : Fin n → ℝ → SimpleClosedCurve I F)
    (hΦ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ i p.1 p.2)
    (hd : ∀ s, Pairwise fun i j => Disjoint (Φ i s).range (Φ j s).range) :
    FramedLink.IsSmoothFamily (I := I.prod 𝓘(ℝ)) (M := F × openUnitInterval)
      fun i (p : ℝ × ℝ) => (Φ i p.1).flatBand p.2 :=
  ⟨fun i => contMDiff_equivTangentBundleProd_symm.comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : F → Type _)).comp ((hΦ i).comp
      (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff))).prodMk contMDiff_const),
    fun s => isFramedLinkBand_flatBand (fun i => Φ i s) (hd s)⟩

omit [IsManifold I ∞ F] in
/-- The flat band of a curve meets the framed points over the points of the curve. -/
theorem SimpleClosedCurve.range_flatBand (γ : SimpleClosedCurve I F) :
    Set.range γ.flatBand = (fun x : F => (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm
      (⟨x, 0⟩, ⟨middleHeight, (1 : ℝ)⟩)) '' γ.range := by
  simp only [SimpleClosedCurve.range, ← Set.range_comp]
  rfl

variable [T2Space F]

/-- Isotopic simple diagrams have isotopic flat lifts. -/
theorem SimpleDiagram.IsIsotopic.flatLift {D D' : SimpleDiagram I F} (h : D.IsIsotopic D') :
    D.flatLift.IsIsotopic D'.flatLift := by
  obtain ⟨Φ, hΦ, hd, h0, h1⟩ := h
  have hf := isSmoothFamily_flatBand Φ hΦ hd
  refine .trans _ (hf.member 0) _ (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => ?_)
    (.trans _ (hf.member 1) _ hf.isIsotopic (FramedLink.isIsotopic_of_support_eq ?_))
  · show (Φ i 0).flatBand = (D.component i).flatBand
    funext t
    exact congrArg (fun x : F => (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm
      (⟨x, 0⟩, ⟨middleHeight, (1 : ℝ)⟩)) (congrFun (h0 i) t)
  · show (⋃ i, Set.range (Φ i 1).flatBand) = ⋃ i, Set.range (D'.component i).flatBand
    simp only [SimpleClosedCurve.range_flatBand, ← Set.image_iUnion, h1, SimpleDiagram.support]

/-- Simple closed curves with the same points have isotopic flat lifts. -/
theorem SimpleClosedCurve.flatLift_isIsotopic_of_range_eq {γ δ : SimpleClosedCurve I F}
    (h : γ.range = δ.range) : γ.flatLift.IsIsotopic δ.flatLift :=
  FramedLink.isIsotopic_of_support_eq <| by
    show (⋃ _ : Fin 1, Set.range γ.flatBand) = ⋃ _ : Fin 1, Set.range δ.flatBand
    simp only [range_flatBand, h]

/-- Isotopic simple closed curves have isotopic flat lifts. -/
theorem SimpleClosedCurve.IsIsotopic.flatLift {γ δ : SimpleClosedCurve I F} (h : γ.IsIsotopic δ) :
    γ.flatLift.IsIsotopic δ.flatLift := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := h
  have hf := isSmoothFamily_flatBand (fun _ : Fin 1 => Φ) (fun _ => hΦ)
    fun s i j hij => absurd (Subsingleton.elim i j) hij
  refine .trans _ (hf.member 0) _ (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => ?_)
    (.trans _ (hf.member 1) _ hf.isIsotopic (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq h1))
  show (Φ 0).flatBand = γ.flatBand
  funext t
  exact congrArg (fun x : F => (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm
    (⟨x, 0⟩, ⟨middleHeight, (1 : ℝ)⟩)) (congrFun h0 t)

end Canon
