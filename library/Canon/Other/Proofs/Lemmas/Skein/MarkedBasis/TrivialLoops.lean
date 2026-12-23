import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TrivialCircle
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.LoopRemoval
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Resolution
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.FlatLoop
import Canon.Other.Proofs.Skein.MarkedMulticurve

/-!
# Multicurves span the links with regular shadows

A loop of an embedded diagram that bounds a disc is a scalar in the skein algebra of the surface,
so it can be removed. Hence a positively ordered link of a marked surface with regular shadow is a
combination of multicurves.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A tangle that is one trivial loop without double points is a scalar in the skein algebra of
the surface. -/
lemma exists_smul_one_of_trivial_loopsLink (o : ManifoldOrientation (𝓡∂ 2) F) (R : Type*)
    [CommRing R] (A : Rˣ) {γ : StatedTangle F} (h0 : γ.numArcs = 0) (h1 : γ.numLoops = 1)
    (hd : γ.toTangle.IsEmbeddedDiagram) {k : Fin γ.numLoops}
    (hk : γ.toTangle.IsTrivialLoop k) :
    ∃ n : ℤ, SkeinAlgebra.mk o R A γ.toTangle.loopsLink =
      ((↑((-(A ^ 3)) ^ n) : R) * -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • 1 := by
  obtain ⟨c, L, i, hc, hn, hiso, hcurve⟩ := exists_middleLink h0 h1 hd k
  have hcd : c.BoundsDisc := by
    obtain ⟨f, hf, hrim⟩ := hk
    exact ⟨f, hf, hrim.trans (congrArg range (funext fun t => (hc t).symm))⟩
  obtain ⟨n, hn'⟩ := mk_boundsDisc_isFramingMultiple (o := thickeningOrientation o)
    (A := A) (L := L) (i := i) (isIntervalBundleWithZeroSection_prod (𝓡∂ 2) F)
    (by simp) (by simp)
    (fun j hj => absurd (Fin.ext (by omega)) hj) c hcd hcurve
  refine ⟨n, ?_⟩
  have he : (L.omitComponent i).IsIsotopic (FramedLink.emptyLink _ _) := by
    have hcard : (L.omitComponent i).numComponents = 0 :=
      show Fintype.card {j : Fin L.numComponents // j ≠ i} = 0 from
        Fintype.card_eq_zero_iff.2 ⟨fun j => j.2 (Fin.ext (by omega))⟩
    exact FramedLink.isIsotopic_of_band_eq (finCongr hcard) fun j => (Fin.cast hcard j).elim0
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A hiso]
  refine hn'.trans ?_
  rw [SkeinModule.mk_eq_mk_of_isIsotopic he, smul_smul]
  rfl

end Canon.Skein

namespace Canon.MarkedSurface

variable {S : MarkedSurface} (R : Type*) [CommRing R] (A : Rˣ)

/-- A tangle that is one trivial loop without double points is a scalar in the skein algebra of
the punctured surface. -/
lemma exists_smul_one_of_isTrivialLoop {γ : StatedTangle S.punctured} (h0 : γ.numArcs = 0)
    (h1 : γ.numLoops = 1) (hd : γ.toTangle.IsEmbeddedDiagram) {k : Fin γ.numLoops}
    (hk : γ.toTangle.IsTrivialLoop k) :
    ∃ n : ℤ, SkeinAlgebra.mk S.puncturedOrientation R A γ.toTangle.loopsLink =
      ((↑((-(A ^ 3)) ^ n) : R) * -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • 1 :=
  exists_smul_one_of_trivial_loopsLink _ R A h0 h1 hd hk

/-- The classes of the multicurves with given signed ends. -/
def flatClasses (E : Set ((S.punctured × ℝ) × ℤˣ)) : Set (S.MarkedSkeinAlgebra R A) :=
  {x | ∃ C : S.FlatMulticurve, C.link.statedEnds = E ∧
    x = MarkedSkeinAlgebra.mk R A C.link C.isLink}

/-- A trivial loop of a crossingless link is removed at the cost of a scalar. -/
theorem exists_trivialLoopRemoval {α : StatedTangle S.punctured} (hα : S.IsLink α)
    (hd : α.toTangle.IsEmbeddedDiagram) {i : Fin α.numLoops} (hi : α.toTangle.IsTrivialLoop i) :
    ∃ (c : R) (β : StatedTangle S.punctured) (hβ : S.IsLink β), β.toTangle.IsEmbeddedDiagram ∧
      β.numLoops < α.numLoops ∧ β.statedEnds = α.statedEnds ∧ β.image ⊆ α.image ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj ∈ β.image) ∧
        MarkedSkeinAlgebra.mk R A α hα = c • MarkedSkeinAlgebra.mk R A β hβ := by
  obtain ⟨f, hf, hrim⟩ := hi
  obtain ⟨γ₀, -, k₀, h0, h1, hd₀, hk₀, -⟩ := exists_loopSplit hd i
  obtain ⟨n, hn₀⟩ := exists_smul_one_of_isTrivialLoop R A h0 h1 hd₀ (k := k₀)
    ⟨f, hf, by rw [hk₀]; exact hrim⟩
  refine ⟨_, exists_loopRemoval hα hd i
    ((↑((-(A ^ 3)) ^ n) : R) * -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) fun γ k hγ0 hγ1 hγd hk => ?_⟩
  have hsupp : γ.support = γ₀.support := by
    have key : ∀ (δ : StatedTangle S.punctured) (q : Fin δ.numLoops), δ.numArcs = 0 →
        δ.numLoops = 1 → δ.support = range (δ.loop q) := fun δ q e0 e1 => by
      refine subset_antisymm ?_ fun z hz => .inl (mem_iUnion.2 ⟨q, hz⟩)
      rintro z (hz | hz)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
        rwa [show j = q from Fin.ext (by omega)] at hj
      · obtain ⟨j, -⟩ := mem_iUnion.1 hz
        exact (Fin.cast e0 j).elim0
    rw [key γ k hγ0 hγ1, key γ₀ k₀ h0 h1, hk, hk₀]
  have hiso : γ.IsIsotopic γ₀ :=
    StatedTangle.isIsotopic_of_support_eq hsupp fun p => (Fin.cast hγ0 p.1).elim0
  exact (SkeinAlgebra.mk_eq_of_isIsotopic _ R A hiso.isIsotopic_loopsLink).trans hn₀

/-- A positively ordered crossingless link is a multiple of a multicurve with its ends. -/
theorem mk_mem_span_flatClasses_of_isEmbeddedDiagram {α : StatedTangle S.punctured}
    (hα : S.IsLink α) (hd : α.toTangle.IsEmbeddedDiagram)
    (hp : α.toTangle.IsPositivelyOrdered) :
    MarkedSkeinAlgebra.mk R A α hα ∈ Submodule.span R (flatClasses R A α.statedEnds) := by
  induction hn : α.numLoops using Nat.strong_induction_on generalizing α with
  | _ m ih =>
  by_cases ht : ∀ i, ¬α.toTangle.IsTrivialLoop i
  · exact Submodule.subset_span ⟨⟨α, hα, hd, ht, hp⟩, rfl, rfl⟩
  push Not at ht
  obtain ⟨i, hi⟩ := ht
  obtain ⟨c, β, hβ, hβd, hlt, hends, -, -, hval⟩ := exists_trivialLoopRemoval R A hα hd hi
  rw [hval, ← hends]
  exact Submodule.smul_mem _ _
    (ih _ (hn ▸ hlt) hβ hβd (isPositivelyOrdered_of_statedEnds_eq hp hends) rfl)

/-- A positively ordered link with regular shadow is a combination of multicurves with its ends. -/
theorem mk_mem_span_flatClasses {α : StatedTangle S.punctured} (hα : α.toTangle.IsRegular)
    (h : S.IsLink α) (hp : α.toTangle.IsPositivelyOrdered) :
    MarkedSkeinAlgebra.mk R A α h ∈ Submodule.span R (flatClasses R A α.statedEnds) := by
  refine Submodule.span_le.2 ?_ (mk_mem_span_diagramClasses R A hα h)
  rintro _ ⟨β, hβ, hβd, hE, rfl⟩
  rw [SetLike.mem_coe, ← hE]
  exact mk_mem_span_flatClasses_of_isEmbeddedDiagram R A hβ hβd
    (isPositivelyOrdered_of_statedEnds_eq hp hE)

end Canon.MarkedSurface

end
