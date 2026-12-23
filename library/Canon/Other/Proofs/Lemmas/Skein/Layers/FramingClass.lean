import Canon.Other.Proofs.Lemmas.Skein.Layers.CurveClass
import Canon.Other.Proofs.Lemmas.Skein.Layers.SlabHomotopy
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# Slab homotopies and skein classes

A homotopy of a piece of a link inside a slab of heights changes its skein class at most by a
power of `-A³`.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}

/-- The monotone slab lemma for skein classes: a piece along which the height is strictly monotone
may be replaced by one at the same heights with homotopic projection among the points free of the
rest of the link, at the cost of a power of `-A³`. -/
theorem mk_isFramingMultiple_of_pieceHomotopy (hE : finrank ℝ E = 2)
    {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (i : Fin L.numComponents)
    {a b a' b' : ℝ} (ha : a' < a) (hab : a ≤ b) (hb : b < b') (hlen : b' - a' < 1)
    (hslope : ∀ t ∈ Icc a' b', deriv (fun u => ((L.curve i u).2 : ℝ)) t ≠ 0)
    {W : Set F} (hW : IsOpen W)
    (hmargin : ∀ t ∈ Icc a' b', t ∉ Ioo a b → (L.curve i t).1 ∈ W)
    (havoid : ∀ t ∈ Ioo a' b', ∀ (j : Fin L.numComponents) (u : ℝ),
      (j = i → ∀ k : ℤ, u - k ∉ Ioo a' b') → (L.curve j u).2 = (L.curve i t).2 →
        (L.curve j u).1 ∉ W)
    (hheight : ∀ t, (L'.curve (e i) t).2 = (L.curve i t).2)
    (hsame : ∀ t ∈ Icc b (a + 1), L'.curve (e i) t = L.curve i t)
    (hother : ∀ j ≠ i, ∀ t, L'.curve (e j) t = L.curve j t) (G : ℝ × ℝ → F)
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc a b)) (hGW : ∀ p ∈ Icc 0 1 ×ˢ Icc a b, G p ∈ W)
    (hG0 : ∀ t ∈ Icc a b, G (0, t) = (L.curve i t).1)
    (hG1 : ∀ t ∈ Icc a b, G (1, t) = (L'.curve (e i) t).1)
    (hGa : ∀ s ∈ Icc (0 : ℝ) 1, G (s, a) = (L.curve i a).1)
    (hGb : ∀ s ∈ Icc (0 : ℝ) 1, G (s, b) = (L.curve i b).1) :
    IsFramingMultiple (thickeningOrientation o) R A (SkeinAlgebra.mk o R A L)
      (SkeinAlgebra.mk o R A L') :=
  Quotient.exact (s := framingSetoid (thickeningOrientation o) R A) <| invariant_eq_of_pieceHomotopy
    (f := fun L => Quotient.mk (framingSetoid (thickeningOrientation o) R A)
        (SkeinAlgebra.mk o R A L))
    (fun _ _ h => congrArg _ (SkeinAlgebra.mk_eq_of_isIsotopic o R A h))
    (fun L L' e h => Quotient.sound (s := framingSetoid (thickeningOrientation o) R A)
      (mk_isFramingMultiple_of_curve_eq (thickeningOrientation o) R
        (by rw [finrank_prod, hE, finrank_self]) L L' e h))
    hE e i ha hab hb hlen hslope hW hmargin havoid hheight hsame hother G hG hGW hG0 hG1 hGa hGb

end Canon.Skein
