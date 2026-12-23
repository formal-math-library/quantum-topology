import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Descent
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.RegularRest
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Linear maps out of the skein module of an interval bundle

A function of links with regular shadows gives a linear map out of the skein module as soon as it
does not change in window moves and under renumbering and reversal and satisfies the two skein
relations in windows over which the rest of the link consists of straight arms only.
-/

noncomputable section

open Set Bundle Module
open scoped Manifold ContDiff

namespace Canon.SkeinModule

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {s : F → M}
  {R : Type*} [CommRing R] {A : Rˣ} {V : Type*} [AddCommGroup V] [Module R V]

/-- Values on links with regular shadows that satisfy the relations in adapted windows are those
of a linear map out of the skein module. -/
theorem exists_linearMap_of_isRegularShadow (hE : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s) (g : FramedLink J M → V)
    (hmove : ∀ L L' : FramedLink J M, L.IsRegularShadow I p → L'.IsRegularShadow I p →
      FramedLink.IsWindowMove I o p L L' → g L = g L')
    (hperm : ∀ (L L' : FramedLink J M) (e : Fin L.numComponents ≃ Fin L'.numComponents)
      (r : Fin L.numComponents → Bool), L.IsRegularShadow I p →
      (∀ i t, L'.band (e i) (if r i then -t else t) = L.band i t) → g L = g L')
    (htriple : ∀ (W : FibreWindow I o p) (K : Set (TangentBundle J M))
      (L LA LB : FramedLink J M),
      (∀ q, W.space q ∈ TotalSpace.proj '' K ↔ q ∈ axesModel ∧ q ∉ modelBox) →
      AgreesWith W.space K crossingModel L → AgreesWith W.space K smoothingModelA LA →
      AgreesWith W.space K smoothingModelB LB → L.IsRegularShadow I p →
      LA.IsRegularShadow I p → LB.IsRegularShadow I p →
      g L = (A : R) • g LA + (↑A⁻¹ : R) • g LB)
    (hcircle : ∀ (W : FibreWindow I o p) (L L' : FramedLink J M),
      Disjoint L.image (range W.space) → AgreesWith W.space L.support unknotModel L' →
      L.IsRegularShadow I p → L'.IsRegularShadow I p →
      g L' = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • g L) :
    ∃ f : SkeinModule o R A →ₗ[R] V,
      ∀ L, L.IsRegularShadow I p → f (mk o R A L) = g L := by
  obtain ⟨c, hc⟩ := FramedLink.exists_linkClass_lift hE hps g hmove hperm
  have hiso : ∀ {L L' : FramedLink J M}, L.IsIsotopic L' →
      c (LinkClass.mk L) = c (LinkClass.mk L') := fun h => congrArg c (Quotient.sound h)
  refine ⟨lift (fun L => c (LinkClass.mk L)) (fun L L' h => hiso (.rel _ _ h))
    (fun L LA LB h => ?_) (fun L L' h => ?_), fun L hL => (lift_mk _ _ _ _ _).trans (hc L hL)⟩
  · obtain ⟨W, K, N, NA, NB, hK, i1, i2, i3, a1, a2, a3, r1, r2, r3⟩ :=
      FibreWindow.exists_regular_kauffmanTriple hE hps h
    rw [hiso i1, hiso i2, hiso i3, hc N r1, hc NA r2, hc NB r3]
    exact htriple W K N NA NB hK a1 a2 a3 r1 r2 r3
  · obtain ⟨W, N, N', hd, i1, i2, a, r1, r2⟩ :=
      FibreWindow.exists_regular_trivialCircle hE hps h
    rw [hiso i1, hiso i2, hc N r1, hc N' r2]
    exact hcircle W N N' hd a r1 r2

end Canon.SkeinModule

end
