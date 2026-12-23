import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BaseValue.Invariance
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BracketBasis
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BracketEvaluation

/-!
# States without crossings in the skein module

In the skein module of an interval bundle two states over a disc that have no crossing there, the
same pairing of the rim and framings along the fibres differ by one loop value for each circle
over the disc: the bracket of the base value sees the classes faithfully.

## Main results

* `Canon.Skein.halfTurns_eq_zero_of_vertical`
* `Canon.FibreWindow.mk_eq_pow_smul_of_isState`
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace Skein

omit [IsManifold I ∞ F] in
/-- A link framed along the fibres makes no half turn. -/
lemma halfTurns_eq_zero_of_vertical (hp : IsLineFibred I J p) (w : TurnForms o)
    {L : FramedLink J M} (h : ∀ z ∈ L.support, differential J I p z.proj z.2 = 0) :
    halfTurns I w p L = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [framingTurn, angleChange_of_const (z := (1 : Circle)) fun t _ => ?_]
  · simp
  exact turnValue_eq_one hp (a := 0)
    ((h _ (mem_iUnion.2 ⟨i, t, rfl⟩)).trans (zero_smul ℝ _).symm)

end Skein

namespace FibreWindow

open Skein

variable [T2Space F] [T2Space M] [SecondCountableTopology M] {s : F → M} {R : Type*} [CommRing R]
  {A : Rˣ} {W : FibreWindow I o p} {r : ℝ} {L₀ S S₀ : FramedLink J M}

/-- Two simple states with the same pairing, framed along the fibres, differ in the skein module
by one loop value for each circle over the disc. -/
theorem mk_eq_pow_smul_of_isState (hE : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s) (hr : r ^ 2 < 1) (hc : W.IsCollared r L₀)
    (hS : W.IsState r L₀ S) (hS₀ : W.IsState r L₀ S₀) (hs : W.IsSimpleOverDisc S)
    (hs₀ : W.IsSimpleOverDisc S₀) (hpair : W.HasSamePairing S S₀) (h0 : W.discCircles S₀ = 0)
    (hv : ∀ z ∈ S.support, differential J I p z.proj z.2 = 0)
    (hv₀ : ∀ z ∈ S₀.support, differential J I p z.proj z.2 = 0) :
    SkeinModule.mk o R A S =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ W.discCircles S • SkeinModule.mk o R A S₀ := by
  obtain ⟨w⟩ := nonempty_turnForms
    (by rw [hps.finrank_eq (W.base 0), hE] : finrank ℝ E' = 3) o
  have hb := FramedLink.isBracketBase_baseValue hps hE A w
  obtain ⟨f, hinj, hf⟩ := hb.exists_injective_linearMap hE hps
  have h := (FramedLink.IsBracketBaseOn.isDiscEvaluation hb isOpen_univ hE hps hr hc
    (subset_univ _) (subset_univ _)).simple S S₀ hS hS₀ hs hs₀ hpair h0
  rw [halfTurns_eq_zero_of_vertical hps.isLineFibred w hv,
    halfTurns_eq_zero_of_vertical hps.isLineFibred w hv₀] at h
  refine hinj ?_
  rw [map_smul, hf _ hS.isRegularShadow, hf _ hS₀.isRegularShadow]
  simpa using h

end FibreWindow

end Canon
