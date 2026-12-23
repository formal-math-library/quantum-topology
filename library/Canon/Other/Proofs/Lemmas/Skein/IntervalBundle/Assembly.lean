import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BaseValue.Invariance
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BracketBasis
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product

/-!
# Skein modules of interval bundles are free on multicurves

An interval bundle over a surface with an oriented total space has the framed lifts of diagrams,
one for each multicurve, as a basis of its skein module, whatever lifts are chosen.
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace H' M]
  [IsManifold J ∞ M] {o : ManifoldOrientation J M} {p : M → F} {s : F → M} {R : Type*} [CommRing R]
  {A : Rˣ}

/-- The skein module of an interval bundle over a surface has the framed lifts of diagrams, one
for each multicurve, as a basis. -/
theorem IsIntervalBundleWithZeroSection.exists_basis (hF : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s) {c : Multicurve I F → FramedLink J M}
    (hc : ∀ q, ∃ D : SimpleDiagram I F,
      (Quot.mk _ D : Multicurve I F) = q ∧ D.IsFramedLift s (c q)) :
    ∃ b : Basis (Multicurve I F) R (SkeinModule o R A),
      ∀ q, b q = SkeinModule.mk o R A (c q) := by
  rcases isEmpty_or_nonempty F with hF' | ⟨⟨x⟩⟩
  · have : IsEmpty M := p.isEmpty
    have hD : ∀ D : SimpleDiagram I F, D.numComponents = 0 := fun D => by
      by_contra h
      exact hF'.elim (D.component ⟨0, Nat.pos_of_ne_zero h⟩ 0)
    have : Subsingleton (Multicurve I F) := ⟨fun a b => by
      obtain ⟨D, rfl⟩ := Quot.exists_rep a
      obtain ⟨D', rfl⟩ := Quot.exists_rep b
      refine Quot.sound ⟨fun i => (Fin.cast (hD D) i).elim0, fun i => (Fin.cast (hD D) i).elim0,
        fun u i => (Fin.cast (hD D) i).elim0, fun i => (Fin.cast (hD D) i).elim0, ?_⟩
      ext y
      exact hF'.elim y⟩
    let q₀ : Multicurve I F := Quot.mk _ (SimpleDiagram.empty I F)
    refine SkeinModule.exists_basis_of_linearMap hF hps hc
      (SkeinModule.lift (fun _ => Finsupp.single q₀ 1) (fun _ _ _ => rfl)
        (fun _ _ _ ⟨φ, _⟩ => isEmptyElim (φ 0)) (fun _ _ ⟨φ, _⟩ => isEmptyElim (φ 0))) fun q =>
      ⟨1, by rw [SkeinModule.lift_mk, Subsingleton.elim q q₀, Units.val_one]⟩
  · obtain ⟨w⟩ := nonempty_turnForms (by rw [hps.finrank_eq x, hF] : finrank ℝ E' = 3) o
    exact (FramedLink.isBracketBase_baseValue hps hF A w).exists_basis hF hps hc

end Canon
