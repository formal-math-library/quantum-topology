import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Spanning

/-!
# A criterion for the basis of multicurves

The framed lifts of diagrams span, so they form a basis as soon as a linear form on the skein
module takes each of them to a unit multiple of its own multicurve.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {s : F → M} {R : Type*} [CommRing R] {A : Rˣ}
  (hF : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
  {c : Multicurve I F → FramedLink J M}
  (hc : ∀ q, ∃ D : SimpleDiagram I F, (Quot.mk _ D : Multicurve I F) = q ∧ D.IsFramedLift s (c q))

include hF hps hc

/-- If a linear map into the free module on multicurves takes the framed lift of each multicurve
to a unit multiple of it, the framed lifts form a basis. -/
theorem exists_basis_of_linearMap (f : SkeinModule o R A →ₗ[R] Multicurve I F →₀ R)
    (hf : ∀ q, ∃ u : Rˣ, f (mk o R A (c q)) = Finsupp.single q (u : R)) :
    ∃ b : Basis (Multicurve I F) R (SkeinModule o R A), ∀ q, b q = mk o R A (c q) := by
  choose u hu using hf
  have hli : LinearIndependent R fun q => mk o R A (c q) := by
    refine LinearIndependent.of_comp f (?_ : LinearIndependent R (f ∘ fun q => mk o R A (c q)))
    have h : f ∘ (fun q => mk o R A (c q)) =
        u • fun q => Finsupp.single q (1 : R) := funext fun q => by
      simp [hu q, Units.smul_def]
    rw [h]
    exact (Finsupp.linearIndependent_single_one R (Multicurve I F)).units_smul u
  exact ⟨Basis.mk hli (span_framedLifts_eq_top hF hps hc).ge, Basis.mk_apply hli _⟩

end Canon.SkeinModule
