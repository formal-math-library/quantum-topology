import Canon.Other.Proofs.Lemmas.Skein.Diagram.FramedLiftExistence
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.LiftIsotopy

/-!
# The choice of framings in an interval bundle does not matter

Framed lifts of diagrams in one isotopy class have skein classes that differ by powers of `-A³`.
So if one choice of a framed lift for each multicurve gives a basis, every choice does.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
  {o : ManifoldOrientation J M} {R : Type*} [CommRing R] {A : Rˣ} {p : M → F} {s : F → M}

/-- Framed lifts of two diagrams with one multicurve differ by a power of `-A³`. -/
theorem isFramingMultiple_of_isFramedLift (hF : finrank ℝ E = 2)
    (hp : IsIntervalBundleWithZeroSection I J p s) {D D' : SimpleDiagram I F}
    (h : (Quot.mk _ D : Multicurve I F) = Quot.mk _ D') {L L' : FramedLink J M}
    (hL : D.IsFramedLift s L) (hL' : D'.IsFramedLift s L') :
    IsFramingMultiple o R A (SkeinModule.mk o R A L) (SkeinModule.mk o R A L') := by
  rcases isEmpty_or_nonempty F with hF' | ⟨⟨x⟩⟩
  · obtain ⟨-, e, -⟩ := hL
    obtain ⟨-, e', -⟩ := hL'
    have h0 : ∀ {D : SimpleDiagram I F}, IsEmpty (Fin D.numComponents) :=
      fun {D} => ⟨fun i => hF'.elim (D.component i 0)⟩
    have := (h0 (D := D)); have := (h0 (D := D'))
    have : IsEmpty (Fin L.numComponents) := e.symm.isEmpty
    have : IsEmpty (Fin L'.numComponents) := e'.symm.isEmpty
    exact IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_band_eq (Equiv.equivOfIsEmpty _ _) isEmptyElim))
  have hE : finrank ℝ E' = 3 := by rw [hp.finrank_eq x, hF]
  let st : Setoid (SkeinModule o R A) :=
    ⟨IsFramingMultiple o R A, fun _ => IsFramingMultiple.of_eq rfl, .symm, .trans⟩
  suffices key : ∀ D D' : SimpleDiagram I F, Relation.EqvGen SimpleDiagram.IsIsotopic D D' →
      ∀ L L' : FramedLink J M, D.IsFramedLift s L → D'.IsFramedLift s L' →
        Quotient.mk st (SkeinModule.mk o R A L) = Quotient.mk st (SkeinModule.mk o R A L') from
    Quotient.exact (key D D' (Quot.eqvGen_exact h) L L' hL hL')
  intro D D' h
  induction h with
  | rel D D' h =>
    exact fun L L' hL hL' => h.invariant_lift_eq
      (f := fun L => Quotient.mk st (SkeinModule.mk o R A L))
      (fun _ _ h => congrArg _ (SkeinModule.mk_eq_mk_of_isIsotopic h))
      (fun L L' e h => Quotient.sound (mk_isFramingMultiple_of_curve_eq o R hE L L' e h)) hE hL hL'
  | refl D =>
    intro L L' hL hL'
    obtain ⟨-, e, he⟩ := hL
    obtain ⟨-, e', he'⟩ := hL'
    refine Quotient.sound
      (mk_isFramingMultiple_of_curve_eq o R hE L L' (e.symm.trans e') fun i t => ?_)
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, he, he']
  | symm D D' _ ih => exact fun L L' hL hL' => (ih L' L hL' hL).symm
  | trans D D' D'' _ _ ih ih' =>
    intro L L'' hL hL''
    obtain ⟨L', hL'⟩ := D'.exists_isFramedLift hF hp
    exact (ih L L' hL hL').trans (ih' L' L'' hL' hL'')

/-- If one choice of framed lifts gives a basis, every choice does. -/
theorem exists_basis_of_exists_basis (hF : finrank ℝ E = 2)
    (hp : IsIntervalBundleWithZeroSection I J p s) {c₀ c : Multicurve I F → FramedLink J M}
    (h₀ : ∀ q, ∃ D : SimpleDiagram I F, (Quot.mk _ D : Multicurve I F) = q ∧
      D.IsFramedLift s (c₀ q))
    (h : ∀ q, ∃ D : SimpleDiagram I F, (Quot.mk _ D : Multicurve I F) = q ∧
      D.IsFramedLift s (c q))
    (hb : ∃ b : Basis (Multicurve I F) R (SkeinModule o R A),
      ∀ q, b q = SkeinModule.mk o R A (c₀ q)) :
    ∃ b : Basis (Multicurve I F) R (SkeinModule o R A),
      ∀ q, b q = SkeinModule.mk o R A (c q) := by
  obtain ⟨b, hb⟩ := hb
  have hmul : ∀ q, IsFramingMultiple o R A (SkeinModule.mk o R A (c q))
      (SkeinModule.mk o R A (c₀ q)) := fun q => by
    obtain ⟨D, hD, hL⟩ := h q
    obtain ⟨D₀, hD₀, hL₀⟩ := h₀ q
    exact isFramingMultiple_of_isFramedLift hF hp (hD.trans hD₀.symm) hL hL₀
  choose k hk using hmul
  refine ⟨b.unitsSMul fun q => (-(A ^ 3)) ^ k q, fun q => ?_⟩
  rw [Basis.unitsSMul_apply, hk q, hb q]
  rfl

end Canon.Skein
