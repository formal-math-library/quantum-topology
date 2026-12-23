import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.MemberClass

/-!
# Families of embedded curves keep the class up to a framing multiple

Along a family of embedded closed curves the class of any framed link on the curves of a member
only changes by powers of `-A³`.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ}
  (o : ManifoldOrientation I M) (R : Type*) [CommRing R] {A : Rˣ}

/-- Framed links on the two ends of a family of embedded curves have classes that differ by a
power of `-A³`. -/
theorem mk_isFramingMultiple_of_forall_isEmbeddedAt (hE : finrank ℝ E = 3)
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Function.Periodic (fun t => Φ i (s, t)) 1) {a b : ℝ}
    (hemb : ∀ s ∈ uIcc a b, ∀ i t, IsEmbeddedAt I Φ (i, s, t)) {L L' : FramedLink I M}
    (hL : IsMemberAt Φ a L) (hL' : IsMemberAt Φ b L') :
    IsFramingMultiple o R A (SkeinModule.mk o R A L) (SkeinModule.mk o R A L') := by
  let S : Setoid (SkeinModule o R A) := ⟨IsFramingMultiple o R A,
    fun _ => .of_eq rfl, fun h => h.symm, fun h h' => h.trans h'⟩
  exact Quotient.exact (invariant_eq_of_forall_isEmbeddedAt
    (f := fun L => Quotient.mk S (SkeinModule.mk o R A L))
    (fun _ _ h => congrArg _ (SkeinModule.mk_eq_mk_of_isIsotopic h))
    (fun L L' e h => Quotient.sound (mk_isFramingMultiple_of_curve_eq o R hE L L' e h))
    hE hΦ hper hemb hL hL')

end Canon.Skein
