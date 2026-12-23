import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.MemberClass
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.LiftIsotopy

/-!
# Skein classes and curves

The image of a link determines its skein class up to a power of `-A³`, and so does a family of
closed curves all of whose members are embedded.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

variable (o R A) in
/-- Classes up to powers of `-A³`. -/
def framingSetoid : Setoid (SkeinModule o R A) where
  r := IsFramingMultiple o R A
  iseqv := ⟨fun _ => .of_eq rfl, .symm, .trans⟩

variable [T2Space M]

/-- Links with the same points have classes differing by a power of `-A³`. -/
theorem mk_isFramingMultiple_of_image_eq (hE : finrank ℝ E = 3) {L L' : FramedLink I M}
    (h : L.image = L'.image) :
    IsFramingMultiple o R A (SkeinModule.mk o R A L) (SkeinModule.mk o R A L') := by
  obtain ⟨K, e, hK, hc⟩ := FramedLink.exists_isIsotopic_curve_eq h
  exact (mk_isFramingMultiple_of_curve_eq o R hE L K e hc).trans
    (.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic hK))

/-- The first and last members of a family of closed curves all of whose members are embedded
have classes that differ by a power of `-A³`. -/
theorem mk_isFramingMultiple_of_embedded (hE : finrank ℝ E = 3) {n : ℕ} {γ : Fin n → ℝ × ℝ → M}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (γ i)) (hper : ∀ i s, Periodic (fun t => γ i (s, t)) 1)
    {a b : ℝ} (hvel : ∀ s ∈ uIcc a b, ∀ i t, curveVelocity I (fun t => γ i (s, t)) t ≠ 0)
    (hinj : ∀ s ∈ uIcc a b, ∀ i j t u, γ i (s, t) = γ j (s, u) → i = j ∧ ∃ k : ℤ, u = t + k)
    {L L' : FramedLink I M} (e : Fin L.numComponents ≃ Fin n)
    (hL : ∀ i t, L.curve i t = γ (e i) (a, t)) (e' : Fin L'.numComponents ≃ Fin n)
    (hL' : ∀ i t, L'.curve i t = γ (e' i) (b, t)) :
    IsFramingMultiple o R A (SkeinModule.mk o R A L) (SkeinModule.mk o R A L') := by
  refine Quotient.exact (s := framingSetoid o R A) <| invariant_eq_of_forall_isEmbeddedAt
    (f := fun L => Quotient.mk (framingSetoid o R A) (SkeinModule.mk o R A L))
    (fun _ _ h => congrArg _ (SkeinModule.mk_eq_mk_of_isIsotopic h))
    (fun L L' e h => Quotient.sound (s := framingSetoid o R A)
        (mk_isFramingMultiple_of_curve_eq o R hE L L' e h))
    hE (Φ := fun i p => TotalSpace.mk' E (γ i p) 0) (fun i => ?_)
    (fun i s t => congrArg (fun x => TotalSpace.mk' E x 0) (hper i s t))
    (fun s hs i t => ⟨hvel s hs i t, fun j u h => hinj s hs i j t u h⟩) ⟨e, hL⟩ ⟨e', hL'⟩
  exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp (hγ i)

end Canon.Skein
