import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.PositiveNormal
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.MemberClass
import Canon.Other.Proofs.Lemmas.Skein.Slide.TurnValue

/-!
# Coloured components up to the twist of their colour

In an oriented three-manifold two framings of a component coloured `m` give threaded skeins that
differ by a power of `(-1)^m A^(m² + 2m)`, the exponent the same for all colours and parameters. So
a coloured knot keeps its skein up to such a power along a family of embedded closed curves.

## Main results

* `Canon.SkeinModule.exists_threadEach_update_eq`
* `Canon.SkeinModule.exists_threadEach_colour_eq_of_forall_isEmbeddedAt`
-/

noncomputable section

open Module Set Function Canon.Skein
open scoped Manifold ContDiff

namespace Canon.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The twist of the colour `m` at the parameter `A`. -/
def colourTwist {R : Type*} [CommRing R] (A : Rˣ) (m : ℤ) : Rˣ :=
  (-1) ^ m * A ^ (m * m + 2 * m)

variable (o : ManifoldOrientation I M)

/-- Two framings of one component differ by full turns. -/
theorem exists_threadEach_update_eq (hE : finrank ℝ E = 3) {n : ℕ}
    {b b' : Fin n → ℝ → TangentBundle I M} (hb : IsFramedLinkBand b) (h : IsFramedLinkBand b')
    (i : Fin n) {g : ℝ → TangentBundle I M} (heq : b' = update b i g)
    (hproj : ∀ t, (g t).proj = (b i t).proj) :
    ∃ k : ℤ, ∀ (R : Type) [CommRing R] (A : Rˣ) (P : Fin n → Polynomial R) (m : ℤ),
      P i = Polynomial.Chebyshev.S R m →
        threadEach o A (⟨n, b', h⟩ : FramedLink I M) P =
          ((colourTwist A m ^ k : Rˣ) : R) • threadEach o A (⟨n, b, hb⟩ : FramedLink I M) P := by
  classical
  subst heq
  let L : FramedLink I M := ⟨n, b, hb⟩
  obtain ⟨u, hus, hup, huproj, hpos⟩ := exists_positive_normal hE o
    (L.isFramedLinkBand.smooth i) (L.isFramedLinkBand.periodic i)
    (L.isFramedLinkBand.independent i)
  have hu : IsNormalField L i u := ⟨hus, hup, huproj, fun t => by
    obtain ⟨f, -, -, hf⟩ := hpos t
    refine (linearIndependent_triple_iff hE).1 (Decidable.by_contra fun hdep => hf.ne' ?_)
    exact f.map_linearDependent _ hdep⟩
  obtain ⟨k, θ, hθ, G, hG, hGp, hGproj, hGi, h0, h1⟩ := exists_rotated_family hE hu h hproj
  refine ⟨k, fun R _ A P m hP => ?_⟩
  have hfam : FramedLink.IsSmoothFamily fun j (p : ℝ × ℝ) =>
      update L.band i (fun t => G (p.1, t)) j p.2 := by
    refine ⟨fun j => ?_, fun s => ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simp only [update_self]; exact hG
      · simp only [update_of_ne hj]
        exact (L.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff
    exact isFramedLinkBand_update
      (hG.comp (f := fun t => (s, t)) (contDiff_const.prodMk contDiff_id).contMDiff) (hGp s)
      (hGproj s) (hGi s)
  rw [colourTwist, ← threadEach_rotatedLink hE hu hpos hθ P hP]
  refine Eq.trans (Eq.trans ?_ (hfam.threadEach_eq (o := o) (A := A) P 0 1)) ?_
  · refine threadEach_of_band_eq (K := hfam.member 0)
      (K' := (⟨_, _, h⟩ : FramedLink I M)) (Equiv.refl _) (fun _ => false)
      (fun (j : Fin L.numComponents) t => ?_) P
    show update L.band i g j t = update L.band i (fun t => G (0, t)) j t
    rw [funext h0]
  · refine (threadEach_of_band_eq (K := hfam.member 1) (K' := rotatedLink hu hθ)
      (Equiv.refl _) (fun _ => false) (fun (j : Fin L.numComponents) t => ?_) P).symm
    show update L.band i _ j t = update L.band i (fun t => G (1, t)) j t
    rw [funext h1]

/-- Framed knots on one closed curve, coloured `m`, differ by the twist of the colour. -/
theorem exists_threadEach_colour_eq_of_curve_eq (hE : finrank ℝ E = 3) (L L' : FramedLink I M)
    (hL : L.numComponents = 1) (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (h : ∀ i t, L'.curve (e i) t = L.curve i t) :
    ∃ k : ℤ, ∀ (R : Type) [CommRing R] (A : Rˣ) (m : ℤ),
      threadEach o A L (fun _ => Polynomial.Chebyshev.S R m) =
        ((colourTwist A m ^ k : Rˣ) : R) •
          threadEach o A L' fun _ => Polynomial.Chebyshev.S R m := by
  obtain ⟨n, b, hb⟩ := L
  obtain rfl : n = 1 := hL
  let c : Fin 1 → ℝ → TangentBundle I M := fun i t => L'.band (e i) t
  have hc : IsFramedLinkBand c :=
    ⟨fun i => L'.isFramedLinkBand.smooth _, fun i => L'.isFramedLinkBand.periodic _,
      fun i j s t hst => ⟨e.injective (L'.isFramedLinkBand.injective _ _ s t hst).1,
        (L'.isFramedLinkBand.injective _ _ s t hst).2⟩,
      fun i => L'.isFramedLinkBand.independent _⟩
  obtain ⟨k, hk⟩ := exists_threadEach_update_eq o hE hc hb 0
    (funext fun i => by rw [Subsingleton.elim i 0, update_self]) fun t => (h 0 t).symm
  refine ⟨k, fun R _ A m => (hk R A _ m rfl).trans (congrArg _ ?_)⟩
  exact (threadEach_of_band_eq (K := (⟨1, c, hc⟩ : FramedLink I M)) (K' := L') e (fun _ => false)
    (fun _ _ => rfl) fun _ => Polynomial.Chebyshev.S R m).symm

/-- **A coloured knot along a family of embedded curves**: framed knots on the ends differ by a
power of the twist of the colour, the same for all colours and parameters. -/
theorem exists_threadEach_colour_eq_of_forall_isEmbeddedAt (hE : finrank ℝ E = 3)
    {Φ : Fin 1 → ℝ × ℝ → TangentBundle I M} (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {a b : ℝ}
    (hemb : ∀ s ∈ uIcc a b, ∀ i t, IsEmbeddedAt I Φ (i, s, t)) {L L' : FramedLink I M}
    (hL : IsMemberAt Φ a L) (hL' : IsMemberAt Φ b L') :
    ∃ k : ℤ, ∀ (R : Type) [CommRing R] (A : Rˣ) (m : ℤ),
      threadEach o A L (fun _ => Polynomial.Chebyshev.S R m) =
        ((colourTwist A m ^ k : Rˣ) : R) •
          threadEach o A L' fun _ => Polynomial.Chebyshev.S R m := by
  let S : Setoid (FramedLink I M) :=
    { r := fun K K' => (K.numComponents = 1 ↔ K'.numComponents = 1) ∧
        (K.numComponents = 1 → ∃ k : ℤ, ∀ (R : Type) [CommRing R] (A : Rˣ) (m : ℤ),
          threadEach o A K (fun _ => Polynomial.Chebyshev.S R m) =
            ((colourTwist A m ^ k : Rˣ) : R) •
              threadEach o A K' fun _ => Polynomial.Chebyshev.S R m)
      iseqv :=
        { refl := fun K => ⟨Iff.rfl, fun _ => ⟨0, fun R _ A m => by
            rw [zpow_zero, Units.val_one, one_smul]⟩⟩
          symm := fun {K K'} h => ⟨h.1.symm, fun h1 => by
            obtain ⟨k, hk⟩ := h.2 (h.1.2 h1)
            exact ⟨-k, fun R _ A m => by
              rw [hk R A m, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
                Units.val_one, one_smul]⟩⟩
          trans := fun {K K' K''} h h' => ⟨h.1.trans h'.1, fun h1 => by
            obtain ⟨k, hk⟩ := h.2 h1
            obtain ⟨k', hk'⟩ := h'.2 (h.1.1 h1)
            exact ⟨k + k', fun R _ A m => by
              rw [hk R A m, hk' R A m, smul_smul, ← Units.val_mul, ← zpow_add]⟩⟩ } }
  refine (Quotient.exact (invariant_eq_of_forall_isEmbeddedAt (f := fun K => Quotient.mk S K)
    (fun K K' h => Quotient.sound ?_) (fun K K' e h => Quotient.sound ?_) hE hΦ hper hemb hL
      hL')).2 (by obtain ⟨e, -⟩ := hL; simpa using Fintype.card_congr e)
  · obtain ⟨e, -⟩ := exists_equiv_threadEach_of_isIsotopic (o := o) (R := ℤ) (A := 1) h
    have hn : K.numComponents = K'.numComponents := by simpa using Fintype.card_congr e
    exact ⟨by rw [hn], fun _ => ⟨0, fun R _ A m => by
      rw [zpow_zero, Units.val_one, one_smul, threadEach_eq_of_isIsotopic h]⟩⟩
  · have hn : K.numComponents = K'.numComponents := by simpa using Fintype.card_congr e
    exact ⟨by rw [hn], fun h1 => exists_threadEach_colour_eq_of_curve_eq o hE K K' h1 e h⟩

end Canon.SkeinModule

end
