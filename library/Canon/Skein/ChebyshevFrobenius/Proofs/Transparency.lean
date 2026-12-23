/-
Transparency up to sign of links threaded by Chebyshev polynomials: proof.
-/
import Canon.Skein.ChebyshevFrobenius.Statements
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.ThreadUnion
import Canon.Lemmas.Skein.Transparency.ChebyshevSigned
import Canon.Lemmas.Skein.Transparency.LinkIsotopy

/-!
# Transparency of links threaded by `T_N`: proof

An isotopy of a knot, or of a framed link, through a threaded link is cut into events, at each of
which one strand passes once through one threaded component; such an event is a crossing change,
which multiplies the element by `ξ ^ (2 N)`.

## Main results

* `Skein.threadUnion_chebyshev_signTransparent_proved`
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein

/-- Transparency up to sign of links threaded by `T_N`; proved.

Route: the page derives Corollary 2.7 from Corollary 2.6 (and, for `μ = 1`, Corollary 2.3), that
is from the skew commutation of `T_N(z)` with an arc in the marked annulus, Proposition 2.2.
Departures: the commutation is used in the once-punctured torus instead,
`Skein.Punctured.chebyshev_slopeClass_mul_comm`, extended from the order `d` of `ξ ^ 4` to its
multiples `N = d k` by `T_N = T_k ∘ T_d`, and carried to a crossing in a manifold by
`Skein.KCF.thread_update_eq_smul_of_isCrossingChange`; the reduction of an isotopy to single
passages, which the page leaves to the reader, is `Skein.IsEvent.exists_pos_germThread_chebyshev`
with `Skein.Transparency.threadFamily_chebyshev_append_snoc` for a transverse knot and, after a
perturbation to general position, `Skein.threadFamily_chebyshev_append_eq_of_linkIsotopy` for a
link; the map exists by `Skein.KCF.exists_isChebyshevFrobenius` and its image is spanned by the
images of links by `Skein.SkeinModule.span_range_mk`. -/
theorem threadUnion_chebyshev_signTransparent_proved {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (ξ : ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : ((ξ : ℂ) ^ 4) ^ N = 1) :
    ((ξ : ℂ) ^ (2 * N) = 1 ∨ (ξ : ℂ) ^ (2 * N) = -1) ∧
    (∀ {m n : ℕ} (b : Fin m → ℝ × ℝ → M) (c : Fin n → ℝ × ℝ → M) (F : ℝ → ℝ × ℝ → M),
      AreDisjointFramedLinks I b (Fin.snoc c (F 1)) →
      AreDisjointFramedLinks I b (Fin.snoc c (F 2)) →
      IsFramedLinkIsotopy I (fun t (_ : Fin 1) => F t) →
      isotopyIntersectionSet F c = ∅ →
      (∀ i, Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => F p.2 (p.1, 0))
        (fun y : ℝ => b i (y, 0)) (Set.univ ×ˢ Set.Icc 1 2)) →
      ∃ d : ZMod 2, IsTransverseIntersectionParity I F b d ∧
        threadUnion o ξ (Chebyshev.C ℂ N) b (Fin.snoc c (F 1)) =
          ((ξ : ℂ) ^ (2 * N)) ^ d.val •
            threadUnion o ξ (Chebyshev.C ℂ N) b (Fin.snoc c (F 2))) ∧
    ((ξ : ℂ) ^ (2 * N) = 1 → ∀ {n : ℕ} (G : ℝ → Fin n → ℝ × ℝ → M),
      IsFramedLinkIsotopy I G →
      (∀ {m : ℕ} (b : Fin m → ℝ × ℝ → M),
        AreDisjointFramedLinks I b (G 1) → AreDisjointFramedLinks I b (G 2) →
        threadUnion o ξ (Chebyshev.C ℂ N) b (G 1) =
          threadUnion o ξ (Chebyshev.C ℂ N) b (G 2)) ∧
      ∀ {k : ℕ} (a : Fin k → ℂ) (m : Fin k → ℕ) (b : ∀ i, Fin (m i) → ℝ × ℝ → M),
        (∀ i, AreDisjointFramedLinks I (b i) (G 1)) →
        (∀ i, AreDisjointFramedLinks I (b i) (G 2)) →
        ∑ i, a i • threadUnion o ξ (Chebyshev.C ℂ N) (b i) (G 1) =
          ∑ i, a i • threadUnion o ξ (Chebyshev.C ℂ N) (b i) (G 2)) ∧
    (IsPrimitiveRoot ((ξ : ℂ) ^ 4) N →
      (∃ Ch : SkeinModule o ℂ (ξ ^ N ^ 2) →ₗ[ℂ] SkeinModule o ℂ ξ, IsChebyshevFrobenius N Ch) ∧
      ∀ Ch : SkeinModule o ℂ (ξ ^ N ^ 2) →ₗ[ℂ] SkeinModule o ℂ ξ, IsChebyshevFrobenius N Ch →
        LinearMap.range Ch = Submodule.span ℂ
          {x | ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → M),
            AreDisjointFramedLinks I b (Fin.elim0 : Fin 0 → ℝ × ℝ → M) ∧
              x = thread o ξ (Chebyshev.C ℂ N) b}) := by
  refine ⟨mul_self_eq_one_iff.1 (Transparency.pow_two_mul_mul_self hξ),
    fun {m n} b c F h₁ h₂ hF havoid htr => ?_, fun hμ {n} G hG => ?_,
    fun hprim => ⟨KCF.exists_isChebyshevFrobenius hE o ξ hN hprim, fun Ch hCh => ?_⟩⟩
  · have hband : ∀ t ∈ Icc (1 : ℝ) 2, IsBandFamily I fun _ : Fin 1 => F t := hF.2.1
    suffices havoid' : ∀ x, ∀ t ∈ Icc (1 : ℝ) 2, ∀ i y, F t (x, 0) ≠ c i (y, 0) by
      obtain ⟨hfin, heq⟩ := Transparency.threadFamily_chebyshev_append_snoc hE o ξ hN hξ (hF.1 0)
        hband (h₁.1.append h₁.2.1 h₁.2.2) (h₂.1.append h₂.2.1 h₂.2.2) havoid' htr
      exact ⟨_, ⟨htr, hfin, rfl⟩, by simp only [threadUnion_eq_threadFamily]; exact heq⟩
    intro x t ht i y he
    have hper : Function.Periodic (fun s => F t (s, 0)) 1 := fun s => (hband t ht).2.1 0 s 0
    refine eq_empty_iff_forall_notMem.1 havoid (Int.fract x, t)
      ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, ht, i, y, ?_⟩
    have e := hper.int_mul ⌊x⌋ (Int.fract x)
    rw [mul_one, Int.fract_add_floor] at e
    exact e.symm.trans he
  · have key : ∀ {m : ℕ} (b : Fin m → ℝ × ℝ → M),
        AreDisjointFramedLinks I b (G 1) → AreDisjointFramedLinks I b (G 2) →
        threadUnion o ξ (Chebyshev.C ℂ N) b (G 1) =
          threadUnion o ξ (Chebyshev.C ℂ N) b (G 2) := fun b h₁ h₂ => by
      simpa only [threadUnion_eq_threadFamily] using
      threadFamily_chebyshev_append_eq_of_linkIsotopy hE o ξ hN hξ hμ hG.1 hG.2.1 h₁.1
        (h₁.1.append h₁.2.1 h₁.2.2) (h₂.1.append h₂.2.1 h₂.2.2)
    exact ⟨key, fun {k} a m b h₁ h₂ => Finset.sum_congr rfl fun i _ => by
      rw [key (b i) (h₁ i) (h₂ i)]⟩
  · rw [LinearMap.range_eq_map, ← SkeinModule.span_range_mk o ℂ (ξ ^ N ^ 2), Submodule.map_span,
      ← Set.range_comp]
    refine congrArg (Submodule.span ℂ) (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨L, rfl⟩
      obtain ⟨n, b, hb, hL⟩ := L.exists_bands
      refine ⟨n, b, ⟨hb, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0⟩, Set.disjoint_left.2 fun x _ ⟨i, _⟩ => i.elim0⟩, hCh n b L hb hL⟩
    · rintro ⟨n, b, hb, rfl⟩
      exact ⟨⟨bandSet b, ⟨n, b, hb.1, rfl⟩⟩, hCh n b _ hb.1 rfl⟩

end Skein
