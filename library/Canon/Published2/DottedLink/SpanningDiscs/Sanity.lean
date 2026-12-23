/-
Tests for spanning discs of links.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.HandleCalculus.KirbyDiagram.GreatDisc
import Canon.Lemmas.Kirby.FlatDisc
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Kirby.SplitUnknotSphere
import Canon.Published2.DottedLink.SpanningDiscs

/-!
# Tests for `Published2.DottedLink.IsSpanningDiscs`

The circles of the trivial link bound disjoint flat discs. In the Hopf link one circle bounds a
disc, which the other crosses, but the two circles bound no disjoint discs; the trefoil bounds no
disc. In the 3-sphere the notion agrees with that of the Kirby diagrams of the library.
-/

namespace Published2.DottedLink.SpanningDiscsTests

open Metric Set
open scoped Manifold ContDiff

/-- The flat discs of the trivial link are disjoint spanning discs of all its components. -/
theorem isSpanningDiscs_trivialLink (n : ℕ) :
    IsSpanningDiscs (Knot.trivialLink n) univ
      fun i z => !₂[(i : ℝ) + z.re / 4, z.im / 4, 0] := by
  have key : ∀ i : Fin n, (fun z : ℂ => !₂[(i : ℝ) + z.re / 4, z.im / 4, 0]) =
      (1 / 4 : ℝ) • Kirby.flatDisc (4 * (i : ℝ)) := fun i => by
    funext z
    rw [Pi.smul_apply, Kirby.flatDisc_apply]
    ext j
    fin_cases j <;> simp <;> ring
  refine ⟨fun i _ => ?_, fun i _ j _ hij => disjoint_left.2 ?_⟩
  · beta_reduce
    rw [key i]
    have hs := Kirby.contDiff_flatDisc (4 * (i : ℝ))
    refine ⟨(contDiff_const.smul hs).contMDiff, fun z _ w _ h => ?_, fun z _ => ?_, fun t => ?_⟩
    · exact Kirby.flatDisc_injective _ (smul_right_injective _ (by norm_num : (1 / 4 : ℝ) ≠ 0) h)
    · rw [mfderiv_eq_fderiv, fderiv_const_smul (hs.differentiable (by simp) z)]
      exact (smul_right_injective _ (by norm_num : (1 / 4 : ℝ) ≠ 0)).comp
        (Kirby.fderiv_flatDisc_injective _ z)
    · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rfl
  · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    have h0 : (j : ℝ) + w.re / 4 = i + z.re / 4 := congrArg (fun q => q.ofLp 0) h
    have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
    have h2 := abs_le.1 ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
    have h3 : (i : ℝ) < j + 1 := by linarith
    have h4 : (j : ℝ) < i + 1 := by linarith
    norm_cast at h3 h4
    exact hij (Fin.ext (by omega))

/-- In the 3-sphere, disjoint spanning discs are those of the library's Kirby diagrams. -/
theorem isSpanningDiscs_iff_isSpanningDiscFamily {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (d : Set (Fin n))
    (Δ : Fin n → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsSpanningDiscs L d Δ ↔ HandleCalculus.IsSpanningDiscFamily L d Δ :=
  Iff.rfl

/-- One component of the Hopf link bounds a disc, although the other component crosses it. -/
theorem exists_isSpanningDiscs_hopf_zero : ∃ Δ, IsSpanningDiscs Kirby.complexHopf {0} Δ := by
  obtain ⟨Δ, h1, h2, h3, h4⟩ := HandleCalculus.exists_disc_greatCircle
  refine ⟨fun _ => Δ, ?_, pairwiseDisjoint_singleton _ _⟩
  rintro i rfl
  exact ⟨h1, h2, h3, fun t => (h4 t).trans (Kirby.complexHopf_zero t).symm⟩

/-- The two components of the Hopf link do not bound disjoint discs. -/
theorem not_isSpanningDiscs_hopf (Δ : Fin 2 → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsSpanningDiscs Kirby.complexHopf univ Δ := by
  intro h
  have := HandleCalculus.KirbyDiagram.sphereLinkingNumber_eq_zero_of_mem_dotted
    ⟨2, ⟨Kirby.complexHopf, fun _ => 0⟩, univ, fun _ _ => rfl, Δ, h⟩ (i := 0) (j := 1)
    trivial trivial
  rw [Kirby.sphereLinkingNumber_complexHopf] at this
  exact absurd this (by decide)

/-- The trefoil bounds no disc. -/
theorem not_isSpanningDiscs_trefoil (Δ : Fin 1 → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsSpanningDiscs Knot.leftTrefoil.toSphere {0} Δ := fun h =>
  Kirby.not_isSplitUnknot_toSphere_leftTrefoil
    (let ⟨h1, h2, h3, h4⟩ := h.1 0 rfl
     ⟨Δ 0, h1, h2, h3, h4, fun j hj => absurd (Subsingleton.elim j 0) hj⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Spanning discs of some components are spanning discs of fewer of them. -/
theorem isSpanningDiscs_mono {L : Knot.Link I M n} {d d' : Set (Fin n)} {Δ : Fin n → ℂ → M}
    (h : IsSpanningDiscs L d Δ) (hd : d' ⊆ d) : IsSpanningDiscs L d' Δ :=
  ⟨fun i hi => h.1 i (hd hi), h.2.subset hd⟩

/-- The boundary circle of a spanning disc is the component that it spans. -/
theorem image_sphere_eq {L : Knot.Link I M n} {d : Set (Fin n)} {Δ : Fin n → ℂ → M}
    (h : IsSpanningDiscs L d Δ) {i : Fin n} (hi : i ∈ d) : Δ i '' sphere 0 1 = range (L i) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Complex.arg z, ((h.1 i hi).2.2.2 _).symm.trans (congrArg (Δ i) ?_)⟩
    simpa [mem_sphere_zero_iff_norm.1 hz] using Complex.norm_mul_exp_arg_mul_I z
  · rintro ⟨t, rfl⟩
    exact ⟨Complex.exp (t * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I],
      (h.1 i hi).2.2.2 t⟩

end Published2.DottedLink.SpanningDiscsTests
