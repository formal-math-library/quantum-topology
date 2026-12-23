/-
Tests for isotopies between two diffeomorphisms.
-/
import Canon.Geometry.Manifold.Bordism.Surgery.Sanity
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Published.Geometry.EmbeddingIsotopy
import Canon.Published2.AmbientIsotopy.Basic.Sanity
import Canon.Published2.AmbientIsotopy.Operations
import Canon.Published2.DifferentialTopology.Isotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for `Published2.DiffeomorphismIsotopy`

* Both ends of an isotopy are diffeomorphisms, and at every time the isotopy is one.
* Two diffeomorphisms are isotopic exactly when an ambient isotopy carries the first to the second,
  so isotopy is an equivalence relation.
* On a manifold without boundary every smooth family of diffeomorphisms gives an isotopy from its
  member at time `0` to its member at time `1`.
* On manifolds without boundary the isotopic diffeomorphisms are those that an isotopy of embeddings
  joins through diffeomorphisms.
* Isotopic diffeomorphisms are pseudo-isotopic.
* The translations of the line are isotopic to the identity, and the reflection is not.
-/

namespace Published2.DiffeomorphismIsotopySanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- At every time `t` an isotopy is a diffeomorphism `F t`, whose track is `(t, x) ↦ (t, F t x)`. -/
theorem exists_stage {f g : M → N} (F : DiffeomorphismIsotopy I J f g) (t : ℝ) :
    ∃ φ : M ≃ₘ⟮I, J⟯ N, ∀ x, F.track (t, x) = (t, φ x) := by
  have h (p : ℝ × N) : (F.track.symm p).1 = p.1 := by
    rw [← F.fst_track, F.track.apply_symm_apply]
  refine ⟨{ toFun := fun x => (F.track (t, x)).2
            invFun := fun x => (F.track.symm (t, x)).2
            left_inv := fun x => ?_
            right_inv := fun x => ?_
            contMDiff_toFun :=
              contMDiff_snd.comp (F.track.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
            contMDiff_invFun := contMDiff_snd.comp
              (F.track.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) },
    fun x => Prod.ext (F.fst_track _) rfl⟩
  · have e : (t, (F.track (t, x)).2) = F.track (t, x) := Prod.ext (F.fst_track (t, x)).symm rfl
    simp only [e, F.track.symm_apply_apply]
  · have e : (t, (F.track.symm (t, x)).2) = F.track.symm (t, x) := Prod.ext (h (t, x)).symm rfl
    simp only [e, F.track.apply_symm_apply]

/-- Both ends of an isotopy are diffeomorphisms. -/
theorem exists_ends {f g : M → N} (F : DiffeomorphismIsotopy I J f g) :
    (∃ φ : M ≃ₘ⟮I, J⟯ N, ⇑φ = f) ∧ ∃ ψ : M ≃ₘ⟮I, J⟯ N, ⇑ψ = g := by
  obtain ⟨φ, hφ⟩ := exists_stage F 0
  obtain ⟨ψ, hψ⟩ := exists_stage F 1
  refine ⟨⟨φ, funext fun x => ?_⟩, ψ, funext fun x => ?_⟩
  · rw [← F.snd_track_of_le 0 x le_rfl, hφ]
  · rw [← F.snd_track_of_ge 1 x le_rfl, hψ]

/-- The diffeomorphism `(t, x) ↦ (t, φ x)` of the products with the line of times. -/
noncomputable def timeProd (φ : M ≃ₘ⟮I, J⟯ N) :
    (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod J⟯ (ℝ × N) where
  toFun p := (p.1, φ p.2)
  invFun p := (p.1, φ.symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.prodMk (φ.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (φ.symm.contMDiff.comp contMDiff_snd)

/-- Two diffeomorphisms are isotopic exactly when the stage at time `1` of an ambient isotopy
carries the first to the second. -/
theorem nonempty_iff_exists_ambientIsotopy (φ ψ : M ≃ₘ⟮I, J⟯ N) :
    Nonempty (DiffeomorphismIsotopy I J φ ψ) ↔
      ∃ F : AmbientIsotopy J N, ∀ x, F.stage 1 (φ x) = ψ x := by
  constructor
  · rintro ⟨T⟩
    let k := timeProd φ.symm
    refine ⟨{ track := k.trans T.track
              fst_track := fun p => T.fst_track (p.1, φ.symm p.2)
              track_zero := fun y => Prod.ext (T.fst_track (0, φ.symm y)) ?_ }, fun x => ?_⟩
    · exact (T.snd_track_of_le 0 (φ.symm y) le_rfl).trans (φ.apply_symm_apply y)
    · exact (T.snd_track_of_ge 1 (φ.symm (φ x)) le_rfl).trans (congrArg ψ (φ.symm_apply_apply x))
  · rintro ⟨F, hF⟩
    let G := F.reparam Real.smoothTransition Real.smoothTransition.contDiff
      Real.smoothTransition.zero
    let k := timeProd φ
    refine ⟨{ track := k.trans G.track
              fst_track := fun p => G.fst_track (p.1, φ p.2)
              snd_track_of_le := fun t x ht => ?_
              snd_track_of_ge := fun t x ht => ?_ }⟩
    · change F.stage (Real.smoothTransition t) (φ x) = φ x
      rw [Real.smoothTransition.zero_of_nonpos ht, F.stage_zero]
      rfl
    · change F.stage (Real.smoothTransition t) (φ x) = ψ x
      rw [Real.smoothTransition.one_of_one_le ht, hF]

/-- Isotopy of diffeomorphisms of `M` onto `N` is an equivalence relation. -/
theorem equivalence :
    Equivalence fun φ ψ : M ≃ₘ⟮I, J⟯ N => Nonempty (DiffeomorphismIsotopy I J φ ψ) := by
  simp only [nonempty_iff_exists_ambientIsotopy]
  refine ⟨fun φ => ⟨.refl J N, fun _ => rfl⟩, fun {φ ψ} ⟨F, hF⟩ => ⟨F.symm, fun x => ?_⟩,
    fun {φ ψ χ} ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F.trans G, fun x => ?_⟩⟩
  · rw [← hF x]
    exact (F.stage 1).symm_apply_apply (φ x)
  · rw [← hG x, ← hF x]
    exact congrArg (fun p => (G.track p).2) (F.track_apply 1 (φ x))

/-- On a manifold without boundary a smooth family of diffeomorphisms of `M` onto `N` gives an
isotopy from its member at time `0` to its member at time `1`. -/
theorem nonempty_of_family [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N]
    (ψ : ℝ → M ≃ₘ⟮I, J⟯ N)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ fun p : ℝ × M => ψ p.1 p.2) :
    Nonempty (DiffeomorphismIsotopy I J (ψ 0) (ψ 1)) := by
  obtain ⟨F, hF⟩ := AmbientIsotopy.exists_stage_eq (fun t => (ψ 0).symm.trans (ψ t))
    (hψ.comp (contMDiff_fst.prodMk ((ψ 0).symm.contMDiff.comp contMDiff_snd)))
    fun x => (ψ 0).apply_symm_apply x
  refine (nonempty_iff_exists_ambientIsotopy _ _).2 ⟨F, fun x => ?_⟩
  rw [hF]
  exact congrArg (ψ 1) ((ψ 0).symm_apply_apply x)

/-- On manifolds without boundary two diffeomorphisms are isotopic exactly when an isotopy of
embeddings, all of whose stages are diffeomorphisms, leads from the first to the second. -/
theorem nonempty_iff_exists_embeddingIsotopy {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I ∞ M']
    (φ ψ : M ≃ₘ⟮I, I⟯ M') :
    Nonempty (DiffeomorphismIsotopy I I φ ψ) ↔ ∃ χ : unitInterval → M ≃ₘ⟮I, I⟯ M',
      Published.Geometry.IsEmbeddingIsotopy I I (fun p : M × unitInterval => χ p.2 p.1) ∧
        χ 0 = φ ∧ χ 1 = ψ := by
  constructor
  · rintro ⟨F⟩
    choose χ hχ using fun t : unitInterval => exists_stage F t
    have h (t : unitInterval) (x : M) : χ t x = (F.track (t, x)).2 := by rw [hχ]
    refine ⟨χ, ⟨?_, fun t => ?_⟩, ?_, ?_⟩
    · simp only [h]
      exact contMDiff_snd.comp (F.track.contMDiff.comp
        ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst))
    · exact Manifold.IsSmoothEmbedding.id.diffeomorph_comp (χ t)
    · ext x
      exact (h 0 x).trans (F.snd_track_of_le 0 x le_rfl)
    · ext x
      exact (h 1 x).trans (F.snd_track_of_ge 1 x le_rfl)
  · rintro ⟨χ, hχ, rfl, rfl⟩
    have := nonempty_of_family
      (fun t => χ (Set.projIcc 0 1 zero_le_one (Real.smoothTransition t))) ?_
    · simpa using this
    · exact hχ.contMDiff.comp (contMDiff_snd.prodMk (contMDiffOn_projIcc.comp_contMDiff
        (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst) fun p =>
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩))

/-- Isotopic diffeomorphisms are pseudo-isotopic: between the times `0` and `1` an isotopy is a
pseudo-isotopy that keeps every level. -/
theorem pseudoIsotopic {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    {φ ψ : M ≃ₘ⟮I, I⟯ M'} (F : DiffeomorphismIsotopy I I φ ψ) : φ.PseudoIsotopic ψ := by
  have h (p : ℝ × M') : (F.track.symm p).1 = p.1 := by
    rw [← F.fst_track, F.track.apply_symm_apply]
  refine Diffeomorph.PseudoIsotopic.Tests.of_isotopy φ ψ (fun p => (F.track (p.2, p.1)).2)
    (fun p => (F.track.symm (p.2, p.1)).2) ?_ ?_ (fun x t => ?_) (fun y t => ?_)
    (fun x => F.snd_track_of_le 0 x le_rfl) (fun x => F.snd_track_of_ge 1 x le_rfl)
  · exact contMDiff_snd.comp (F.track.contMDiff.comp
      ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst))
  · exact contMDiff_snd.comp (F.track.symm.contMDiff.comp
      ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst))
  · have e : ((t : ℝ), (F.track (t, x)).2) = F.track (t, x) :=
      Prod.ext (F.fst_track (t, x)).symm rfl
    simp only [e, F.track.symm_apply_apply]
  · have e : ((t : ℝ), (F.track.symm (t, y)).2) = F.track.symm (t, y) :=
      Prod.ext (h (t, y)).symm rfl
    simp only [e, F.track.apply_symm_apply]

/-- Example: the translation `x ↦ x + 1` of the line is isotopic to the identity. -/
theorem nonempty_translation :
    Nonempty (DiffeomorphismIsotopy 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) fun x => x + 1) :=
  (nonempty_iff_exists_ambientIsotopy (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
    (AmbientIsotopyExamples.translation.stage 1)).2
      ⟨AmbientIsotopyExamples.translation, fun _ => rfl⟩

/-- Non-example: the reflection `x ↦ -x` of the line is not isotopic to the identity. -/
theorem isEmpty_reflection :
    IsEmpty (DiffeomorphismIsotopy 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) fun x => -x) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨-, ψ, hψ⟩ := exists_ends F
  rw [← hψ] at F
  obtain ⟨G, hG⟩ := (nonempty_iff_exists_ambientIsotopy (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) ψ).1 ⟨F⟩
  exact AmbientIsotopySanity.stage_one_ne_neg G (hψ ▸ funext hG)

end Published2.DiffeomorphismIsotopySanity
