/-
An accepted certificate reads conjugacy of mapping classes in genus at least two.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Algorithm
import Canon.Surface.ConjugacyProblem.Proofs.Double.Automorphisms
import Canon.Surface.ConjugacyProblem.Proofs.Double.Closed
import Canon.Surface.ConjugacyProblem.Proofs.Double.Fold
import Canon.Surface.ConjugacyProblem.Proofs.Double.RimClasses

/-!
# Certificates read conjugacy

In genus at least two the words of the program are two automorphisms of the surface group and an
invariant multicurve, and two mapping classes of the listed surface are conjugate exactly when an
automorphism conjugates the one to the other up to inner automorphisms and keeps the classes of
the rim up to inversion.

* `readsConjugacy_of_checksDouble`: an accepted certificate reads conjugacy.
-/

open Set Function Manifold3 Canon Homeomorph
open scoped Real Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)}

/-- Without rim there are no cycles. -/
theorem cycles_eq_nil {z : DoubleCert} (hz : checksCycles c z = true) (h : rimPairs c = []) :
    z.2.2.1 = [] := by
  by_contra hne
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  have hc := isRimCycle_getD hz ⟨j, hj⟩
  revert hc
  generalize z.2.2.1.getD j [] = l
  intro hc
  have hr := hc.2.2 0 (by have := hc.1; omega)
  obtain ⟨ha, hb, -⟩ := inCommonFace_iff.1 (inCommonFace_of_isRimPair hr)
  have : (l.getD 0 0, cycleNext l 0) ∈ rimPairs c := by
    simp [rimPairs, hr, ha, hb, -List.getD_eq_getElem?_getD]
  simp [h] at this

/-- No curves form a multicurve. -/
theorem isMulticurve_of_isEmpty {G : ℕ} {k : ℕ} [IsEmpty (Fin k)]
    (C : Fin k → SurfaceGroup G) : IsMulticurve C := by
  have h : Surface.IsOfType (Surface.standard G) G 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := h.connectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty (Surface.standard G))
  obtain ⟨e⟩ := h.nonempty_mulEquiv_surfaceGroup x
  exact ⟨Surface.standard G, inferInstance, inferInstance, inferInstance, inferInstance, x,
    e.symm.trans (MulEquiv.inv' _), isEmptyElim, h, fun j => isEmptyElim j,
    fun j => isEmptyElim j, fun i => isEmptyElim i⟩

/-- **In genus at least two a certificate reads conjugacy of a surface with a rim.** -/
theorem readsConjugacy_of_rim {A : ℕ → GenWord → Bool} (hA : IsWordTest A)
    (hc : IsListedSurface c) {z : DoubleCert} (hz : checksDouble A c z = true) (h2 : 2 ≤ z.1.1)
    (hrim : rimPairs c ≠ []) : ReadsConjugacy c z := by
  simp only [checksDouble, Bool.and_eq_true] at hz
  obtain ⟨hmark, hcyc⟩ := hz
  have hD := isOfType_of_checksMarking hA hc hmark
  obtain ⟨hM, hconn, -⟩ := hc
  have := compactSpace_tetrahedraSpace (d := c)
  have := pathConnectedSpace_listedDouble hD
  have hj := isGluedDouble_sideEmb hM hrim
  obtain ⟨μ, hμ⟩ := exists_marking hA hmark
  intro ef eg f g hf hg
  have hside : ∀ u : tetrahedraSpace c ≃ₜ tetrahedraSpace c, ∀ U : ListedDouble c ≃ₜ ListedDouble c,
      ((∀ x, U (sideEmb c false x) = sideEmb c false (u x)) ∧
        ∀ x, U (sideEmb c true x) = sideEmb c true (u x)) →
      ∀ k x, U (sideEmb c k x) = sideEmb c k (u x) := fun u U hU k x => by
    cases k
    exacts [hU.1 x, hU.2 x]
  obtain ⟨Df, hDf⟩ := exists_homeomorph_double hj f
  obtain ⟨Dg, hDg⟩ := exists_homeomorph_double hj g
  obtain ⟨γf, hφ⟩ := exists_mulAut_doubleState hA hmark μ hμ hf (hside f Df hDf)
  obtain ⟨γg, hψ⟩ := exists_mulAut_doubleState hA hmark μ hμ hg (hside g Dg hDg)
  have hlen : (doubleState c z ef).2.length = z.2.2.1.length := by simp [doubleState]
  set circ := fun j : Fin (doubleState c z ef).2.length => rimCircle hcyc (Fin.cast hlen j)
  have hcov : ⋃ j, range (circ j) = TopManifold.boundary 2 (tetrahedraSpace c) := by
    rw [← iUnion_range_rimCircle_eq_boundary hM hcyc hrim]
    exact (finCongr hlen).surjective.iUnion_comp fun j => range (rimCircle hcyc j)
  have hk : 0 < (doubleState c z ef).2.length := hlen ▸ length_pos_of_rimPairs hcyc hrim
  have hinj : ∀ j, Injective (circ j) := fun j => injective_rimCircle hcyc _
  have hdisj : Pairwise fun i j => Disjoint (range (circ i)) (range (circ j)) := fun i j h =>
    disjoint_rimCircle hcyc (Fin.cast_injective hlen |>.ne h)
  have hC : ∀ j, LoopRepresents (fun t => sideEmb c false (circ j (Circle.exp (2 * π * t))))
      (μ (surfaceVal z.1.1 ((doubleState c z ef).2.getD j []))).unop := fun j =>
    loopRepresents_rimCircle hcyc μ hμ ef (Fin.cast hlen j)
  exact ⟨_, _, hφ, hψ, isInvariantMulticurve_double μ hM hj hD h2 circ hinj hdisj hcov hk hC hDf γf,
    isConj_mk_iff_exists_mulAut μ hM hj hD h2 circ hinj hdisj hcov hk hC hDf hDg γf γg⟩

/-- **An accepted certificate of genus at least two reads conjugacy.** -/
theorem readsConjugacy_of_checksDouble {A : ℕ → GenWord → Bool} (hA : IsWordTest A)
    (hc : IsListedSurface c) {z : DoubleCert} (hz : checksDouble A c z = true) (h2 : 2 ≤ z.1.1) :
    ReadsConjugacy c z := by
  rcases eq_or_ne (rimPairs c) [] with hrim | hrim
  · simp only [checksDouble, Bool.and_eq_true] at hz
    intro ef eg f g hf hg
    obtain ⟨φ, ψ, hφ, hψ, hiff⟩ :=
      exists_mulAut_isConj_closed hA hc hz.1 hrim (by omega) hf hg
    have : IsEmpty (Fin (doubleState c z ef).2.length) :=
      ⟨fun j => absurd j.2 (by simp [doubleState, cycles_eq_nil hz.2 hrim])⟩
    exact ⟨φ, ψ, hφ, hψ, ⟨isMulticurve_of_isEmpty _, fun _ j => isEmptyElim j⟩,
      hiff.trans (exists_congr fun θ => ⟨fun h => ⟨h, fun j => isEmptyElim j⟩, And.left⟩)⟩
  · exact readsConjugacy_of_rim hA hc hz h2 hrim

end NormalSurfaces.Conjugacy
