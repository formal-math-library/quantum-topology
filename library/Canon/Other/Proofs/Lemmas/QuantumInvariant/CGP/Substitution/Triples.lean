import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationAxis
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationChart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ReadValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Substitution.ColumnReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Substitution.Modify
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Substitution.Reading

/-!
# Substitution in a cube inside a manifold

Admissible triples in one connected manifold that agree off the cube of a chart, in graphs and
classes, and show diagrams there between straight rows with an end of projective colour have
invariants that depend linearly on the evaluations of the diagrams: all are modified in one box on
the row, read by one surgery off the column with no integral degree, and compared in space.

## Main results

* `Canon.ColouredTriple.sum_mul_eq_zero_of_substitution`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Real Manifold ContDiff

namespace Canon

open Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo]
  (hread : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
      (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g)
  (hE : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsAdmissible →
    ∃! x, X.IsExtendedCGPInvariant x)

include hread hE in
/-- **Substitution in a cube inside a manifold.** Triples in a connected manifold that agree off
the cube of a chart, show the diagrams `d i` there and go straight on below and above it with an
end of projective colour have invariants with the same linear relations as the evaluations of the
diagrams. -/
theorem sum_mul_eq_zero_of_substitution {n : ℕ} (X : ColouredTriple r)
    (G : Fin n → EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier)
    (hG : ∀ i, (G i).numEnds = 0)
    (η : ∀ i, singularHomology 1 ↥(G i).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {φ : E3 → X.manifold.carrier} (hφ : IsPositiveEmbedding X.manifold.orientation φ)
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    (d : Fin n →
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t)
    {δ : ℝ} (hδ : 0 < δ) {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    {P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hshow : ∀ i, ShowsInCube φ (G i) (d i) δ x x' (P i))
    (hsame : ∀ i j, (RibbonPicture.ofGraph (G i)).restrict (φ '' closedBox)ᶜ =
      (RibbonPicture.ofGraph (G j)).restrict (φ '' closedBox)ᶜ)
    (hclass : ∀ i j,
      AgreesOutside ⟨X.manifold, G i, hG i, η i⟩ (G j) (η j) (φ '' closedBox))
    (hP : ∃ e ∈ s ++ t, Projective e.1) (a v : Fin n → ℂ)
    (hv : ∀ i, IsExtendedCGPInvariant ⟨X.manifold, G i, hG i, η i⟩ (v i))
    (h : ∑ i, a i • (d i).eval id (fun _ _ f => f) = 0) : ∑ i, a i * v i = 0 := by
  obtain _ | n := n
  · simp
  have hconn : ConnectedSpace X.manifold.carrier := (hv 0).1
  have hr : ¬ 4 ∣ r := (hv 0).2.2.elim (fun h => h.2.1) fun ⟨_, _, _, _, h⟩ => h.2.1
  obtain ⟨φ', Q, W, α, f, g, G', hG', η', P', hdis, hmod, hcomp, hshow', hsame', hagree⟩ :=
    exists_common_modification X hφ G hG η (fun i => (hv i).2.1.1) hδ hshow hsame hclass hP
  set Y : Fin (n + 1) → ColouredTriple r := fun i => ⟨X.manifold, G' i, hG' i, η' i⟩
  set C := φ '' columnBox (-(1 + δ / 2)) (1 + δ / 2)
  have hKC : φ '' closedBox ⊆ C := image_mono (closedBox_subset_columnBox (by linarith))
  -- one surgery
  obtain ⟨χ, μ, hχ, hχi, hχr, hχG, hμ, hμS⟩ := (hmod 0).exists_axisChart
  obtain ⟨L, τ, ψ, σ, hτ, hg, hcore, hpole, hgen⟩ := exists_gluing_off_column hread (Y 0) hconn
    (hcomp 0) hφ (δ := δ / 2) (by linarith) ((hshow' 0).side hφ.1.injective (by linarith))
    ((hshow' 0).coupon_column hφ.1.injective (by linarith)) hχ hχi (hdis.mono_left hχr) hχG hμ hμS
  have himg : ∀ i, (G' i).image ⊆ (G' 0).image ∪ C := fun i y hy => by
    by_cases hyK : y ∈ φ '' closedBox
    · exact .inr (hKC hyK)
    · exact .inl ((EmbeddedRibbonGraph.image_inter_eq_of_restrict_eq (hsame' i 0)).subset
        ⟨hy, hyK⟩).1
  obtain ⟨B, T, hB, hdB, hBK, hT, hsum⟩ := exists_pullbacks_of_substitution (X := Y 0) hg hφ G' hG'
    a d (by linarith : 0 < δ / 2) P' hshow' hsame' (fun i k u h' => hcore k u (himg i h'))
    (fun k u h' => hcore k u (.inr h')) (fun i h' => hpole (himg i h'))
    (fun h' => hpole (.inr h')) hP h
  -- the degrees
  choose k hR using fun i => exists_isReadBy (X := Y i) (G := T i) hg (hT i).1 (hT i).2
  have hk : ∀ i, k i = k 0 := fun i =>
    (hR 0).degree_eq_of_agreesOutside hg (hR i) (hagree 0 i) hB hdB hBK fun y hy => by
      by_cases hyK : y ∈ φ '' closedBox
      · exact .inr hyK
      · exact .inl ((EmbeddedRibbonGraph.image_inter_eq_of_restrict_eq (hsame' i 0)).subset
          ⟨hy, hyK⟩).1
  have hk0 : ∀ c (m : ℤ), k 0 c ≠ QuotientAddGroup.mk (m : ℂ) := fun c =>
    notMem_integralDegrees.1 fun hc => by
      obtain ⟨γ, hγ, -⟩ := (hR 0).exists_coreLoop hg c
      exact hgen c γ hγ (((hR 0).degree_mem_iff hg c hγ).1 hc)
  choose β hβ using fun c => QuotientAddGroup.mk_surjective (k 0 c)
  set Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ := fun c => kirbyColour r (β c)
  have hΩ : ∀ c, IsKirbyColour r (k 0 c) (Ω c) := fun c =>
    ⟨β c, fun m e => hk0 c m (by rw [← hβ c, e]), hβ c, rfl⟩
  -- the values
  obtain ⟨p, hp, hproj⟩ := hP
  have hedge : ∀ i, (Y i).HasProjectiveEdge := fun i => by
    obtain ⟨-, e, -, -, -, -, -, -, he⟩ := (hshow' i).exists_strand_mem_interior hφ.1.injective
      (fun _ _ m _ => (Fin.cast (hG' i) m).elim0) (by linarith) hp (a := 1) le_rfl (by linarith)
    exact ⟨e, he ▸ hproj⟩
  have hval : ∀ i, v i = L.normalizedValue r ((T i).valueWithLoops L.toFramedLink Ω) := fun i => by
    have hy := (hR i).isCGPInvariant_valueWithLoops hr (hcomp i) hτ hg (.inr (hedge i))
      (hk i ▸ hk0) (Ω := Ω) (hk i ▸ hΩ)
    exact (hE ⟨X.manifold, G i, hG i, η i⟩ hconn (hv i).2.1).unique (hv i) ⟨hconn, (hv i).2.1,
      .inr ⟨G' i, hG' i, η' i,
        (isLocalModification_iff (X := ⟨X.manifold, G i, hG i, η i⟩)).2
          ⟨φ', Q, W, α, f, g, hmod i⟩, hy⟩⟩
  simp only [hval, SpatialFramedLink.normalizedValue, ← mul_div_assoc, ← Finset.sum_div, hsum Ω,
    zero_div]

end ColouredTriple

end Canon

end
