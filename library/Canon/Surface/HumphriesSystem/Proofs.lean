/-
Generation of mapping class groups of closed surfaces by Dehn twists: proofs.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Generation
import Canon.Surface.HumphriesSystem.Statements

/-!
# The theorems of Dehn, Lickorish and Humphries: proofs

The twists of a Humphries system generate by `Surface.DehnLickorish.closure_twists_eq_top`, and
systems exist by `Surface.ClosedOriented.exists_humphriesSystem`.  The lower bound is proved in
`Canon.Surface.HumphriesSystem.Proofs.LowerBound`.
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- Proof of `Surface.closure_humphriesTwists_eq_top`.

Route: the cited pages state generation without proof.  Systems exist by
`ClosedOriented.exists_humphriesSystem` and generate by `DehnLickorish.closure_twists_eq_top`, the
finite form is `DehnLickorish.exists_fin_twists`.  Departure from Lickorish and Humphries, who
first find `3 g - 1` generators and then express the surplus ones: induction on the genus by
`DehnLickorish.eq_top_of_system`, from the torus
(`Canon.MappingClassGroup.closure_twistClass_eq_top_of_genus_one`), with transitivity on the first
curve (`Transitivity.eq_top_of_system`) and its stabiliser reached by capping and
point pushing (`DehnLickorish.mk_mem_of_apply_eq_strictMono`). -/
theorem closure_humphriesTwists_eq_top_proved (Sg : ClosedOriented S g) (hg : 1 ≤ g) :
    (∃ c : ℕ → Set S, IsHumphriesSystem g c ∧
      ∀ i ∈ humphriesIndices g, ∃ φ, IsDehnTwist Sg.orientation ∅ (c i) φ) ∧
    (∀ (c : ℕ → Set S) (T : ℕ → Mod Sg.orientation (∅ : Set S)), IsHumphriesSystem g c →
      (∀ i ∈ humphriesIndices g, IsDehnTwist Sg.orientation ∅ (c i) (T i)) →
        Subgroup.closure (T '' (humphriesIndices g : Set ℕ)) = ⊤) ∧
    ∃ (n : ℕ) (c : Fin n → Set S) (T : Fin n → Mod Sg.orientation (∅ : Set S)),
      n ≤ 2 * g + 1 ∧
      (∀ i, IsNonseparatingCurve (c i) ∧ IsDehnTwist Sg.orientation ∅ (c i) (T i)) ∧
        Subgroup.closure (Set.range T) = ⊤ := by
  obtain ⟨c, hc, hex⟩ := Sg.exists_humphriesSystem hg
  refine ⟨⟨c, hc, hex⟩,
    fun c T hc hT => DehnLickorish.closure_twists_eq_top Sg hg hc hT, ?_⟩
  classical
  let T : ℕ → Mod Sg.orientation (∅ : Set S) := fun i =>
    if h : i ∈ humphriesIndices g then (hex i h).choose else 1
  have hT : ∀ i ∈ humphriesIndices g, IsDehnTwist Sg.orientation ∅ (c i) (T i) := fun i hi => by
    simp only [T, dif_pos hi]
    exact (hex i hi).choose_spec
  exact DehnLickorish.exists_fin_twists hc hT
    (DehnLickorish.closure_twists_eq_top Sg hg hc hT)

/-- Proof of `Surface.exists_closure_dehnTwists_eq_top`.

Route: the cited page quotes Lickorish without proof.  The finite family of twists is that of
Humphries' generators, `closure_humphriesTwists_eq_top_proved`.  Departure from Lickorish, who
first generates by all twists and then by those about `3 g - 1` curves: neither step is used.  The
twists of a Humphries system generate by induction on the genus
(`DehnLickorish.eq_top_of_system`), since they carry its first curve to every non-separating one
(`Transitivity.exists_image_eq_of_isPreconnected_compl`) and contain its stabiliser
(`DehnLickorish.mk_mem_of_apply_eq_strictMono`). -/
theorem exists_closure_dehnTwists_eq_top_proved (Sg : ClosedOriented S g) (hg : 1 ≤ g) :
    ∃ (n : ℕ) (c : Fin n → Set S) (T : Fin n → Mod Sg.orientation (∅ : Set S)),
      (∀ i, IsNonseparatingCurve (c i) ∧ IsDehnTwist Sg.orientation ∅ (c i) (T i)) ∧
        Subgroup.closure (Set.range T) = ⊤ := by
  obtain ⟨n, c, T, -, h⟩ := (closure_humphriesTwists_eq_top_proved Sg hg).2.2
  exact ⟨n, c, T, h⟩

end Surface
