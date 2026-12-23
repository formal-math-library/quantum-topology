import Canon.Other.Proofs.Lemmas.StableHomotopy.StabilisationEquiv
import Canon.Other.Proofs.Lemmas.StableHomotopy.RetractionEquiv
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereRetraction

/-!
# Adding one coordinate to a datum is a stable equivalence

The comparison first adds the coordinate, which the elements of the smaller set fix, and then
enlarges the ambient group around the same subgroup. In particular the comparisons of
`Σⁿ MTHₙ^β` with the model of the sphere and of each stage with the target of the next family of
spheres are stable equivalences.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

namespace StableSymmetryType

namespace Splitting

variable {P : StableSymmetryType} {s a : ℕ} {hs : Disjoint {s} (auxiliary a)}
  (τ : P.Splitting s a hs) {S T : Finset ℕ} (hS : Disjoint S (auxiliary a))
  (hT : Disjoint T (auxiliary a))

include τ

/-- The inclusion of the extended group of `S` in that of a set with one coordinate `c` more, with
the elements that fix `c`, is a stable equivalence of spectra. -/
theorem stableEquivalences_normalMap (hsS : s ∈ S) (h : S ⊆ T) {c : T}
    (hc : ∀ x : T, (x : ℕ) ∉ S ↔ x = c) :
    stableEquivalences (P.normalMap hS hT h ((hc c).2 rfl)).spectrumMap := by
  let i := P.extendedMap a h
  let D' := P.extendedDatum S a hS
  let M : ThomDatum T :=
    { K := P.extended S a
      ρ := (P.extendedRho _ a hT).comp i
      continuous_ρ := (P.continuous_extendedRho _ a hT).comp (P.continuous_extendedMap a _)
      N := D'.N
      isClosed_N := D'.isClosed_N }
  have hext : ∀ g : D'.K, ExtendsMatrix (coordIncl h) (D'.ρ g).1 (M.ρ g).1 := fun g =>
    P.extendsMatrix_extendedMap _ hS hT g
  let F₁ : D'.Map M :=
    { coord := coordIncl h
      hom := MonoidHom.id _
      continuous_hom := continuous_id
      mem_N := fun g hg => hg
      extendsMatrix := fun g => hext g }
  let C : M.Contraction D' :=
    { coord := coordIncl h
      special := c
      coord_ne := fun x e => (hc (coordIncl h x)).2 e x.2
      exists_coord := fun y hy =>
        ⟨⟨y, not_not.1 fun hn => hy ((hc y).1 hn)⟩, Subtype.ext rfl⟩
      hom := MonoidHom.id _
      continuous_hom := continuous_id
      mem_N := fun g hg => hg
      extendsMatrix := fun g _ => hext g }
  let J : C.Section :=
    { hom := MonoidHom.id _
      continuous_hom := continuous_id
      hom_hom := fun _ => rfl
      mem_N := fun g hg => hg
      hom_hom_of_mem := fun _ _ => rfl }
  let F₂ : M.Map (P.normalDatum T a hT c) :=
    { coord := Function.Embedding.refl _
      hom := i
      continuous_hom := P.continuous_extendedMap a h
      mem_N := fun g hg => (P.normalMap hS hT h ((hc c).2 rfl)).mem_N g hg
      extendsMatrix := fun g => ⟨fun _ _ => rfl, fun x y e => absurd e (by simp)⟩ }
  have e : F₁.spectrumMap ≫ F₂.spectrumMap = (P.normalMap hS hT h ((hc c).2 rfl)).spectrumMap :=
    F₁.spectrumMap_comp F₂ _ (fun _ => rfl) fun _ => rfl
  obtain ⟨r, hr⟩ := τ.exists_retraction hS hT hsS h c hc
  have h₂ : stableEquivalences F₂.spectrumMap :=
    ThomDatum.Map.stableEquivalences_spectrumMap_of_retraction F₂ (fun _ => rfl)
      (fun g hg => let ⟨k, hk, hk'⟩ := P.exists_extendedMap_eq hT h (fun x => (hc x).1) g hg
        ⟨k, MonoidHom.mem_ker.2 (by simp [hk]), hk'⟩)
      r fun k hk x => hr k (MonoidHom.mem_ker.2 (signToTwo_injective ((MonoidHom.mem_ker.1 hk).trans
        (map_one _).symm))) x
  have h₁ : stableEquivalences F₁.spectrumMap :=
    F₁.stableEquivalences_spectrumMap_of_section (fun _ => rfl) (fun _ => rfl) J
  intro k
  rw [← e, Spectrum.stableHomotopyMap_comp]
  exact (h₂ k).comp (h₁ k)

omit τ

variable {n : ℕ} (hn : 0 < n) (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- The comparison of `Σⁿ MTHₙ^β` with the model of the sphere is a Borel equivalence. -/
theorem borelEquivalences_toSphereTarget :
    borelEquivalences TwoGroup (σ.toSphereTarget hn) :=
  σ.stableEquivalences_normalMap (disjoint_range_auxiliary n) (disjoint_stageCoords n 1)
    (last_mem_range hn) (range_subset_stageCoords n 1) (c := sphereNormal n) fun x => by
      obtain ⟨x, hx⟩ := x
      simp only [stageCoords, Finset.mem_union, Finset.mem_range,
        Finset.mem_Ico] at hx
      refine ⟨fun h => Subtype.ext ?_, fun e => ?_⟩
      · simp only [Finset.mem_range] at h
        change x = n + 3
        omega
      · have e' : x = n + 3 := congrArg Subtype.val e
        simp only [Finset.mem_range]
        omega

/-- The comparison of a stage with the target of the next family of spheres is a Borel
equivalence. -/
theorem borelEquivalences_toStageTarget (j : ℕ) :
    borelEquivalences TwoGroup (σ.toStageTarget j hn) :=
  σ.stableEquivalences_normalMap (disjoint_stageCoords n j) (disjoint_stageCoords n (j + 1))
    (last_mem_stageCoords hn j) (stageCoords_mono n (Nat.le_succ j)) (notMem_stageCoords_iff n j)

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
