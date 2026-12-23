import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreAction
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereCofibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSourceGroups
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableSpanColimit

/-!
# The fibre of the stabilisation of the bulk

The family of spheres of each stage is the fibre of the step to the next stage, so the fibre of the
inclusion of stage `i` in `MTH^β` has no stable homotopy below degree `n + i`, and for `i = 1` the
involution fixes it in degree `n + 1`. So the `n`-sphere maps onto the bottom stable homotopy of
the fibre of the stabilisation, and the cones of both maps are trivial up to degree `n`, with no
nonzero homomorphism negated by the involution from degree `n + 1` to a torsion free group.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum

namespace StableSymmetryType

variable (P : StableSymmetryType) {n : ℕ}

/-- A stage has one coordinate for each of its indices. -/
theorem card_stageCoords (n j : ℕ) : Fintype.card (stageCoords n j) = n + j := by
  rw [Fintype.card_coe, stageCoords, Finset.card_union_of_disjoint, Finset.card_range,
    Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_range, Finset.mem_Ico] at hx hx'
    omega

/-- The stages of the bulk, as spectra. -/
abbrev bulkSpectra (hn : 0 < n) : ℕ ⥤ Spectrum :=
  P.bulkSequence hn ⋙ Action.forget Spectrum TwoGroup

instance (hn : 0 < n) (i q : ℕ) : T1Space (((P.bulkSpectra hn).obj i).space q) :=
  inferInstanceAs
    (T1Space ((P.extendedDatum (stageCoords n i) n (disjoint_stageCoords n i)).ThomSpace q))

theorem isClosedEmbedding_bulkSpectra (hn : 0 < n) (i q : ℕ) :
    Topology.IsClosedEmbedding (transition (P.bulkSpectra hn) (Nat.le_succ i) q) :=
  P.isClosedEmbedding_reflectionMap_app (disjoint_stageCoords n i) (disjoint_stageCoords n (i + 1))
    (last_mem_stageCoords hn i) (last_mem_stageCoords hn (i + 1))
    (stageCoords_mono n (Nat.le_succ i)) q

namespace Splitting

variable {P} (j : ℕ) (hn : 0 < n) (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- The spheres of stage `j + 1` in the fibre of the step from their target to that stage. -/
def stageLift :
    (P.stageFibration n j hn).borelSource (σ.stageSymmetry j hn) ⟶
      borelFibre (σ.stageToNext j hn) where
  hom := ThomDatum.SphereFibration.sphereLift (D := P.stageDatum n j)
    (S := P.stageFibration n j hn) (stageSubgroup P n j) (isClosed_stageSubgroup j)
    (group_le_stageSubgroup j hn) (datum_le_stageSubgroup j)
  comm g := ThomDatum.SphereFibration.sphereSmulHom_comp_sphereLift _ _ _ _
    (σ.stageSymmetry j hn g) (((P.bulkSequence hn).obj (j + 1)).ρ g) (σ.stage_rho_mk j hn g)
    ((σ.stageToNext j hn).comm g).symm

/-- The spheres of stage `j + 1` are the fibre of the step from their target to that stage. -/
theorem stableEquivalences_stageLift : stableEquivalences (σ.stageLift j hn).hom :=
  ThomDatum.SphereFibration.stableEquivalences_sphereLift _ _ (stageSubgroup_le_group j hn)

/-- The step from stage `j` to the next has the same fibre as the step from its model. -/
def stepFibreMap :
    borelFibre ((P.bulkSequence hn).map (homOfLE j.le_succ)) ⟶ borelFibre (σ.stageToNext j hn) :=
  borelFibreSquare (σ.toStageTarget j hn) (𝟙 _)
    ((Category.comp_id _).trans (σ.toStageTarget_comp_stageToNext j hn).symm)

theorem stableEquivalences_stepFibreMap : stableEquivalences (σ.stepFibreMap j hn).hom :=
  fibreMap_mem (congrArg Action.Hom.hom
      ((Category.comp_id _).trans (σ.toStageTarget_comp_stageToNext j hn).symm))
    (σ.borelEquivalences_toStageTarget hn j) fun k => by
    rw [show (𝟙 ((P.bulkSequence hn).obj (j + 1)) : _ ⟶ _).hom = 𝟙 _ from rfl,
      stableHomotopyMap_id]
    exact Function.bijective_id

include σ in
/-- The fibre of a step has no stable homotopy below the bottom degree of its spheres. -/
theorem subsingleton_fibre_step {k : ℤ} (hk : k < (n : ℤ) + j) :
    Subsingleton ((homotopyFibre
      ((P.bulkSpectra hn).map (homOfLE j.le_succ))).StableHomotopyGroup k) := by
  have : Subsingleton
      (((P.stageFibration n j hn).borelSource (σ.stageSymmetry j hn)).V.StableHomotopyGroup k) :=
    (P.stageFibration n j hn).subsingleton_sphereSource
      (by rw [card_stageCoords]; push_cast; omega)
  have : Subsingleton ((borelFibre (σ.stageToNext j hn)).V.StableHomotopyGroup k) :=
    (σ.stableEquivalences_stageLift j hn k).2.subsingleton
  exact (σ.stableEquivalences_stepFibreMap j hn k).1.subsingleton

include σ in
/-- The involution fixes the bottom degree of the fibre of a step. -/
theorem fixed_fibre_step (g : TwoGroup) {k : ℤ} (hk : k = (n : ℤ) + j)
    (c : (borelFibre ((P.bulkSequence hn).map (homOfLE j.le_succ))).V.StableHomotopyGroup k) :
    stableHomotopyMap ((borelFibre ((P.bulkSequence hn).map (homOfLE j.le_succ))).ρ g) k c = c := by
  refine (σ.stableEquivalences_stepFibreMap j hn k).1
    ((stableHomotopyMap_hom_ρ (σ.stepFibreMap j hn) g c).trans ?_)
  obtain ⟨s, hs⟩ := (σ.stableEquivalences_stageLift j hn k).2
    (stableHomotopyMap (σ.stepFibreMap j hn).hom k c)
  rw [← hs, ← stableHomotopyMap_hom_ρ (σ.stageLift j hn) g s,
    (P.stageFibration n j hn).stableHomotopyMap_borelSource (σ.stageSymmetry j hn) g
      (by rw [card_stageCoords]; push_cast; omega) s]

include σ in
/-- The steps after stage `i` compose to maps whose fibres have no stable homotopy below degree
`n + i`. -/
theorem subsingleton_fibre_transition {i : ℕ} (h : i ≤ j) {k : ℤ} (hk : k < (n : ℤ) + i) :
    Subsingleton ((homotopyFibre
      ((P.bulkSpectra hn).map (homOfLE h))).StableHomotopyGroup k) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim (homOfLE (le_refl i)) (𝟙 i), CategoryTheory.Functor.map_id]
    exact subsingleton_stableHomotopy_fibre_id _ k
  | succ j h ih =>
    rw [show homOfLE (h.trans j.le_succ) = homOfLE h ≫ homOfLE j.le_succ from
      Subsingleton.elim _ _, Functor.map_comp]
    exact subsingleton_homotopyFibre_comp _ _ ih (σ.subsingleton_fibre_step j hn (by omega))

include σ in
/-- The fibre of the inclusion of stage `i` has no stable homotopy below degree `n + i`. -/
theorem subsingleton_fibre_inclusion (i : ℕ) {k : ℤ} (hk : k < (n : ℤ) + i) :
    Subsingleton ((homotopyFibre
      (colimitInclusion (P.bulkSpectra hn) i)).StableHomotopyGroup k) :=
  subsingleton_homotopyFibre_colimitInclusion (P.isClosedEmbedding_bulkSpectra hn)
    fun j h => σ.subsingleton_fibre_transition j hn h hk

include σ in
/-- The involution fixes the bottom degree of the fibre of the inclusion of stage one. -/
theorem fixed_fibre_inclusion (g : TwoGroup) {k : ℤ} (hk : k = (n : ℤ) + 1)
    (c : (borelFibre (borelColimitInclusion (P.bulkSequence hn) 1)).V.StableHomotopyGroup k) :
    stableHomotopyMap ((borelFibre (borelColimitInclusion (P.bulkSequence hn) 1)).ρ g) k c = c := by
  let step := (P.bulkSequence hn).map (homOfLE (Nat.le_succ 1))
  have w : step ≫ borelColimitInclusion (P.bulkSequence hn) 2 =
      𝟙 _ ≫ borelColimitInclusion (P.bulkSequence hn) 1 :=
    Action.Hom.ext ((map_comp_colimitInclusion (E := P.bulkSpectra hn) (Nat.le_succ 1)).trans
      (Category.id_comp _).symm)
  have onto : ∀ (φ : (P.bulkSpectra hn).obj 1 ⟶ sequentialColimit (P.bulkSpectra hn))
      (h : step.hom ≫ colimitInclusion (P.bulkSpectra hn) 2 = 𝟙 _ ≫ φ)
      (c : (homotopyFibre φ).StableHomotopyGroup k),
      ∃ d, stableHomotopyMap (fibreMap (𝟙 _) _ h) k d = c := by
    intro φ h c
    obtain rfl : step.hom ≫ colimitInclusion (P.bulkSpectra hn) 2 = φ :=
      h.trans (Category.id_comp _)
    exact exists_fibreMap_eq step.hom _ c
      ((σ.subsingleton_fibre_inclusion hn 2 (k := k) (by omega)).elim _ _)
  obtain ⟨d, rfl⟩ := onto _ (congrArg Action.Hom.hom w) c
  exact (stableHomotopyMap_hom_ρ (borelFibreSquare (𝟙 _) _ w) g d).symm.trans
    (congrArg _ (σ.fixed_fibre_step 1 hn g (by omega) d))

/-- The map from the model of the sphere to the stable spectrum with involution, which the
stabilisation is after the comparison with the model. -/
abbrev sphereToStable :
    (P.sphereFibration n hn).borelTarget (σ.sphereSymmetry hn) ⟶ P.stableReflectionSpectrum hn :=
  σ.sphereToStage hn ≫ borelColimitInclusion (P.bulkSequence hn) 1

/-- The family of spheres in the fibre of the map to the stable spectrum. -/
def sphereToFibre :
    (P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn) ⟶
      borelFibre (σ.sphereToStable hn) :=
  σ.stageLift 0 hn ≫
    borelFibreSquare (φ := σ.stageToNext 0 hn) (𝟙 _) (borelColimitInclusion (P.bulkSequence hn) 1)
      (Category.id_comp _).symm

/-- Over the model the family of spheres is the class of the sphere. -/
theorem sphereToFibre_borelFibreProjection :
    σ.sphereToFibre hn ≫ borelFibreProjection (σ.sphereToStable hn) = σ.sphereClass hn :=
  Action.Hom.ext rfl

/-- The map of the fibre of the map to the stable spectrum to that of the inclusion of stage one. -/
def sphereFibreToStage :
    borelFibre (σ.sphereToStable hn) ⟶ borelFibre (borelColimitInclusion (P.bulkSequence hn) 1) :=
  borelFibreSquare (σ.sphereToStage hn) (𝟙 _) (Category.comp_id _)

/-- A class of the fibre that goes to zero in that of the inclusion comes from the spheres. -/
theorem exists_sphereToFibre_eq {k : ℤ}
    (c : (borelFibre (σ.sphereToStable hn)).V.StableHomotopyGroup k)
    (hc : stableHomotopyMap (σ.sphereFibreToStage hn).hom k c = 0) :
    ∃ s, stableHomotopyMap (σ.sphereToFibre hn).hom k s = c := by
  obtain ⟨d, rfl⟩ := exists_fibreMap_eq (σ.sphereToStage hn).hom
    (borelColimitInclusion (P.bulkSequence hn) 1).hom c hc
  obtain ⟨s, rfl⟩ := (σ.stableEquivalences_stageLift 0 hn k).2 d
  exact ⟨s, congrFun (stableHomotopyMap_comp _ _ k) s⟩

/-- Up to degree `n` the spheres map onto the stable homotopy of the fibre. -/
theorem surjective_sphereToFibre {k : ℤ} (hk : k ≤ n) :
    Function.Surjective (stableHomotopyMap (σ.sphereToFibre hn).hom k) := fun c =>
  σ.exists_sphereToFibre_eq hn c
    ((σ.subsingleton_fibre_inclusion hn 1 (k := k) (by omega)).elim _ _)

/-- The fibre has no stable homotopy below degree `n`. -/
theorem subsingleton_fibre_sphereToStable {k : ℤ} (hk : k < n) :
    Subsingleton ((homotopyFibre (σ.sphereToStable hn).hom).StableHomotopyGroup k) :=
  have : Subsingleton
      (((P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn)).V.StableHomotopyGroup k) :=
    (P.sphereFibration n hn).subsingleton_sphereSource
      (by rw [card_stageCoords]; push_cast; omega)
  (σ.surjective_sphereToFibre hn hk.le).subsingleton

/-- The involution fixes the stable homotopy of the spheres in degree `n`. -/
theorem fixed_sphereSource (g : TwoGroup) {k : ℤ} (hk : k = n)
    (c : ((P.sphereFibration n hn).borelSource
      (σ.sphereSymmetry hn)).V.StableHomotopyGroup k) :
    stableHomotopyMap (((P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn)).ρ g) k c = c :=
  (P.sphereFibration n hn).stableHomotopyMap_borelSource _ g
    (by rw [card_stageCoords]; push_cast; omega) c

/-- The involution fixes the stable homotopy of the fibre in degree `n`. -/
theorem fixed_fibre_sphereToStable (g : TwoGroup) {k : ℤ} (hk : k = n)
    (c : (borelFibre (σ.sphereToStable hn)).V.StableHomotopyGroup k) :
    stableHomotopyMap ((borelFibre (σ.sphereToStable hn)).ρ g) k c = c := by
  obtain ⟨s, rfl⟩ := σ.surjective_sphereToFibre hn hk.le c
  rw [← stableHomotopyMap_hom_ρ (σ.sphereToFibre hn) g s, σ.fixed_sphereSource hn g hk s]

/-- The cone of the map to the stable spectrum has no stable homotopy up to degree `n`. -/
theorem subsingleton_cofibre_sphereToStable {k : ℤ} (hk : k ≤ n) :
    Subsingleton ((borelCofibre (σ.sphereToStable hn)).V.StableHomotopyGroup k) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact subsingleton_cofibre _
    (surjective_of_subsingleton_homotopyFibre _
      (σ.subsingleton_fibre_sphereToStable hn (by omega)))
    (injective_of_subsingleton_homotopyFibre _
      (σ.subsingleton_fibre_sphereToStable hn (by omega)))

/-- A homomorphism from degree `n + 1` of the cone of the map to the stable spectrum to a torsion
free group that the involution negates is zero. -/
theorem hom_cofibre_sphereToStable_eq_zero (g : TwoGroup) {A : Type*} [AddCommGroup A]
    [IsAddTorsionFree A]
    (f : (borelCofibre (σ.sphereToStable hn)).V.StableHomotopyGroup ((n : ℤ) + 1) →+ A)
    (hf : ∀ c, f (stableHomotopyMap ((borelCofibre (σ.sphereToStable hn)).ρ g) _ c) = -f c) :
    f = 0 := by
  refine hom_borelCofibre_eq_zero _ g (fun a ha => ?_) (fun b => ?_) f hf
  · obtain ⟨d, rfl⟩ := exists_fibreProjection_of_map_eq_zero _ a ha
    exact (stableHomotopyMap_hom_ρ (borelFibreProjection (σ.sphereToStable hn)) g d).symm.trans
      (congrArg _ (σ.fixed_fibre_sphereToStable hn g (by omega) d))
  · refine exists_map_eq_of_boundaryHom_eq_zero _ _ ?_
    rw [map_sub, ← boundaryHom_ρ]
    exact sub_eq_zero.2 (σ.fixed_fibre_sphereToStable hn g rfl _)

/-- The cone of the spheres in the fibre has no stable homotopy up to degree `n`. -/
theorem subsingleton_cofibre_sphereToFibre {k : ℤ} (hk : k ≤ n) :
    Subsingleton ((borelCofibre (σ.sphereToFibre hn)).V.StableHomotopyGroup k) :=
  have : Subsingleton (((P.sphereFibration n hn).borelSource
      (σ.sphereSymmetry hn)).V.StableHomotopyGroup (k - (1 : ℕ))) :=
    (P.sphereFibration n hn).subsingleton_sphereSource
      (by rw [card_stageCoords]; push_cast; omega)
  subsingleton_cofibre _ (σ.surjective_sphereToFibre hn hk) (Function.injective_of_subsingleton _)

/-- A homomorphism from degree `n + 1` of the cone of the spheres in the fibre to a torsion free
group that the involution negates is zero. -/
theorem hom_cofibre_sphereToFibre_eq_zero (g : TwoGroup) {A : Type*} [AddCommGroup A]
    [IsAddTorsionFree A]
    (f : (borelCofibre (σ.sphereToFibre hn)).V.StableHomotopyGroup ((n : ℤ) + 1) →+ A)
    (hf : ∀ c, f (stableHomotopyMap ((borelCofibre (σ.sphereToFibre hn)).ρ g) _ c) = -f c) :
    f = 0 := by
  refine hom_borelCofibre_eq_zero _ g (fun a _ => σ.fixed_sphereSource hn g (by omega) a)
    (fun b => σ.exists_sphereToFibre_eq hn _ ?_) f hf
  rw [stableHomotopyMap_sub, stableHomotopyMap_hom_ρ, σ.fixed_fibre_inclusion hn g rfl, sub_self]

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
