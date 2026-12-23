import Canon.Other.Proofs.Lemmas.StableHomotopy.AndersonDualExists
import Canon.Other.Proofs.Lemmas.StableHomotopy.AndersonDualGroups
import Canon.Other.Proofs.Lemmas.StableHomotopy.BordismFiniteness
import Canon.Other.Proofs.Lemmas.StableHomotopy.CanonicalSplitting
import Canon.Other.Proofs.Lemmas.StableHomotopy.ComplexCharacters
import Canon.Other.Proofs.Lemmas.StableHomotopy.DiscreteClasses
import Canon.Other.Proofs.Lemmas.StableHomotopy.DiscreteVanishing
import Canon.Other.Proofs.Lemmas.StableHomotopy.PositiveTypeP
import Canon.Other.Proofs.Lemmas.StableHomotopy.RealExponential
import Canon.Other.Proofs.Lemmas.StableHomotopy.RestrictionBijection
import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanUniqueness
import Canon.Other.Proofs.Lemmas.StableHomotopy.StabilisationFibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableClassification
import Canon.Other.Proofs.Lemmas.StableHomotopy.TorsionDiscrete
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistDetermined
import Canon.Other.Proofs.StableHomotopy.SpherePartition

/-!
# The stable restriction to `IZ(1)` is bijective

Into the Anderson dual of the sphere, restriction along the stabilisation is a bijection onto the
theories of Type P, so the stable restriction is one onto the reflection positive theories, and it
takes the torsion classes onto the discrete theories.
-/

noncomputable section

namespace Canon.StableHomotopy.StableSymmetryType.Splitting

open CategoryTheory

variable {P : StableSymmetryType} {n : ℕ} (hn : 0 < n)
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn)) {J : Spectrum}

/-- Restriction along the stabilisation into the twist of `IZ(1)` is a bijection onto the theories
of Type P. -/
theorem bijOn_restriction_isTypeP_of_isAndersonDual (hJ : IsAndersonDual J) : Set.BijOn
    (fun u : BorelHomotopyClasses (P.stableReflectionSpectrum hn)
        (gammaTwist (trivialBorel TwoGroup (J.shift (n + 1)))) =>
      (borelEquivalences TwoGroup).Q.map (σ.stabilisation hn).bulk ≫ u)
    Set.univ {F | σ.IsTypeP hn F} := by
  obtain ⟨g, hg⟩ : ∃ g : TwoGroup, g ≠ 1 := exists_ne 1
  have hneg : ∀ c, Spectrum.stableHomotopyMap
      ((gammaTwist (trivialBorel TwoGroup (J.shift (n + 1)))).ρ g) ((n : ℤ) + 1) c = -c :=
    fun c => stableHomotopyMap_gammaTwist_trivialBorel _ hg c
  have : IsAddTorsionFree ((gammaTwist (trivialBorel TwoGroup
      (J.shift (n + 1)))).V.StableHomotopyGroup ((n + 1 : ℕ) : ℤ)) :=
    hJ.isAddTorsionFree_gammaTwist n
  have hφ := bijOn_comp_of_conditions (σ.sphereToStable hn) (σ.sphereToFibre hn) (m := n + 1)
    (T := gammaTwist (trivialBorel TwoGroup (J.shift (n + 1))))
    (fun k hk => hJ.subsingleton_gammaTwist (by omega))
    (fun k hk => σ.subsingleton_cofibre_sphereToStable hn (by omega))
    (fun f hf => σ.hom_cofibre_sphereToStable_eq_zero hn g f fun c => (hf g c).trans (hneg _))
    (fun k hk => σ.subsingleton_cofibre_sphereToFibre hn (by omega))
    (fun f hf => σ.hom_cofibre_sphereToFibre_eq_zero hn g f fun c => (hf g c).trans (hneg _))
  rw [σ.sphereToFibre_borelFibreProjection] at hφ
  let e := σ.sphereTargetIso hn
  have hbulk : ∀ u : BorelHomotopyClasses (P.stableReflectionSpectrum hn)
      (gammaTwist (trivialBorel TwoGroup (J.shift (n + 1)))),
      (borelEquivalences TwoGroup).Q.map (σ.stabilisation hn).bulk ≫ u =
        e.hom ≫ (borelEquivalences TwoGroup).Q.map (σ.sphereToStable hn) ≫ u := fun u =>
    (congrArg (· ≫ u) ((congrArg _ (σ.stabilisation_bulk_eq hn)).trans
      (Functor.map_comp _ _ _))).trans (Category.assoc _ _ _)
  refine ⟨fun u _ => σ.isTypeP_stabilisation hn u, fun u _ v _ h => ?_, fun F hF => ?_⟩
  · exact hφ.injOn trivial trivial ((cancel_epi e.hom).1 ((hbulk u).symm.trans (h.trans (hbulk v))))
  · obtain ⟨u, hu, hu'⟩ := hφ.surjOn (show e.inv ≫ F ∈ _ from hF)
    exact ⟨u, hu, (hbulk u).trans ((congrArg (e.hom ≫ ·) hu').trans (e.hom_inv_id_assoc F))⟩

/-- Stable theories into `IZ(1)` are the reflection positive theories. -/
theorem bijective_stableRestriction_of_isAndersonDual (h₁ : n = 1 → P.HasTimeReversal)
    (hJ : IsAndersonDual J) : Function.Bijective (σ.stableRestriction hn (J := J)) := by
  have h733 := σ.bijOn_restriction_isTypeP_of_isAndersonDual hn hJ
  refine ⟨σ.injective_stableRestriction hn fun u u' h => h733.injOn trivial trivial h,
    σ.surjective_stableRestriction hn (fun v hv => ?_) (σ.isTypeP_toBulk hn hJ h₁)
      (σ.eq_of_forget_of_restrict h₁ hJ)
      (fun _ _ hb hp => σ.eq_of_toBulk_eq_of_toPositive_eq h₁ hJ hb hp)⟩
  obtain ⟨w, -, hw⟩ := h733.surjOn hv
  exact ⟨w, hw⟩

/-- The torsion classes restrict onto the deformation classes of discrete theories. -/
theorem image_isTorsionClass_eq_discrete (h₁ : n = 1 → P.HasTimeReversal) (hJ : IsAndersonDual J)
    {H : BorelSpectrum TwoGroup} (i : gammaTwist (trivialBorel TwoGroup (J.shift (n + 1))) ⟶ H)
    (hi : IsRealExponentialInclusion i) :
    σ.stableRestriction hn '' {u | IsTorsionClass u} = deformationClassesOfDiscreteTheories i := by
  have hb := σ.bijective_stableRestriction_of_isAndersonDual hn h₁ hJ
  refine Set.ext fun x => ?_
  obtain ⟨u, rfl⟩ := hb.2 x
  rw [hb.1.mem_set_image]
  refine Iff.trans ⟨fun hu => ?_, fun h => ?_⟩ (exists_borelFibre_lift_iff i _).symm
  · exact σ.forgetPositivity_stableRestriction_comp_eq_trivial hn hu i hi.bijective_nsmul
  · exact hJ.isTorsionClass_of_inducedMap_eq_zero
      (fun k hk c => (exists_nsmul_stem_eq_zero hk).imp fun _ he => ⟨he.1, he.2 c⟩)
      (fun χ => (P.fgUpToExponent_stableBordismSpectrum n).exists_exp_eq_pow χ) u
      (σ.inducedMap_eq_zero_of_bulk_comp_eq_trivial hn hi u h)

end Canon.StableHomotopy.StableSymmetryType.Splitting

end
