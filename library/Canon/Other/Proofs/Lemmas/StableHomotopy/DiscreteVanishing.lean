import Canon.Other.Proofs.Lemmas.StableHomotopy.AndersonDualGroups
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelExactness
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelFractions
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereStabilisation
import Canon.Other.Proofs.Lemmas.StableHomotopy.StabilisationFibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableClassification
import Canon.Other.Proofs.StableHomotopy.DiscreteTheory
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Complex.Basic

/-!
# The bulk of a discrete theory in degree `n + 1`

If the bulk of the restriction of a stable theory `u` composed with `i : Σ^(n+1) IZ(1)^γ → Σ^(n+1) HC`
is trivial, the extension of that bulk to `MTH^β` is a homomorphism of `π_(n+1)` into `ℂ` that the
involution negates and that vanishes on the model of the sphere. It extends to the cone of the map
to `MTH^β`, averaged over the involution, and such homomorphisms are zero. So `u` induces zero in
degree `n + 1`.

## Main statements

* `Canon.StableHomotopy.StableSymmetryType.Splitting.inducedMap_eq_zero_of_bulk_comp_eq_trivial`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum

/-- A class of maps of Borel spectra commutes with the actions on stable homotopy. -/
theorem inducedMap_borelForget_ρ {G : Type} [Group G] [Finite G] {X Y : BorelSpectrum G}
    (u : BorelHomotopyClasses X Y) (g : G) {k : ℤ} (c : X.V.StableHomotopyGroup k) :
    inducedMap (borelForgetClasses.map u) k (stableHomotopyMap (X.ρ g) k c) =
      stableHomotopyMap (Y.ρ g) k (inducedMap (borelForgetClasses.map u) k c) := by
  obtain ⟨X', s, f, hs, hu⟩ := exists_roof u
  have key : ∀ a, inducedMap (borelForgetClasses.map u) k (stableHomotopyMap s.hom k a) =
      stableHomotopyMap f.hom k a := fun a => by
    rw [← inducedMap_Q s.hom, ← inducedMap_Q f.hom, ← borelForgetClasses_map_Q f, ← hu,
      Functor.map_comp, borelForgetClasses_map_Q s]
    exact (inducedMap_comp _ _ k _).symm
  obtain ⟨a, rfl⟩ := (hs k).2 c
  rw [← stableHomotopyMap_hom_ρ, key, key, stableHomotopyMap_hom_ρ]

/-- A homomorphism to `ℂ` negated by an element of order two that vanishes on the image of a map
is zero, when every such homomorphism on the cone of the map is. -/
theorem hom_eq_zero_of_cofibre {G : Type} [Group G] [Finite G] {X Y : BorelSpectrum G} (φ : X ⟶ Y)
    {g : G} (hg : g * g = 1) {k : ℤ} (f : Y.V.StableHomotopyGroup k →+ ℂ)
    (h₀ : ∀ a, f (stableHomotopyMap φ.hom k a) = 0)
    (hf : ∀ c, f (stableHomotopyMap (Y.ρ g) k c) = -f c)
    (hC : ∀ h : (borelCofibre φ).V.StableHomotopyGroup k →+ ℂ,
      (∀ c, h (stableHomotopyMap ((borelCofibre φ).ρ g) k c) = -h c) → h = 0) : f = 0 := by
  let q : Y.V.StableHomotopyGroup k →+ (borelCofibre φ).V.StableHomotopyGroup k :=
    stableHomotopyHom (cofibreInclusion φ.hom) k
  have hq : q.ker ≤ f.ker := fun b hb => by
    obtain ⟨a, rfl⟩ := (exact_map_cofibreInclusion φ.hom k b).1 hb
    exact h₀ a
  let : DivisibleBy ℂ ℤ :=
    { div := fun a n => a / n
      div_zero := fun a => by simp
      div_cancel := fun a hn => by simp [zsmul_eq_mul, mul_div_cancel₀, hn] }
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible ℂ).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift q) (QuotientAddGroup.kerLift_injective q)
    (QuotientAddGroup.lift q.ker f hq)
  have hh' : ∀ b, h (q b) = f b := fun b => DFunLike.congr_fun hh (b : _ ⧸ q.ker)
  let R := stableHomotopyHom ((borelCofibre φ).ρ g) k
  have hR : ∀ c, R (R c) = c := fun c => by
    show stableHomotopyMap _ k (stableHomotopyMap _ k c) = c
    refine (congrFun (stableHomotopyMap_comp _ _ k) c).symm.trans ?_
    rw [← End.mul_def, ← map_mul, hg, map_one]
    exact congrFun (stableHomotopyMap_id (E := (borelCofibre φ).V) k) c
  let h' : (borelCofibre φ).V.StableHomotopyGroup k →+ ℂ :=
    AddMonoidHom.mk' (fun c => (h c - h (R c)) / 2) fun a b => by simp only [map_add]; ring
  have hz : h' = 0 := hC h' fun c => by
    show (h (R c) - h (R (R c))) / 2 = -((h c - h (R c)) / 2)
    rw [hR]; ring
  ext b
  have e := DFunLike.congr_fun hz (q b)
  have hs : R (q b) = q (stableHomotopyMap (Y.ρ g) k b) :=
    (stableHomotopyMap_hom_ρ (borelCofibreInclusion φ) g b).symm
  have : (h (q b) - h (R (q b))) / 2 = 0 := e
  rw [hs, hh', hh', hf] at this
  simpa using this

namespace StableSymmetryType.Splitting

variable {P : StableSymmetryType} {n : ℕ} (hn : 0 < n)
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn)) {J : Spectrum} {H : BorelSpectrum TwoGroup}

/-- A stable theory whose bulk becomes trivial along a real exponential inclusion induces zero in
degree `n + 1`. -/
theorem inducedMap_eq_zero_of_bulk_comp_eq_trivial {i : reflectionTarget J n ⟶ H}
    (hi : IsRealExponentialInclusion i)
    (u : HomotopyClasses P.stableBordismSpectrum (theoryTarget J n))
    (h : HomotopyPullbackClasses.toBulk (σ.stableRestriction hn u) ≫
        (borelEquivalences TwoGroup).Q.map i =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ _))
    (c : P.stableBordismSpectrum.StableHomotopyGroup ((n : ℤ) + 1)) :
    inducedMap u ((n : ℤ) + 1) c = 0 := by
  let Q := (borelEquivalences TwoGroup).Q
  let w : BorelHomotopyClasses (P.stableReflectionSpectrum hn) (reflectionTarget J n) :=
    HomotopyPullbackClasses.toBulk (HomotopyPullbackClasses.ofPositive
      (fun _ _ _ hg => gammaTwistFunctor_map_mem hg)
      (σ.stableSpan_incl_mem_borelEquivalences hn) u)
  have hst : Q.map (σ.sphereToStable hn) ≫ w ≫ Q.map i = Q.map (trivialBorelMap _ _) := by
    have e : Q.map (σ.stabilisation hn).bulk ≫ w ≫ Q.map i = Q.map (trivialBorelMap _ _) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Q.map i) (HomotopyPullbackClasses.toBulk_restrict _ _).symm).trans h)
    have : IsIso (Q.map (σ.toSphereTarget hn)) :=
      MorphismProperty.Q_inverts _ _ (σ.borelEquivalences_toSphereTarget hn)
    refine (cancel_epi (Q.map (σ.toSphereTarget hn))).1 (Eq.trans ?_ (e.trans ?_))
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ w ≫ Q.map i)
        ((Q.map_comp _ _).symm.trans (congrArg Q.map (σ.stabilisation_bulk_eq hn).symm)))
    · exact (comp_Q_trivialBorelMap _).symm
  obtain ⟨-, -, ι, hconj, hinj, hrange⟩ := hi
  let W := inducedHom (borelForgetClasses.map w) ((n : ℤ) + 1)
  let f : (P.stableReflectionSpectrum hn).V.StableHomotopyGroup ((n : ℤ) + 1) →+ ℂ :=
    ι.toAddMonoidHom.comp ((stableHomotopyHom i.hom _).comp W)
  let g : TwoGroup := Multiplicative.ofAdd 1
  have hg : g ≠ 1 := by decide
  have hfz : f = 0 := by
    refine hom_eq_zero_of_cofibre (σ.sphereToStable hn) (g := g) (by decide) f (fun a => ?_)
      (fun c => ?_) fun h' hh' => σ.hom_cofibre_sphereToStable_eq_zero hn g h' hh'
    · refine Eq.trans (congrArg ι ?_) (map_zero ι)
      refine Eq.trans ?_ (stableHomotopyMap_trivialMap (F := H.V) _ a)
      have e := congrArg (fun v : BorelHomotopyClasses ((P.sphereFibration n hn).borelTarget
          (σ.sphereSymmetry hn)) H => inducedMap (borelForgetClasses.map v) ((n : ℤ) + 1) a) hst
      simp only [Functor.map_comp, Q, borelForgetClasses_map_Q] at e
      refine Eq.trans ?_ (e.trans (inducedMap_Q _ _ _))
      exact (inducedMap_Q _ _ _).symm.trans ((inducedMap_comp _ _ _ _).symm.trans
        ((congrArg (inducedMap _ _) (inducedMap_Q _ _ _).symm).trans
          (inducedMap_comp _ _ _ _).symm))
    · show ι (stableHomotopyMap i.hom _ (inducedMap _ _ (stableHomotopyMap _ _ c))) = -f c
      refine (congrArg (fun z => ι (stableHomotopyMap i.hom _ z))
        ((inducedMap_borelForget_ρ w g c).trans
          (stableHomotopyMap_gammaTwist_trivialBorel _ hg _))).trans ?_
      exact (congrArg ι ((stableHomotopyHom i.hom _).map_neg _)).trans (map_neg ι _)
  have hw : ∀ c, W c = 0 := fun c => by
    refine hinj ((DFunLike.congr_fun hfz c).trans ?_)
    exact ((congrArg ι (stableHomotopyMap_zero i.hom _)).trans (map_zero ι)).symm
  have hγ : ∀ a, inducedMap (borelForgetClasses.map (gammaTwistClasses.map u)) ((n : ℤ) + 1) a = 0 :=
    fun a => by
    obtain ⟨b, rfl⟩ := (σ.stableSpan_proj_mem_borelEquivalences hn _).2 a
    refine Eq.trans ?_ (hw (stableHomotopyMap (σ.stableSpan hn).incl.hom _ b))
    show _ = inducedMap _ _ _
    rw [← inducedMap_Q, ← inducedMap_Q]
    refine (inducedMap_comp _ _ _ _).symm.trans (Eq.trans ?_ (inducedMap_comp _ _ _ _))
    refine congrArg (inducedMap · _ b) ?_
    rw [← borelForgetClasses_map_Q, ← borelForgetClasses_map_Q]
    exact (borelForgetClasses.map_comp _ _).symm.trans
      ((congrArg borelForgetClasses.map (σ.incl_toBulk_ofPositive hn u).symm).trans
        (borelForgetClasses.map_comp _ _))
  let e := forgetTwistIso.app (stableEquivalences.Q.obj P.stableBordismSpectrum)
  obtain ⟨a, rfl⟩ := ((stableHomotopyFunctor ((n : ℤ) + 1)).mapIso e).toEquiv.surjective c
  show inducedMap u _ (inducedMap e.hom _ a) = 0
  refine (inducedMap_comp _ _ _ _).symm.trans ?_
  refine (congrArg (inducedMap · _ a) (forgetTwistIso.hom.naturality u).symm).trans ?_
  exact (inducedMap_comp _ _ _ _).trans ((congrArg _ (hγ a)).trans (inducedHom _ _).map_zero)

end StableSymmetryType.Splitting

end StableHomotopy

end Canon

end
