import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionAlgebra
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# Diffeomorphisms of the plane acting on the state spaces

A diffeomorphism of the plane which carries one planar region into another carries the skeins with
zero state vector of the first to those of the second, since times the identity of the height it is
a diffeomorphism of space. So an algebraic equation of a curve in the quotient algebra of one
region holds for its image in that of the other.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

open Skein (thickeningOrientation)
open Skein.Torus (planeManifoldOrientation)

variable (k : ℝ × ℝ → ℝ × ℝ)

/-- A map of the plane times the identity of the height. -/
def spaceLift (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(k (p 0, p 1)).1, (k (p 0, p 1)).2, p 2]

lemma contMDiff_spaceLift {k : ℝ × ℝ → ℝ × ℝ} (hk : ContDiff ℝ ∞ k) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (spaceLift k) := by
  refine ((contDiff_piLp' 2) fun i => ?_).contMDiff
  have h := hk.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)
  fin_cases i
  · exact contDiff_fst.comp h
  · exact contDiff_snd.comp h
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

lemma spaceLift_leftInverse {k l : ℝ × ℝ → ℝ × ℝ} (h : Function.LeftInverse l k) :
    Function.LeftInverse (spaceLift l) (spaceLift k) := fun p => by
  refine PiLp.ext fun i => ?_
  have := h (p 0, p 1)
  fin_cases i <;> simp [spaceLift, this]

variable {k} {l : ℝ × ℝ → ℝ × ℝ} (hk : ContDiff ℝ ∞ k) (hl : ContDiff ℝ ∞ l)
  (hlk : Function.LeftInverse l k) (hkl : Function.RightInverse l k)
  (hko : IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation k)

include hk hl hlk hko in
lemma isOrientationPreserving_spaceLift :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (spaceLift k) := by
  have hb : ∀ p, Function.Bijective (differential (𝓡 3) (𝓡 3) (spaceLift k) p) := fun p =>
    bijective_differential_of_leftInverse ((contMDiff_spaceLift hk).mdifferentiableAt (by simp))
      ((contMDiff_spaceLift hl).mdifferentiableAt (by simp)) (spaceLift_leftInverse hlk)
  let q : (ℝ × ℝ) × openUnitInterval := ((0, 0), ⟨1 / 2, by norm_num, by norm_num⟩)
  have hc : spaceLift k ∘ Skein.PlaneSpin.spaceMap =
      Skein.PlaneSpin.spaceMap ∘ Prod.map k id := by
    funext x
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [spaceLift, Skein.PlaneSpin.spaceMap]
  have hm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞
      (Prod.map k id : (ℝ × ℝ) × openUnitInterval → _) :=
    Skein.contMDiff_thicken hk.contMDiff
  have h1 : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (spaceLift k)
      (Skein.PlaneSpin.spaceMap q) := by
    refine PreservesOrientationAt.of_comp_right
      (Skein.PlaneSpin.isOrientationPreserving_spaceMap q) ?_
      ((contMDiff_spaceLift hk).mdifferentiableAt (by simp))
      (Skein.PlaneSpin.contMDiff_spaceMap.mdifferentiableAt (by simp))
    rw [hc]
    exact (Skein.PlaneSpin.isOrientationPreserving_spaceMap.comp
      (Skein.isOrientationPreserving_thicken hk.contMDiff hko)
      (Skein.PlaneSpin.contMDiff_spaceMap.mdifferentiable (by simp))
      (hm.mdifferentiable (by simp))) q
  exact fun p => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => ((contMDiff_spaceLift hk).of_le (by simp)).contMDiffAt) (fun y _ => hb y)
    (mem_univ _) h1 (mem_univ p)

variable {m n : ℕ} (hmaps : MapsTo k (planarRegion m) (planarRegion n))

/-- The map of planar regions given by a map of the plane. -/
def regionLift (q : planarRegion m) : planarRegion n := ⟨k q, hmaps q.2⟩

include hk in
lemma contMDiff_regionLift : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (regionLift hmaps) := fun q =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ (regionLift hmaps) univ q).1
    ((hk.contMDiff.comp contMDiff_subtype_val) q)

include hlk in
lemma regionLift_injective : Function.Injective (regionLift hmaps) := fun _ _ h =>
  Subtype.ext (hlk.injective (congrArg Subtype.val h :))

include hk hko in
lemma isOrientationPreserving_regionLift :
    IsOrientationPreserving (planeManifoldOrientation.restrict (planarRegion m))
      (planeManifoldOrientation.restrict (planarRegion n)) (regionLift hmaps) := fun q =>
  PreservesOrientationAt.of_comp_left (o'' := planeManifoldOrientation) (g := Subtype.val)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
    ((hko.comp (ManifoldOrientation.isOrientationPreserving_restrict _ _)
      (hk.contMDiff.mdifferentiable (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))) q)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_regionLift hk hmaps).mdifferentiableAt (by simp))

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The map of skein algebras of planar regions given by a diffeomorphism of the plane. -/
def regionAlgHom :
    SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion m)) R A →ₐ[R]
      SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion n)) R A :=
  SkeinAlgebra.inducedMap R A (contMDiff_regionLift hk hmaps) (regionLift_injective hlk hmaps)
    (isOrientationPreserving_regionLift hk hko hmaps)

/-- The lift to space carries the smaller handlebody into the larger one. -/
def handlebodyLift (x : standardHandlebodyUnion [m]) : standardHandlebodyUnion [n] :=
  ⟨spaceLift k x, by
    obtain ⟨hp, hz⟩ := mem_union_singleton.1 x.2
    exact mem_union_singleton.2
      ⟨by simpa [spaceLift] using hmaps hp, by simpa [spaceLift] using hz⟩⟩

include hl hkl in
/-- A skein with zero state vector goes to one with zero state vector. -/
theorem regionAlgHom_mem_regionIdeal
    {a : SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion m)) R A}
    (ha : a ∈ regionIdeal m R A) :
    regionAlgHom hk hlk hko hmaps R A a ∈ regionIdeal n R A := by
  have hu : ContMDiff (𝓡 3) (𝓡 3) ∞ (handlebodyLift hmaps) := fun x =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ (handlebodyLift hmaps) univ x).1
      (((contMDiff_spaceLift hk).comp contMDiff_subtype_val) x)
  have huinj : Function.Injective (handlebodyLift hmaps) := fun x y h =>
    Subtype.ext ((spaceLift_leftInverse hlk).injective (congrArg Subtype.val h :))
  have hso := isOrientationPreserving_spaceLift hk hl hlk hko
  have hlo : IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation l :=
    fun q => by
      have h := hko (l q)
      refine PreservesOrientationAt.of_comp_left (o'' := planeManifoldOrientation) (g := k) h ?_
        (hk.contMDiff.mdifferentiableAt (by simp)) (hl.contMDiff.mdifferentiableAt (by simp))
      rw [hkl.comp_eq_id]
      exact preservesOrientationAt_id q
  have huo : IsOrientationPreserving (standardHandlebodyOrientation [m])
      (standardHandlebodyOrientation [n]) (handlebodyLift hmaps) := fun x =>
    PreservesOrientationAt.of_comp_left (o'' := standardOrientation 3) (g := Subtype.val)
      (isOrientationPreserving_standardHandlebodyOrientation _ _)
      ((hso.comp (isOrientationPreserving_standardHandlebodyOrientation [m])
        ((contMDiff_spaceLift hk).mdifferentiable (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))) x)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hu.mdifferentiableAt (by simp))
  have hmap : ∀ a, regionSkein n R A (regionAlgHom hk hlk hko hmaps R A a) =
      SkeinModule.map R A hu huinj huo (regionSkein m R A a) := fun a => by
    induction a using SkeinAlgebra.induction_on with
    | h0 => simp only [map_zero]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hmk r L =>
      simp only [map_smul]
      refine congrArg (fun x : SkeinModule (standardHandlebodyOrientation [n]) R A => r • x) ?_
      rw [regionAlgHom, SkeinAlgebra.inducedMap_mk, regionSkein_mk, regionSkein_mk,
          SkeinModule.map_mk]
      refine congrArg (SkeinModule.mk _ R A) ?_
      have hf := contMDiff_thickenedRegionMap n
      have hr := contMDiff_regionLift hk hmaps
      rw [FramedLink.map_map (hgf := hf.comp (Skein.contMDiff_thicken hr))
          (hgfinj := (leftInverse_thickenedRegionInv n).injective.comp
            ((regionLift_injective hlk hmaps).prodMap Function.injective_id))
          (hgfimm := injective_mfderiv_comp hf (Skein.contMDiff_thicken hr)
            (isOrientationPreserving_thickenedRegionMap n).injective_mfderiv
            (Skein.isOrientationPreserving_thicken hr
              (isOrientationPreserving_regionLift hk hko hmaps)).injective_mfderiv),
        FramedLink.map_map (hgf := hu.comp (contMDiff_thickenedRegionMap m))
          (hgfinj := huinj.comp (leftInverse_thickenedRegionInv m).injective)
          (hgfimm := injective_mfderiv_comp hu (contMDiff_thickenedRegionMap m)
            huo.injective_mfderiv (isOrientationPreserving_thickenedRegionMap m).injective_mfderiv)]
      refine FramedLink.map_congr L ?_
      funext p
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i <;>
        simp [thickenedRegionMap, handlebodyLift, spaceLift, regionLift,
          Skein.PlaneSpin.domainSpaceMap, Skein.PlaneSpin.spaceMap, Skein.PlaneSpin.domainMap]
  have ha' : regionSkein m R A a ∈ pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [m]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [m]) :=
    (Submodule.Quotient.mk_eq_zero _).1 ha
  refine (mem_regionIdeal n R A).2 ((Submodule.Quotient.mk_eq_zero _).2 ?_)
  rw [hmap a]
  refine mem_pairingRadical.2 fun K hK => ?_
  rw [SkeinModule.unionMap_map]
  exact unionMap_eq_zero_of_shift R A (contMDiff_spaceLift hk) (contMDiff_spaceLift hl) hso
    (isOrientationPreserving_spaceLift hl hk hkl hlo) (spaceLift_leftInverse hlk)
    (spaceLift_leftInverse hkl) rfl _ _ _ _ _ ha'

include hl hkl in
/-- An element integral in the quotient algebra of one region has an image integral in that of
the other. -/
theorem isIntegral_regionAlgHom
    {a : SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion m)) R A}
    (ha : IsIntegral R (Ideal.Quotient.mk (regionIdeal m R A) a)) :
    IsIntegral R (Ideal.Quotient.mk (regionIdeal n R A)
      (regionAlgHom hk hlk hko hmaps R A a)) := by
  let φ : (SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion m)) R A ⧸
        regionIdeal m R A) →ₐ[R]
      SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion n)) R A ⧸ regionIdeal n R A :=
    Ideal.Quotient.liftₐ (regionIdeal m R A)
      ((Ideal.Quotient.mkₐ R (regionIdeal n R A)).comp (regionAlgHom hk hlk hko hmaps R A))
      fun x hx => Ideal.Quotient.eq_zero_iff_mem.2
        (regionAlgHom_mem_regionIdeal hk hl hlk hkl hko hmaps R A hx)
  exact ha.map φ

end Canon.BHMVPlanar
