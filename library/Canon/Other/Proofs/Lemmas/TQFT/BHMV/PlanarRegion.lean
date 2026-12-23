import Canon.Other.Proofs.Lemmas.Skein.TraceMap.PlanarDomainSpin
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action

/-!
# The standard handlebody as a thickened planar region

The open standard handlebody of genus `g` is a thickened disc with `g` holes, the holes centred on
the first axis of the plane. So every vector of its state space comes from a skein of the
thickening of this planar region.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

open Skein (thickeningOrientation)
open Skein.Torus (planeManifoldOrientation)
open Skein.PlaneSpin (domainSpaceMap contMDiff_domainSpaceMap domainSpaceMap_injective
  isOrientationPreserving_domainSpaceMap)

/-- The open disc with `g` round holes centred on the first axis. -/
def planarRegion (g : ℕ) : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{q | q.1 ^ 2 + q.2 ^ 2 < (3 * g + 2) ^ 2} ∩
      ⋂ i : Fin g, {q | 1 < (q.1 - 3 * ((i : ℝ) + 1)) ^ 2 + q.2 ^ 2},
    (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop))⟩

lemma mem_planarRegion {g : ℕ} {q : ℝ × ℝ} :
    q ∈ planarRegion g ↔ q.1 ^ 2 + q.2 ^ 2 < (3 * g + 2) ^ 2 ∧
      ∀ i : Fin g, 1 < (q.1 - 3 * ((i : ℝ) + 1)) ^ 2 + q.2 ^ 2 := by
  simp [planarRegion]

/-- Membership in the handlebody of genus `g` is membership of the plane coordinates in the
region and of the height in the open unit interval. -/
lemma mem_union_singleton {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ standardHandlebodyUnion [g] ↔ (p 0, p 1) ∈ planarRegion g ∧ p 2 ∈ Ioo (0 : ℝ) 1 := by
  rw [mem_standardHandlebodyUnion, mem_planarRegion]
  have hd : ‖planeCoord p‖ < 3 * g + 2 ↔ p 0 ^ 2 + p 1 ^ 2 < (3 * g + 2 : ℝ) ^ 2 := by
    rw [planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by positivity)]
  have hh : ∀ i : Fin g, 1 < ‖planeCoord p - 3 * ((i : ℂ) + 1)‖ ↔
      1 < (p 0 - 3 * ((i : ℝ) + 1)) ^ 2 + p 1 ^ 2 := fun i => by
    rw [planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq, Real.lt_sqrt zero_le_one]
    simp
  constructor
  · rintro ⟨⟨k, hk⟩, h1, h2, h3⟩
    obtain rfl : k = 0 := by simpa using hk
    exact ⟨⟨hd.1 (by simpa using h1), fun i => (hh i).1 (h2 i)⟩, by simpa using h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨0, by simp⟩, by simpa using hd.2 h1, fun i => (hh i).2 (h2 i), by simpa using h3⟩

variable (g : ℕ)

/-- The thickened region as the open standard handlebody. -/
def thickenedRegionMap (p : planarRegion g × openUnitInterval) : standardHandlebodyUnion [g] :=
  ⟨domainSpaceMap p, mem_union_singleton.2
    ⟨by simp [domainSpaceMap, Skein.PlaneSpin.spaceMap, Skein.PlaneSpin.domainMap, p.1.2],
      by simp [domainSpaceMap, Skein.PlaneSpin.spaceMap, Skein.PlaneSpin.domainMap]⟩⟩

/-- The plane coordinates and the height of a point of the handlebody. -/
def thickenedRegionInv (x : standardHandlebodyUnion [g]) : planarRegion g × openUnitInterval :=
  (⟨(x.1 0, x.1 1), (mem_union_singleton.1 x.2).1⟩, ⟨x.1 2, (mem_union_singleton.1 x.2).2⟩)

lemma leftInverse_thickenedRegionInv :
    Function.LeftInverse (thickenedRegionInv g) (thickenedRegionMap g) := fun p => by
  refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext ?_) <;>
    simp [thickenedRegionInv, thickenedRegionMap, domainSpaceMap, Skein.PlaneSpin.spaceMap,
      Skein.PlaneSpin.domainMap]

lemma rightInverse_thickenedRegionInv :
    Function.RightInverse (thickenedRegionInv g) (thickenedRegionMap g) := fun x => by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k <;>
    simp [thickenedRegionInv, thickenedRegionMap, domainSpaceMap, Skein.PlaneSpin.spaceMap,
      Skein.PlaneSpin.domainMap]

lemma contMDiff_thickenedRegionMap :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) ∞ (thickenedRegionMap g) :=
  fun p => (ContMDiffWithinAt.subtypeVal_comp_iff _ (thickenedRegionMap g) univ p).1
    (contMDiff_domainSpaceMap p)

lemma contMDiff_thickenedRegionInv :
    ContMDiff (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ (thickenedRegionInv g) := by
  have h : ∀ k : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      fun x : standardHandlebodyUnion [g] => x.1 k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp contMDiff_subtype_val
  refine ContMDiff.prodMk (fun x => ?_) fun x => ?_
  · exact (ContMDiffWithinAt.subtypeVal_comp_iff _ (fun y => (thickenedRegionInv g y).1) univ x).1
      ((h 0).prodMk_space (h 1) x)
  · exact (ContMDiffWithinAt.subtypeVal_comp_iff _ (fun y => (thickenedRegionInv g y).2) univ x).1
      (h 2 x)

lemma isOrientationPreserving_thickenedRegionMap :
    IsOrientationPreserving (thickeningOrientation (planeManifoldOrientation.restrict _))
      (standardHandlebodyOrientation [g]) (thickenedRegionMap g) := fun p =>
  PreservesOrientationAt.of_comp_left
    (o'' := standardOrientation 3) (g := Subtype.val)
    (isOrientationPreserving_standardHandlebodyOrientation [g] _)
    (isOrientationPreserving_domainSpaceMap p)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_thickenedRegionMap g).mdifferentiableAt (by simp))

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The state vector of a skein of the thickened region. -/
def regionVector :
    SkeinModule (thickeningOrientation (planeManifoldOrientation.restrict (planarRegion g))) R A
      →ₗ[R] bhmvStateSpace R A [g] :=
  (Submodule.mkQ _).comp (SkeinModule.map R A (contMDiff_thickenedRegionMap g)
    (leftInverse_thickenedRegionInv g).injective (isOrientationPreserving_thickenedRegionMap g))

/-- Every vector of the state space of a handlebody comes from the thickened planar region. -/
lemma regionVector_surjective : Function.Surjective (regionVector g R A) := by
  rw [regionVector, LinearMap.coe_comp]
  refine (Submodule.mkQ_surjective _).comp fun x => ?_
  refine SkeinModule.induction_on (P := fun x => ∃ a, SkeinModule.map R A _ _ _ a = x) x
    ⟨0, map_zero _⟩ (fun r L => ?_)
    fun y z hy hz => ?_
  swap
  · obtain ⟨y', rfl⟩ := hy
    obtain ⟨z', rfl⟩ := hz
    exact ⟨y' + z', map_add _ _ _⟩
  have himm : ∀ y : standardHandlebodyUnion [g], Function.Injective
      (mfderiv (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (thickenedRegionInv g) y) :=
      fun y => by
    refine Function.Injective.of_comp (f := mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3)
      (thickenedRegionMap g) (thickenedRegionInv g y)) ?_
    have h := mfderiv_comp y ((contMDiff_thickenedRegionMap g).mdifferentiableAt (by simp))
      ((contMDiff_thickenedRegionInv g).mdifferentiableAt (by simp))
    rw [(rightInverse_thickenedRegionInv g).comp_eq_id, mfderiv_id] at h
    intro a b e
    exact (DFunLike.congr_fun h a).trans (e.trans (DFunLike.congr_fun h b).symm)
  refine ⟨r • SkeinModule.mk _ R A (L.map (contMDiff_thickenedRegionInv g)
    (rightInverse_thickenedRegionInv g).injective himm), ?_⟩
  rw [map_smul, SkeinModule.map_mk,
    FramedLink.map_map (hgf := (contMDiff_thickenedRegionMap g).comp
      (contMDiff_thickenedRegionInv g))
      (hgfinj := (leftInverse_thickenedRegionInv g).injective.comp
        (rightInverse_thickenedRegionInv g).injective)
      (hgfimm := injective_mfderiv_comp (contMDiff_thickenedRegionMap g)
        (contMDiff_thickenedRegionInv g)
        (isOrientationPreserving_thickenedRegionMap g).injective_mfderiv himm)]
  refine congrArg (fun K => r • SkeinModule.mk _ R A K) ?_
  rw [FramedLink.map_congr L (rightInverse_thickenedRegionInv g).comp_eq_id
    (hf' := contMDiff_id) (hinj' := Function.injective_id)
    (himm' := fun y => by rw [mfderiv_id]; exact Function.injective_id)]
  exact L.map_id_eq

end Canon.BHMVPlanar
