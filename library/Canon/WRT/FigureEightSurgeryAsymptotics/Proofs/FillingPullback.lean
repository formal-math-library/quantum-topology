/-
Deformed gauges from the surgeries on the figure-eight knot.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.LiftHolonomy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.TubeLift
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.ComplementSlope
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.ComplementStructure
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.FillingMap
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripFilling
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.SurgeryLoops

/-!
# The pull back from a surgery

The complement of the knot maps into the surgery of slope `p` off the new solid torus.  The lift
of this map to hyperbolic space is equivariant for a homomorphism of the group of the complement
onto that of a positive structure of the surgery, which kills the slope.  So every gauge of the
surgery has, up to periods, the integral of a deformed gauge at the filling parameter.

## Main results

* `WRT.FigureEightAsymptotics.exists_isStripGauge_of_isSurgery`: the pull back.
-/

noncomputable section

open Set Metric MeasureTheory Topology
open scoped Manifold ContDiff MatrixGroups Real

namespace WRT.FigureEightAsymptotics

open Hyperbolic Hyperbolic.CoordinateModels
open Canon.UpperHalfSpace3.FigureEight (toGroup cuspShift)
open Canon.UpperHalfSpace3.FigureEight.Surgery (strip meridian)
open VolumeConjecture.Expansion

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The pull back**: every gauge of a smooth positive structure on the surgery has, up to
periods, the integral of a deformed gauge at the filling parameter, with `p U + W = 0`. -/
theorem exists_isStripGauge_of_isSurgery (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) (hp : 5 ≤ |p|)
    {S : CompleteStructure M} (hS : S.IsPositive oM)
    (hSs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S.proj (logChart x))
    {F : Set UpperHalfSpace} (hF : IsFundamentalDomain complementGroup F)
    {g : UpperHalfSpace → SL(2, ℂ)} (hg : S.IsGauge g) {F' : Set UpperHalfSpace}
    (hF' : IsFundamentalDomain S.Γ F') :
    ∃ v ∈ strip, ∃ (a : ℤ) (g' : UpperHalfSpace → SL(2, ℂ)),
      -(p : ℂ) * meridian v + 2 * v = 2 * π * Complex.I ∧
      IsStripGauge v (meridianPeriod a v) (longitudePeriod (-p * a) v) g' ∧
      chernSimonsIntegral g F' - chernSimonsIntegral g' F ∈ periodGroup := by
  obtain ⟨S₀, hΓ, hpos, hsm, -⟩ := exists_isPositive_complementGroup hK
  obtain ⟨T, g₁, γ, ι, hfr, hvia, hιg, hιs, hιo, hιinj, -, hιimg, hιend⟩ := exists_fillingMap hM
  have := S.t2Space_and_secondCountableTopology.1
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hK0 : ∀ x : K.complement,
      (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ K.carrier := fun x => x.2
  let f : C(K.complement, M) :=
    ⟨fun x => ι x, hιs.continuousOn.comp_continuous continuous_subtype_val hK0⟩
  have hιf : ∀ x : K.complement,
      (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ T 0 '' (univ ×ˢ ball 0 2) → f x = g₁ x :=
    fun x hx => hιg x fun i t w hw he => hx
      ⟨(t, w), ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, by rw [Subsingleton.elim (0 : Fin 1) i, he]⟩
  -- the lift and its homomorphism
  obtain ⟨q₀, hq₀⟩ := S.proj_surj (f (S₀.proj (UpperHalfSpace.mk 0 1 one_pos)))
  obtain ⟨D, -, hDl⟩ := VolumeConjecture.Expansion.exists_lift (S₀ := S₀) f hq₀
  obtain ⟨ρ₀, hρ₀⟩ := exists_monoidHom_of_lift D.continuous hDl
  have hρ₀s : Function.Surjective ρ₀ := by
    refine surjective_of_lift D.continuous hDl hρ₀
      (x₀ := S₀.proj (UpperHalfSpace.mk 0 1 one_pos)) fun b => ?_
    obtain ⟨a, ha⟩ := surjective_map_of_eqOn hvia f hιf _
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b))
    induction a using Quotient.inductionOn with
    | _ a => exact ⟨a, Path.Homotopic.Quotient.eq.1 ha⟩
  let e : complementGroup ≃* S₀.Γ := MulEquiv.subgroupCongr hΓ.symm
  set ρ : complementGroup →* S.Γ := ρ₀.comp e.toMonoidHom
  have hρ : Function.Surjective ρ := hρ₀s.comp e.surjective
  -- the slope bounds a disc
  have hkill : ρ (otherElement.symm (toGroup (cuspShift p (-1)))) = 1 := by
    obtain ⟨q, x, hx, P, hP⟩ := exists_slopeLoop hΓ hpos hsm T (hfr 0)
    have hx1 : ρ x = 1 :=
      eq_one_of_lift_of_nullhomotopic D.continuous hDl hρ₀ P
        (b := (Path.cast (P.map S₀.proj_isQuotientCoveringMap.isCoveringMap.continuous) rfl
          (S₀.proj_apply_of_mem (hΓ.symm ▸ x.2) q).symm).map f.continuous) (fun t => rfl)
        (map_parallel_homotopic_refl hvia f hιf _ fun t => hP t)
    rcases hx with rfl | rfl
    · exact hx1
    · rwa [map_inv, inv_eq_one] at hx1
  -- the map in coordinates
  have hFs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => ι (S₀.proj (logChart x)) :=
    fun x => (hιs.contMDiffAt (K.complement.2.mem_nhds (hK0 (S₀.proj (logChart x))))).comp x
      ((contMDiff_subtype_val.comp hsm) x)
  have hFo : (Manifold.Orientation.euclidean 3).Preserves oM
      fun x => ι (S₀.proj (logChart x)) := by
    intro x
    refine Manifold.Orientation.PreservesAt.comp (hιo _ (hK0 _))
      (Manifold.Orientation.PreservesAt.comp
        ((Manifold.Orientation.preserves_iff_forall_preservesAt.1
          (Manifold.Orientation.restrictOpens_preserves _ K.complement)) _) (hpos x)
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((hsm x).mdifferentiableAt (by simp)))
      ((hιs.contMDiffAt (K.complement.2.mem_nhds (hK0 _))).mdifferentiableAt (by simp))
      (((contMDiff_subtype_val.comp hsm) x).mdifferentiableAt (by simp))
  obtain ⟨hD, hdet⟩ := contDiffOn_mapCoords_det_pos (F := fun q => ι (S₀.proj q)) hS hSs hFs hFo
    D.continuous hDl
  have hFsep : ∀ q q', ι (S₀.proj q) = ι (S₀.proj q') → ∃ x : complementGroup, x • q = q' := by
    intro q q' h
    obtain ⟨δ, hδ, he⟩ := S₀.proj_eq_iff_exists_mem.1 (Subtype.ext (hιinj (hK0 _) (hK0 _) h))
    exact ⟨⟨δ, hΓ ▸ hδ⟩, he⟩
  -- the new solid torus
  obtain ⟨-, -, -, hγ, -⟩ := id hvia
  have hQ : (⋃ i, range (γ i)) = range (γ 0) :=
    Subset.antisymm (iUnion_subset fun i => by rw [Subsingleton.elim i 0])
      (subset_iUnion (fun i => range (γ i)) 0)
  obtain ⟨C, A, hC, hsep, hcov, himg⟩ :=
    exists_tubeLift S (hγ 0).continuous (hγ 0).injective
  refine exists_isStripGauge_of_fillingMap hK hM hp hρ hkill hD hdet
    (fun x q => hρ₀ (e x) q) (exists_smul_eq_of_lift hDl hFsep) hC hsep (fun q hq => hcov q ?_)
    (fun O hO hCO => ?_) hF hg hF'
  · rw [← hQ, ← compl_compl (⋃ i, range (γ i)), ← hιimg]
    rintro ⟨x, hx, hxq⟩
    obtain ⟨q', hq'⟩ := S₀.proj_surj ⟨x, hx⟩
    exact proj_notMem_range_of_lift (F := fun q => ι (S₀.proj q)) hDl hq
      ⟨q', (congrArg (fun y : K.complement => ι y) hq').trans hxq⟩
  · obtain ⟨ε, hε, hεW⟩ := hιend (S.proj '' O) (S.proj_isOpenMap O hO)
      (by rw [hQ, ← himg]; exact image_mono hCO)
    obtain ⟨T₁, hT₁⟩ := exists_forall_lt_t_mem_tube T S₀ (one_ne_zero (α := ℂ))
      (m := e (otherElement.symm (toGroup (cuspShift 1 0))))
      (fun q => (otherElement_symm_cuspShift_smul 1 0 q).trans (UpperHalfSpace.ext
        (by simp [UpperHalfSpace.shift]) (by simp [UpperHalfSpace.shift]))) hε
    refine ⟨T₁, fun q hq => ?_⟩
    obtain ⟨i, t, w, hw, hwε, he⟩ := hT₁ q hq
    obtain ⟨o, ho, hoD⟩ := hεW i t w hw hwε
    obtain ⟨δ, hδ, hδD⟩ := S.proj_eq_iff_exists_mem.1
      (show S.proj (D q) = S.proj o by rw [hDl, hoD, he]; rfl)
    exact ⟨⟨δ, hδ⟩, by rw [← hδD] at ho; exact ho⟩

end WRT.FigureEightAsymptotics

end
