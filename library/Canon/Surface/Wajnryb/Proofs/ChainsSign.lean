/-
The sign of a continuous locally injective map of the plane into an oriented surface.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Lemmas.Manifold.Orientation.PlanarChartLocalSign
import Canon.Lemmas.Topology.PlanarChartSign

/-!
# The sign of a map of the plane into an oriented surface

A continuous map `G` of the plane into an oriented surface which is injective near a point `z`
carries the orientation of the plane either to that of the surface or to the opposite one.  The
sign `Surface.planeSign o G z` is the local sign of `G` read in the planar chart at `G z`, times
the sign of the orientation there.  It is locally constant, and a homeomorphism of a connected
surface preserves orientation as soon as it keeps the sign of one map at one point.

## Main definitions

* `Surface.planeSign`: the sign.

## Main results

* `Surface.eventually_planeSign_eq`: it is locally constant.
* `Surface.planeSign_comp`: the change under a map of the plane.
* `Surface.planeSign_homeomorph_comp`: the invariance under orientation-preserving
  homeomorphisms.
* `Surface.homeomorphPreserves_of_planeSign_eq`: the criterion.
-/

noncomputable section

open Set Filter Manifold
open scoped Manifold Topology

namespace Surface

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) 1 S']

/-- A fixed orientation of the plane. -/
def planeModelOrientation : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation

/-- The sign with which a map `G` of the plane, injective near `z`, carries the orientation of
the plane to the orientation `o` of a surface. -/
def planeSign (o : Manifold.Orientation (𝓡 2) S) (G : ℂ → S) (z : ℂ) : ℝ :=
  Complex.localSign (planarChart (𝓡 2) (G z) ∘ G) z * o.sign planeModelOrientation (G z)

/-- The sign of an orientation at a point is `1` or `-1`. -/
theorem orientationSign_mul_self (o : Manifold.Orientation (𝓡 2) S) (x : S) :
    o.sign planeModelOrientation x * o.sign planeModelOrientation x = 1 := by
  simp only [Manifold.Orientation.sign]
  split_ifs <;> norm_num

omit [IsManifold (𝓡 2) 1 S] in
/-- Every point lies in the planar chart at it. -/
theorem mem_planarChart_self [IsManifold (𝓡 2) 1 S] (x : S) :
    x ∈ (planarChart (𝓡 2) x).source :=
  mem_planarChart_source.2 ⟨mem_chart_source _ x, BoundarylessManifold.isInteriorPoint⟩

variable {o : Manifold.Orientation (𝓡 2) S} {G G' : ℂ → S} {U : Set ℂ} {z : ℂ}

/-- The sign is `1` or `-1`. -/
theorem planeSign_mul_self : planeSign o G z * planeSign o G z = 1 := by
  rw [planeSign, mul_mul_mul_comm, Complex.localSign_mul_self, orientationSign_mul_self, one_mul]

/-- Maps which agree near a point have the same sign there. -/
theorem planeSign_congr (h : G =ᶠ[𝓝 z] G') : planeSign o G z = planeSign o G' z := by
  rw [planeSign, planeSign, ← h.eq_of_nhds,
    Complex.localSign_congr (h.fun_comp (planarChart (𝓡 2) (G z)))]

/-- The opposite orientation has the opposite sign at every point. -/
theorem orientationSign_neg (o : Manifold.Orientation (𝓡 2) S) (x : S) :
    (-o).sign planeModelOrientation x = -o.sign planeModelOrientation x := by
  classical
  have hne := Module.Ray.ne_neg_self planeModelOrientation
  have key : ∀ w, (if -w = planeModelOrientation then 1 else -1 : ℝ) =
      -(if w = planeModelOrientation then 1 else -1) := fun w => by
    rcases _root_.Orientation.eq_or_eq_neg w planeModelOrientation (Fintype.card_fin _) with
      rfl | rfl
    · rw [if_pos rfl, if_neg fun e => hne e.symm]
    · rw [if_pos (_root_.Orientation.neg_neg_eq _), if_neg fun e => hne e.symm, neg_neg]
  exact key (o.toFun x)

/-- The opposite orientation gives the opposite sign. -/
theorem planeSign_neg : planeSign (-o) G z = -planeSign o G z := by
  rw [planeSign, planeSign, orientationSign_neg, mul_neg]

/-- The sign is locally constant. -/
theorem eventually_planeSign_eq (hU : IsOpen U) (hc : ContinuousOn G U) (hi : InjOn G U)
    (hz : z ∈ U) : ∀ᶠ y in 𝓝 z, planeSign o G y = planeSign o G z := by
  set Φ := planarChart (𝓡 2) (G z)
  set W := U ∩ G ⁻¹' Φ.source
  have hW : IsOpen W := hc.isOpen_inter_preimage hU Φ.open_source
  have hzW : z ∈ W := ⟨hz, mem_planarChart_self _⟩
  have hΦc : ContinuousOn (Φ ∘ G) W :=
    Φ.continuousOn.comp (hc.mono inter_subset_left) fun y hy => hy.2
  have hΦi : InjOn (Φ ∘ G) W := fun a ha b hb h => hi ha.1 hb.1 (Φ.injOn ha.2 hb.2 h)
  have hG : ContinuousAt G z := hc.continuousAt (hU.mem_nhds hz)
  filter_upwards [hW.mem_nhds hzW, Complex.eventually_localSign_eq hW hΦc hΦi hzW,
    hG.eventually (o.eventually_sign_mul_det_pos planeModelOrientation (G z))] with y hy hls hsg
  set Φ' := planarChart (𝓡 2) (G y)
  have hy' : G y ∈ Φ'.source := mem_planarChart_self _
  have hT : Φ (G y) ∈ (Φ.symm.trans Φ').source := ⟨Φ.map_source hy.2, by
    show Φ.symm (Φ (G y)) ∈ Φ'.source
    rwa [Φ.left_inv hy.2]⟩
  have hev : Φ' ∘ G =ᶠ[𝓝 y] (Φ' ∘ Φ.symm) ∘ (Φ ∘ G) := by
    filter_upwards [hW.mem_nhds hy] with w hw
    show Φ' (G w) = Φ' (Φ.symm (Φ (G w)))
    rw [Φ.left_inv hw.2]
  have hcomp : Complex.localSign (Φ' ∘ G) y =
      Complex.localSign (Φ' ∘ Φ.symm) (Φ (G y)) * Complex.localSign (Φ ∘ G) z := by
    rw [Complex.localSign_congr hev, Complex.localSign_comp (g := Φ ∘ G) (k := Φ' ∘ Φ.symm) hW
      hΦc hΦi (Φ.symm.trans Φ').open_source (Φ.symm.trans Φ').continuousOn
      (Φ.symm.trans Φ').injOn hy hT, hls]
    rfl
  have hdet := localSign_planarChart_mul_det_pos (I := 𝓡 2) hy.2 hy'
  have hone := det_tangentCoordChange_mul_det (I := 𝓡 2) (x := G z) (x₀ := G y) (y := G y)
    (mem_planarChart_source.1 hy.2).1 (mem_chart_source _ _)
  have hpos : 0 < Complex.localSign (Φ' ∘ Φ.symm) (Φ (G y)) *
      (o.sign planeModelOrientation (G y) * o.sign planeModelOrientation (G z)) := by
    have := mul_pos hdet hsg
    calc (0 : ℝ) < _ := this
      _ = Complex.localSign (Φ' ∘ Φ.symm) (Φ (G y)) *
          (o.sign planeModelOrientation (G y) * o.sign planeModelOrientation (G z)) := by
        linear_combination (Complex.localSign (Φ' ∘ Φ.symm) (Φ (G y)) *
          (o.sign planeModelOrientation (G y) * o.sign planeModelOrientation (G z))) * hone
  have hunit : Complex.localSign (Φ' ∘ Φ.symm) (Φ (G y)) *
      (o.sign planeModelOrientation (G y) * o.sign planeModelOrientation (G z)) = 1 := by
    rcases Complex.localSign_eq_one_or (Φ' ∘ Φ.symm) (Φ (G y)) with h | h <;>
      rcases mul_self_eq_one_iff.1 (orientationSign_mul_self o (G y)) with h' | h' <;>
      rcases mul_self_eq_one_iff.1 (orientationSign_mul_self o (G z)) with h'' | h'' <;>
      first
      | (norm_num [h, h', h'']; done)
      | (exfalso; norm_num [h, h', h''] at hpos)
  rw [planeSign, planeSign, hcomp]
  linear_combination (Complex.localSign (Φ ∘ G) z * o.sign planeModelOrientation (G z)) * hunit -
    (Complex.localSign (Φ' ∘ Φ.symm) (Φ (G y)) * Complex.localSign (Φ ∘ G) z *
      o.sign planeModelOrientation (G y)) * orientationSign_mul_self o (G z)

/-- The sign is constant on connected sets of points near which the map is injective. -/
theorem planeSign_eq_of_isPreconnected {T : Set ℂ} (hT : IsPreconnected T)
    (hc : Continuous G) (hi : ∀ w ∈ T, ∃ U, IsOpen U ∧ w ∈ U ∧ InjOn G U) {a b : ℂ}
    (ha : a ∈ T) (hb : b ∈ T) : planeSign o G a = planeSign o G b := by
  refine hT.induction₂ (fun p q => planeSign o G p = planeSign o G q) (fun p hp => ?_)
    (fun p q r _ _ _ h1 h2 => h1.trans h2) (fun p q _ _ h => h.symm) ha hb
  obtain ⟨U, hU, hpU, hUi⟩ := hi p hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (eventually_planeSign_eq (o := o) hU hc.continuousOn hUi hpU)] with q hq
  exact hq.symm

/-- Composing with an injective map of the plane multiplies the sign by its local sign. -/
theorem planeSign_comp {A : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hA : ContinuousOn A V)
    (hAi : InjOn A V) (hz : z ∈ V) (hU : IsOpen U) (hc : ContinuousOn G U) (hi : InjOn G U)
    (hAz : A z ∈ U) :
    planeSign o (G ∘ A) z = planeSign o G (A z) * Complex.localSign A z := by
  set Φ := planarChart (𝓡 2) (G (A z))
  have hW : IsOpen (U ∩ G ⁻¹' Φ.source) := hc.isOpen_inter_preimage hU Φ.open_source
  rw [planeSign, planeSign, show planarChart (𝓡 2) ((G ∘ A) z) ∘ G ∘ A = (Φ ∘ G) ∘ A from rfl,
    Complex.localSign_comp hV hA hAi hW (Φ.continuousOn.comp (hc.mono inter_subset_left)
      fun y hy => hy.2) (fun a ha b hb h => hi ha.1 hb.1 (Φ.injOn ha.2 hb.2 h)) hz
      ⟨hAz, mem_planarChart_self _⟩]
  show _ * o.sign planeModelOrientation (G (A z)) = _
  exact mul_right_comm _ _ _

/-- A homeomorphism which preserves orientation keeps the sign. -/
theorem planeSign_homeomorph_comp {o' : Manifold.Orientation (𝓡 2) S'} {h : S ≃ₜ S'}
    (hh : o.HomeomorphPreserves o' h) (hU : IsOpen U) (hc : ContinuousOn G U) (hi : InjOn G U)
    (hz : z ∈ U) : planeSign o' (h ∘ G) z = planeSign o G z := by
  set Φ := planarChart (𝓡 2) (G z)
  set Ψ := planarChart (𝓡 2) (h (G z))
  have hW : IsOpen (U ∩ G ⁻¹' Φ.source) := hc.isOpen_inter_preimage hU Φ.open_source
  have hzW : z ∈ U ∩ G ⁻¹' Φ.source := ⟨hz, mem_planarChart_self _⟩
  have hev : Ψ ∘ h ∘ G =ᶠ[𝓝 z] (Ψ ∘ h ∘ Φ.symm) ∘ (Φ ∘ G) := by
    filter_upwards [hW.mem_nhds hzW] with w hw
    show Ψ (h (G w)) = Ψ (h (Φ.symm (Φ (G w))))
    rw [Φ.left_inv hw.2]
  rw [planeSign, planeSign, show planarChart (𝓡 2) ((h ∘ G) z) ∘ h ∘ G = Ψ ∘ h ∘ G from rfl,
    Complex.localSign_congr hev, Complex.localSign_comp hW
      (Φ.continuousOn.comp (hc.mono inter_subset_left) fun y hy => hy.2)
      (fun a ha b hb e => hi ha.1 hb.1 (Φ.injOn ha.2 hb.2 e))
      (OpenPartialHomeomorph.isOpen_planarDom h.continuous)
      (OpenPartialHomeomorph.continuousOn_planarRead h.continuous)
      (OpenPartialHomeomorph.injOn_planarRead h.injective) hzW
      (OpenPartialHomeomorph.mem_planarDom (mem_planarChart_self (G z))
        (mem_planarChart_self (h (G z))))]
  rw [show (Φ ∘ G) z = Φ (G z) from rfl,
    Manifold.Orientation.localSign_planarChart_eq hh planeModelOrientation (G z)]
  show _ * o'.sign planeModelOrientation (h (G z)) = _
  linear_combination (Complex.localSign (Φ ∘ G) z * o.sign planeModelOrientation (G z)) *
    orientationSign_mul_self o' (h (G z))

/-- A homeomorphism of connected surfaces which keeps the sign of one map at one point preserves
orientation. -/
theorem homeomorphPreserves_of_planeSign_eq [ConnectedSpace S]
    {o' : Manifold.Orientation (𝓡 2) S'} {h : S ≃ₜ S'} (hU : IsOpen U) (hc : ContinuousOn G U)
    (hi : InjOn G U) (hz : z ∈ U) (he : planeSign o' (h ∘ G) z = planeSign o G z) :
    o.HomeomorphPreserves o' h := by
  refine (o.homeomorphPreserves_or_neg o' h).resolve_right fun hn => ?_
  have h1 := planeSign_homeomorph_comp hn hU hc hi hz
  rw [planeSign_neg, he] at h1
  have h2 := planeSign_mul_self (o := o) (G := G) (z := z)
  nlinarith

end Surface
