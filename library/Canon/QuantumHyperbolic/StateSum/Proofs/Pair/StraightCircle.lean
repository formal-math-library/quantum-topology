/-
Straight sets are carried by local diffeomorphisms; straight circles in space have smooth tubes.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Skein.Marked.Sweep.PeriodicCover
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Canon.Lemmas.Knot.TubeExistence
import Canon.QuantumHyperbolic.StateSum.Proofs.StraightLink

/-!
# Straight circles in space

A set that is straight in a smooth 3-manifold stays straight under a map that is injective near it
and a local diffeomorphism at its points.  A straight circle of space is the core of a smooth open
solid torus in any given neighbourhood of it.

Route: the axis charts are slice data, so the circle is a closed 1-manifold; a periodic
parametrisation of it is a knot of space, whose tubular neighbourhood is squeezed.

## Main results

* `QuantumHyperbolic.IsStraightLink.inter_isOpen`
* `QuantumHyperbolic.IsStraightLink.image`
* `QuantumHyperbolic.IsStraightLink.exists_openTube`
-/

noncomputable section

open Set Function Topology Metric OpenPartialHomeomorph
open scoped Manifold ContDiff

namespace QuantumHyperbolic

/-- Euclidean 3-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The Euclidean line. -/
private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  [TopologicalSpace N] [ChartedSpace E3 N] {L : Set M}

/-- The part of a straight set in an open set is straight. -/
theorem IsStraightLink.inter_isOpen (hL : IsStraightLink L) {O : Set M} (hO : IsOpen O) :
    IsStraightLink (L ∩ O) := by
  intro p hp
  obtain ⟨c, hc, hc', hpc, h0, h1, hcL⟩ := hL p hp.1
  exact ⟨c.restrOpen O hO, hc.mono inter_subset_left, hc'.mono inter_subset_left, ⟨hpc, hp.2⟩,
    h0, h1, fun q hq => (and_iff_left hq.2).trans (hcL q hq.1)⟩

/-- A straight set stays straight under a map that is injective near it and a local
diffeomorphism at each of its points. -/
theorem IsStraightLink.image (hL : IsStraightLink L) {g : M → N} {O : Set M} (hO : IsOpen O)
    (hLO : L ⊆ O) (hg : InjOn g O) (hgl : ∀ p ∈ L, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g p) :
    IsStraightLink (g '' L) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨c, hc, hc', hpc, h0, h1, hcL⟩ := hL p hp
  obtain ⟨Φ, hpΦ, hΦ⟩ := hgl p hp
  let Φ₀ : OpenPartialHomeomorph M N := Φ.toOpenPartialHomeomorph.restrOpen O hO
  have hback : Φ₀.symm (g p) = p := by
    rw [hΦ hpΦ]
    exact Φ₀.left_inv ⟨hpΦ, hLO hp⟩
  have hmem : g p ∈ Φ₀.target := hΦ hpΦ ▸ Φ₀.map_source ⟨hpΦ, hLO hp⟩
  refine ⟨Φ₀.symm.trans c, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩
  · exact hc.comp (Φ.contMDiffOn_invFun.mono fun q hq => hq.1.1) fun q hq => hq.2
  · exact Φ.contMDiffOn_toFun.comp (hc'.mono fun u hu => hu.1) fun u hu => hu.2.1
  · exact ⟨hmem, show Φ₀.symm (g p) ∈ c.source from hback.symm ▸ hpc⟩
  · show c (Φ₀.symm (g p)) 0 = 0
    rw [hback]; exact h0
  · show c (Φ₀.symm (g p)) 1 = 0
    rw [hback]; exact h1
  · show q ∈ g '' L ↔ c (Φ₀.symm q) 0 = 0 ∧ c (Φ₀.symm q) 1 = 0
    refine Iff.trans ?_ (hcL (Φ₀.symm q) hq.2)
    have hy : Φ₀.symm q ∈ Φ₀.source := Φ₀.map_target hq.1
    have hgy : g (Φ₀.symm q) = q := (hΦ hy.1).trans (Φ₀.right_inv hq.1)
    refine ⟨?_, fun h => ⟨_, h, hgy⟩⟩
    rintro ⟨y, hyL, e⟩
    rw [hg hy.2 (hLO hyL) (hgy.trans e.symm)]
    exact hyL

/-- The slice data that an axis chart gives on a straight set. -/
theorem IsStraightLink.nonempty_sliceAt (hL : IsStraightLink L) {p : M} (hp : p ∈ L) :
    Nonempty (Manifold.SliceAt (𝓡 3) E1 L p) := by
  obtain ⟨c, hc, hc', hpc, -, -, hcL⟩ := hL p hp
  let axis : E1 → Fin 3 → ℝ := fun v => ![0, 0, v 0]
  have haxis : ContDiff ℝ ∞ axis := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_const (c := (0 : ℝ))
    · exact contDiff_const (c := (0 : ℝ))
    · exact (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).contDiff
  let height : (Fin 3 → ℝ) →L[ℝ] E1 :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.proj 2)
  have hheight : ∀ u : Fin 3 → ℝ, u 0 = 0 → u 1 = 0 → axis (height u) = u := fun u h0 h1 =>
    funext fun i => by
      fin_cases i
      exacts [h0.symm, h1.symm, rfl]
  refine ⟨{
    U := c.source
    V := axis ⁻¹' c.target
    proj := height ∘ c
    param := c.symm ∘ axis
    isOpen_U := c.open_source
    isOpen_V := c.open_target.preimage haxis.continuous
    mem_U := hpc
    contMDiffOn_proj := height.contMDiff.comp_contMDiffOn hc
    contMDiffOn_param := hc'.comp haxis.contMDiff.contMDiffOn fun v hv => hv
    proj_param := fun v hv => ⟨⟨(hcL _ (c.map_target hv)).2 ?_, c.map_target hv⟩, ?_⟩
    param_proj := fun z hz => ?_ }⟩
  · rw [c.right_inv hv]
    exact ⟨rfl, rfl⟩
  · show height (c (c.symm (axis v))) = v
    rw [c.right_inv hv]
    ext i
    fin_cases i
    rfl
  · obtain ⟨h0, h1⟩ := (hcL z hz.2).1 hz.1
    have e : axis (height (c z)) = c z := hheight _ h0 h1
    exact ⟨show axis (height (c z)) ∈ c.target from e.symm ▸ c.map_source hz.2,
      show c.symm (axis (height (c z))) = z by rw [e, c.left_inv hz.2]⟩

/-- **Straight circles of space have smooth tubes**: a compact connected straight set of space is
the core of an open solid torus in any neighbourhood of it, embedded by a local diffeomorphism. -/
theorem IsStraightLink.exists_openTube {Γ : Set E3} (hΓ : IsStraightLink Γ) (hc : IsCompact Γ)
    (hconn : IsConnected Γ) {U : Set E3} (hU : IsOpen U) (hΓU : Γ ⊆ U) :
    ∃ q : Circle × ℂ → E3, IsOpenEmbedding q ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ q ∧ range q ⊆ U ∧
      range (fun z => q (z, 0)) = Γ := by
  have d : ∀ p : Γ, Manifold.SliceAt (𝓡 3) E1 Γ p := fun p => (hΓ.nonempty_sliceAt p.2).some
  let _ : ChartedSpace E1 Γ := Manifold.sliceChartedSpace d
  have : IsManifold (𝓡 1) ∞ Γ := Manifold.isManifold_slice d
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace Γ := Subtype.connectedSpace hconn
  obtain ⟨g, hg, hgr, hgeq⟩ :=
    Skein.MarkedBridge.exists_periodicCover_component (Classical.arbitrary Γ)
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hgr
  -- the parametrisation of period `2π`
  let a : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))
  have ha : ∀ t, a t = (2 * Real.pi)⁻¹ * t := fun t => rfl
  have hga : ∀ t, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (g ∘ a) t := fun t =>
    (a.toDiffeomorph.isLocalDiffeomorph t).comp (𝓡 1) Γ (g := g) (hg _)
  let γ : Knot.Link (𝓡 3) E3 1 :=
    { toFun := fun _ => Subtype.val ∘ (g ∘ a)
      contMDiff' := fun _ t =>
        ((Manifold.contMDiff_slice_val d).contMDiffAt).comp t (hga t).contMDiffAt
      periodic' := fun _ t => by
        refine congrArg Subtype.val ((hgeq _ _).2 ⟨-1, ?_⟩)
        rw [ha, ha, mul_add, inv_mul_cancel₀ Real.two_pi_pos.ne']
        push_cast
        ring
      mfderiv_ne_zero' := fun _ t h => by
        rw [mfderiv_comp t ((Manifold.contMDiff_slice_val d _).mdifferentiableAt (by simp))
          ((hga t).mdifferentiableAt (by simp))] at h
        let A : E1 →L[ℝ] E3 :=
          mfderiv (𝓡 1) (𝓡 3) (Subtype.val : Γ → E3) ((g ∘ a) t)
        let B : ℝ →L[ℝ] E1 := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (g ∘ a) t
        have hA : Injective A := Manifold.injective_mfderiv_slice_val d _
        have hB : Injective B := by
          show Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (g ∘ a) t)
          rw [← (hga t).mfderivToContinuousLinearEquiv_coe (by simp)]
          exact ((hga t).mfderivToContinuousLinearEquiv (by simp)).injective
        exact one_ne_zero ((hA.comp hB) (a₁ := 1) (a₂ := 0)
          ((DFunLike.congr_fun h (1 : ℝ)).trans
            ((congrArg A B.map_zero).trans A.map_zero).symm))
      injective' := fun i j s t h => ⟨Subsingleton.elim i j, by
        obtain ⟨k, hk⟩ := (hgeq _ _).1 (Subtype.ext h)
        rw [ha, ha] at hk
        refine ⟨-k, ?_⟩
        field_simp at hk
        push_cast
        linarith⟩ }
  have hγ : range (γ 0) = Γ := by
    show range (Subtype.val ∘ (g ∘ a)) = Γ
    rw [range_comp, range_comp g a, a.surjective.range_eq, image_univ, hgr, image_univ,
      Subtype.range_coe]
  obtain ⟨T, hT⟩ := Knot.Tube.exists_closedTube_subset γ hU (fun x hx => by
    obtain ⟨i, t, ht⟩ := Knot.Link.mem_carrier.1 hx
    exact hΓU (hγ.le ⟨t, by rw [← ht, Subsingleton.elim i 0]⟩))
  -- the squeeze of the discs
  let s := univBall (0 : ℂ) 1
  have hs : s.source = univ := univBall_source _ _
  have hsball : ∀ w, s w ∈ ball (0 : ℂ) 1 := fun w => by
    rw [← univBall_target (0 : ℂ) one_pos]
    exact s.map_source (hs ▸ mem_univ w)
  refine ⟨T.circleTube 0 ∘ Prod.map id s, ?_, fun p => ?_, ?_, ?_⟩
  · exact (T.isOpenEmbedding_circleTube 0).comp (.prodMap .id (s.isOpenEmbedding hs))
  · exact (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorph_univBall_complex p.2)).comp
      (𝓡 3) E3 (g := T.circleTube 0) (T.isLocalDiffeomorph_circleTube 0 _)
  · rintro _ ⟨p, rfl⟩
    exact hT (mem_iUnion.2 ⟨0, _, ⟨mem_univ _, ball_subset_closedBall (hsball p.2)⟩, rfl⟩)
  · rw [← hγ, ← T.range_circleTube_core 0]
    exact congrArg range (funext fun z => by simp [s, univBall_apply_zero])

end QuantumHyperbolic

end
