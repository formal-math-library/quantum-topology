/-
The birth of a pair of indices one and two read off a surgery link.
-/
import Canon.Bridge.Proofs.Kirby.PairPresentation
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Adjoin
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.LevelExchange
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.Reading
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.OneTwo.SolidLift
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelMap

/-!
# Births of pairs of indices one and two

Such a birth puts a circle of framing number zero into the surgery link, split from everything
else, and the new tube is moved to a meridian of that circle, framed along it.

## Main results

* `HandleCalculus.exists_pairPresentation_of_isBirthOneTwo`
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree unitPoint)

namespace HandleCalculus

open Cerf

/-- The four-space of the chart. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The framed core of a parallel of the oval. -/
private theorem nodeBand_parallel {C : OpenPartialHomeomorph M E4}
    (hC : C ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (ht : ∀ p, birthSolid p ∈ C.target)
    {T : ℝ × ℂ → M} {d : ℝ}
    (hT : ∀ s w, T (s, w) =
      C.symm (birthSolid (d * s / (2 * π), (1 : ℝ) + Complex.I * ((1 : ℝ) • squash w))))
    (t : ℝ) :
    (⟨T (2 * π * t, 0),
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T (2 * π * t, 0) ((0 : ℝ), (1 : ℂ))⟩ :
        TangentBundle (𝓡 4) M) =
      ⟨C.symm (birthSolid (d * t, ((1 : ℝ) : ℂ))),
        mfderiv (𝓡 4) (𝓡 4) C.symm (birthSolid (d * t, ((1 : ℝ) : ℂ)))
          (fderiv ℝ birthSolid (d * t, ((1 : ℝ) : ℂ)) (0, Complex.I * ((1 : ℝ) : ℂ)))⟩ := by
  set P : ℝ × ℂ → E4 := fun p =>
    birthSolid (d * p.1 / (2 * π), (1 : ℝ) + Complex.I * ((1 : ℝ) • squash p.2))
  have hP : ContDiff ℝ ∞ P := contDiff_birthSolid.comp
    (((contDiff_const.mul contDiff_fst).div_const _).prodMk
      (contDiff_const.add (contDiff_const.mul ((contDiff_squash.comp contDiff_snd).const_smul _))))
  have hdt : d * (2 * π * t) / (2 * π) = d * t := by field_simp
  have hbase : P (2 * π * t, 0) = birthSolid (d * t, ((1 : ℝ) : ℂ)) := by
    simp only [P, hdt]
    simp [squash]
  have hPd : fderiv ℝ P (2 * π * t, 0) ((0 : ℝ), (1 : ℂ)) =
      fderiv ℝ birthSolid (d * t, ((1 : ℝ) : ℂ)) (0, Complex.I * ((1 : ℝ) : ℂ)) := by
    have hl : HasDerivAt (fun r : ℝ => ((2 * π * t, (r : ℂ)) : ℝ × ℂ)) ((0 : ℝ), (1 : ℂ)) 0 :=
      (hasDerivAt_const (0 : ℝ) _).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp)
    refine ((hP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)).unique ((hasDerivAt_birthSolid_offset (d * t) 1 1).congr_of_eventuallyEq
        (.of_forall fun r => ?_))
    simp only [P, comp_apply, hdt]
  have hTP : T = C.symm ∘ P := funext fun x => hT x.1 x.2
  have hPm : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E4) P (2 * π * t, 0) =
      fderiv ℝ P (2 * π * t, 0) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  have key : ∀ (Q Q' : E4) (v v' : E4), Q = Q' → v = v' →
      (⟨C.symm Q, mfderiv (𝓡 4) (𝓡 4) C.symm Q v⟩ : TangentBundle (𝓡 4) M) =
        ⟨C.symm Q', mfderiv (𝓡 4) (𝓡 4) C.symm Q' v'⟩ := by
    rintro Q _ v _ rfl rfl
    rfl
  rw [hTP, mfderiv_comp (2 * π * t, (0 : ℂ))
    (((contMDiffOn_symm_of_mem_maximalAtlas hC).contMDiffAt (x := P (2 * π * t, 0))
      (C.open_target.mem_nhds (ht _))).mdifferentiableAt (by simp))
    ((contMDiff_cylinder hP).mdifferentiableAt (by simp))]
  exact key _ _ _ _ hbase ((DFunLike.congr_fun hPm _).trans hPd)

/-- **The pair of a birth of indices one and two.** A presentation of a node gives one of a node
isotopic to a born one: a circle of framing number zero is adjoined to the surgery link and a
meridian of it, framed along it, to the loops.  An embedded ball in space off the old link and
loops holds the tube of the circle and a disc that the circle bounds. -/
theorem exists_pairPresentation_of_isBirthOneTwo [T2Space M] [CompactSpace M] {N N' : Cerf.Node M}
    (hN : N.IsRegular) (hN' : N'.IsRegular) (h : N.IsBirthOneTwo N')
    (o : Manifold.Orientation (𝓡 4) M) {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    {T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier} {F K : SpatialFramedLink}
    {e₀ : Fin N.count ≃ Fin K.numComponents} (hj : IsLevelCopy N o Y j)
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t)
    (hP : IsPairPresentation Y T F K e₀) :
    ∃ (N'' : Cerf.Node M) (e : Fin N.count ⊕ Unit ≃ Fin N''.count)
      (Y' : ClosedOrientedManifold 3) (j' : Y'.carrier → M)
      (T' : Fin N''.count → ℝ → TangentBundle (𝓡 3) Y'.carrier) (D L : SpatialFramedLink)
      (hFD : F.IsApart D) (hKL : K.IsApart L)
      (e'' : Fin N''.count ≃ Fin (K.join L hKL).numComponents)
      (τD : Fin D.numComponents → ℝ × ℂ → E3) (G : E3 → E3) (V : Set E3) (δ : ℂ → E3)
      (i₀ : Fin D.numComponents) (d : ℝ),
      N''.IsRegular ∧ N'.IsTubeIsotopy N'' ∧ IsLevelCopy N'' o Y' j' ∧
      (∀ i t, tangentMap (𝓡 3) (𝓡 4) j' (T' i t) = nodeBand N'' i t) ∧
      IsPairPresentation Y' T' (F.join D hFD) (K.join L hKL) e'' ∧
      (∀ i, e'' (e (.inl i)) = finSumFinEquiv (.inl (e₀ i))) ∧
      D.numComponents = 1 ∧ (∀ i, D.framingNumber i = 0) ∧
      D.toLink.HasTubeFramings τD D.framingNumber ∧ IsOpen V ∧ closedBall 0 8 ⊆ V ∧
      ContDiffOn ℝ ∞ G V ∧ InjOn G V ∧ (∀ x ∈ V, Bijective (fderiv ℝ G x)) ∧
      Disjoint (G '' closedBall 0 8) (K.toFramedLink.image ∪ F.toFramedLink.image) ∧
      (∀ i p, τD i p = G (ringCoord p)) ∧
      ContDiff ℝ ∞ δ ∧ (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ δ z)) ∧ InjOn δ (closedBall 0 1) ∧
      (∀ i, range (D.curve i) = δ '' sphere 0 1) ∧ (∀ z, δ z ∈ G '' closedBall 0 8) ∧
      L.numComponents = 1 ∧ (d = 1 ∨ d = -1) ∧
      (∀ l s, L.curve l s = τD i₀ (0, (1 : ℝ) • unitPoint (d * s))) ∧
      ∀ l s, L.framing l s =
        fderiv ℝ (τD i₀) (0, (1 : ℝ) • unitPoint (d * s)) ((2 * π)⁻¹, 0) := by
  obtain ⟨e, φ, a, ha, hφ, hball, hcut, hout, hdis, hold, hnew⟩ := h
  obtain ⟨d, hd, hpar⟩ :=
    exists_isTubeIsotopy_parallel hN' hφ ha hball hcut hdis hold hnew
  obtain ⟨S, hS, hiso, hcore, hSn⟩ := hpar 1 1 one_pos
  obtain ⟨hKF, τ, ψ, σ, hτ, g, hread⟩ := hP
  set N'' := N'.withTube S
  have hN'' : N''.IsRegular := hN'.withTube hS
  obtain ⟨Y', j', hj'⟩ := exists_isLevelCopy hN' o
  -- the old circles are outside the chart
  have hTsrc : ∀ i s, j (T i s).proj ∉ φ.source := fun i s hm => by
    have hp : j (T i s).proj = N.tube i (2 * π * s, 0) :=
      congrArg (fun b : TangentBundle (𝓡 4) M => b.proj) (hT i s)
    rw [hp] at hm
    exact disjoint_left.1 (hdis i) hm
      (mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_self zero_le_one⟩)
  let T₀ : Fin K.numComponents → ℝ → TangentBundle (𝓡 3) Y.carrier := fun i => T (e₀.symm i)
  obtain ⟨ψ', σ', D, τD, G, V, δ, g', hread', hD, hf, hτD, hV, h8, hG, hGi, hGd, hBd, hτG, hjτ,
      hδ, hδi, hδj, hδr, hδB⟩ :=
    exists_ring_reading hN hj hφ hball (fun x hx => (hcut x hx).1) g hKF (T := T₀)
    (fun i s => (congrArg (fun l => tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      (K.toFramedLink.band l s)) (e₀.apply_symm_apply i)).symm.trans (hread (e₀.symm i) s))
    fun i s => hTsrc _ s
  set B : Set E3 := G '' closedBall 0 8
  have hB : IsCompact B :=
    (isCompact_closedBall _ _).image_of_continuousOn (hG.continuousOn.mono h8)
  have hτB : ∀ i p, τD i p ∈ B := fun i p =>
    ⟨ringCoord p, mem_closedBall_zero_iff.2 (norm_ringCoord_le p), (hτG i p).symm⟩
  obtain ⟨ι, hι, hιi, hιim, hιin, hιout⟩ :=
    exists_levelExchange hN hN' ha hφ hball hcut hout hj hj'
  obtain ⟨σC, hσd, hσp, hσc, hjσ⟩ :=
    exists_solid_lift hN' hj' hφ hball fun x hx => (hcut x hx).2
  -- the two circles in the chart
  have hjinj : Injective j' := hj'.2.1.injective
  have htgt : ∀ q : E4, ‖q‖ ≤ 128 → q ∈ φ.target := fun q hq =>
    hball (mem_closedBall_zero_iff.2 hq)
  have hrt : ∀ p, ‖ringTube p‖ ≤ 128 := fun p => by
    rw [← flatPoint_ringCoord p]
    exact (norm_flatPoint_lt ((norm_ringCoord_le p).trans_lt (by norm_num))).le
  have hst : ∀ p, birthSolid p ∈ φ.target := fun p =>
    htgt _ ((birthSolid_bounds p).2.1.le.trans (by norm_num))
  have hRt : ∀ q ∈ birthRing, q ∈ φ.target := fun q hq =>
    htgt q ((norm_le_of_mem_ring_or_oval (.inl hq)).trans (by norm_num))
  have hOt : ∀ q ∈ birthOval, q ∈ φ.target := fun q hq =>
    htgt q ((norm_le_of_mem_ring_or_oval (.inr hq)).trans (by norm_num))
  have hoff : ∀ i p, p.2 ≠ 0 → j (ψ' (toSphereThree (τD i p))) ∉ φ.symm '' birthRing := by
    rintro i p hp ⟨q, hq, e'⟩
    rw [hjτ] at e'
    obtain rfl := φ.symm.injOn (hRt q hq) (htgt _ (hrt p)) e'
    have h1 := hq.2
    rw [ringTube, Kirby.Straightening.firstCoord_join, ringPoint, add_eq_left, mul_eq_zero,
      smul_eq_zero] at h1
    rcases h1 with h1 | h1 | h1
    · exact Complex.I_ne_zero h1
    · norm_num at h1
    · exact hp (by simpa [Cerf.squash, show √(1 + ‖p.2‖ ^ 2) ≠ 0 by positivity] using h1)
  have hιτ : ∀ i p, p.2 ≠ 0 →
      j' (ι (ψ' (toSphereThree (τD i p)))) = φ.symm (exchangeMap (ringTube p)) := fun i p hp => by
    have hs : j (ψ' (toSphereThree (τD i p))) ∈ φ.source := by
      rw [hjτ]
      exact φ.map_target (htgt _ (hrt p))
    have hn : φ (j (ψ' (toSphereThree (τD i p)))) = ringTube p := by
      rw [hjτ, φ.right_inv (htgt _ (hrt p))]
    rw [hιin _ hs (by rw [hn]; exact hrt p) (hoff i p hp), hn]
  -- the loop is the circle
  have hFD : Disjoint F.toFramedLink.image D.toFramedLink.image := by
    refine disjoint_left.2 fun x hx hx' => ?_
    rw [image_toFramedLink D] at hx'
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx'
    exact disjoint_left.1 hBd (hτD.1.core i s ▸ hτB i _) (.inr hx)
  have hDF : F.IsApart D := isApart_of_disjoint hFD
  set Z : Set Y.carrier := ψ' '' (toSphereThree '' D.toLink.image)
  let i₀ : Fin D.numComponents := ⟨0, by omega⟩
  have hZ : Zᶜ = {y | j y ∉ φ.symm '' birthRing} := by
    refine Set.ext fun y => not_congr ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, ringTube_core_mem s, by rw [← hτD.1.core i s, hjτ]⟩
    · rintro ⟨q, hq, e'⟩
      obtain ⟨s, rfl⟩ := exists_ringTube_core_eq hq
      refine ⟨_, mem_image_of_mem _ (show τD i₀ (s, 0) ∈ D.toLink.image from
        mem_iUnion.2 ⟨i₀, s, (hτD.1.core i₀ s).symm⟩), hj.2.1.injective ?_⟩
      rw [hjτ, e']
  obtain ⟨τ', σ'', hτ', g''⟩ := exists_adjoined_gluing hD hDF hτ hτD hB
    (hBd.mono_right (image_toFramedLink F ▸ subset_union_right)) hτB g' ι
    (fun y hy => hι y (hZ.subset hy)) (by rw [hZ]; exact hιi) σC hσd hσp
    (fun i s v q hq => hjinj (by
      rw [hjσ, hιτ i _ (mul_ne_zero (by exact_mod_cast hq.ne') (Circle.coe_ne_zero _)),
        exchangeMap_ringTube s v hq]))
    hσc
    (fun s hm => by
      rw [hZ, hιim] at hm
      exact hm ⟨_, birthSolid_core_mem s, (hjσ _).symm⟩)
    (fun y => by
      rw [hZ, hιim]
      by_cases hy : j' y ∈ φ.symm '' birthOval
      · obtain ⟨q, hq, e'⟩ := hy
        obtain ⟨s, rfl⟩ := exists_birthSolid_core_eq hq
        exact .inr ⟨s, hjinj (by rw [hjσ, e'])⟩
      · exact .inl hy)
  -- the meridian
  obtain ⟨L, hL, hLc, hLf⟩ := exists_meridian_link hτD.1 i₀ (c := 1) (σ := d)
    (e := (2 * π)⁻¹) one_ne_zero hd (by positivity)
  have hLB : ∀ i s, L.curve i s ∈ B := fun i s => hLc i s ▸ hτB i₀ _
  have hKL : K.IsApart L := fun a' b s v e' => disjoint_left.1 hBd (hLB b v)
    (.inl (by rw [← e', image_toFramedLink K]; exact mem_iUnion.2 ⟨a', s, rfl⟩))
  have hKJ : Disjoint (K.join L hKL).toFramedLink.image (F.join D hDF).toFramedLink.image := by
    rw [image_join, image_join]
    refine disjoint_left.2 fun x hx hx' => ?_
    rcases hx with hx | hx
    · rcases hx' with hx' | hx'
      · exact disjoint_left.1 hKF hx hx'
      · rw [image_toFramedLink D] at hx'
        obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx'
        exact disjoint_left.1 hBd (hτD.1.core i s ▸ hτB i _) (.inl hx)
    · rw [image_toFramedLink L] at hx
      obtain ⟨l, s, rfl⟩ := mem_iUnion.1 hx
      rcases hx' with hx' | hx'
      · exact disjoint_left.1 hBd (hLB l s) (.inr hx')
      · rw [image_toFramedLink D] at hx'
        obtain ⟨i, v, e'⟩ := mem_iUnion.1 hx'
        rw [hLc, ← hτD.1.core i v] at e'
        exact smul_ne_zero one_ne_zero (Circle.coe_ne_zero _)
          (hτD.1.eq_imp _ _ _ _ e').2.1.symm
  -- reading through the exchange
  set χ := ψ' ∘ toSphereThree
  have hread₂ : ∀ x, x ∉ F.toLink.image → χ x ∈ Zᶜ →
      MDifferentiableAt (𝓡 3) (𝓡 3) χ x ∧ MDifferentiableAt (𝓡 3) (𝓡 3) ι (χ x) :=
    fun x hx hy => ⟨(isLocalDiffeomorphAt_gluing g' hx).mdifferentiableAt (by simp),
      (hι _ (hZ.subset hy)).1.mdifferentiableAt (by simp)⟩
  have hQ : IsClosed (φ.symm '' closedBall (0 : E4) 60) :=
    ((isCompact_closedBall (0 : E4) 60).image_of_continuousOn (φ.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by norm_num)).trans hball))).isClosed
  have hold₂ : ∀ i s, tangentMap (𝓡 3) (𝓡 4) j' (tangentMap (𝓡 3) (𝓡 3) ((ι ∘ ψ') ∘ toSphereThree)
      (K.toFramedLink.band (e₀ i) s)) = nodeBand N i s := fun i s => by
    set b := K.toFramedLink.band (e₀ i) s with hbdef
    have hb : tangentMap (𝓡 3) (𝓡 3) χ b = T i s := by
      rw [hbdef, hread' (e₀ i) s]
      simp [T₀]
    have hy : χ b.proj = (T i s).proj := congrArg (fun q => q.proj) hb
    have hout' : j (χ b.proj) ∉ φ.symm '' closedBall (0 : E4) 60 := by
      rw [hy]
      rintro ⟨q, hq, e'⟩
      exact hTsrc i s (e' ▸ φ.map_target
        (htgt q ((mem_closedBall_zero_iff.1 hq).trans (by norm_num))))
    have hyZ : χ b.proj ∈ Zᶜ := by
      rw [hZ, hy]
      rintro ⟨q, hq, e'⟩
      exact hTsrc i s (e' ▸ φ.map_target (hRt q hq))
    have hbF : b.proj ∉ F.toLink.image := fun hm => disjoint_left.1 hKF
      (show b.proj ∈ K.toFramedLink.image from image_toFramedLink K ▸
        mem_iUnion.2 ⟨e₀ i, s, rfl⟩) (image_toFramedLink F ▸ hm)
    obtain ⟨hχd, hιd⟩ := hread₂ _ hbF hyZ
    have hev : j' ∘ ι =ᶠ[𝓝 (χ b.proj)] j :=
      eventually_of_mem ((hQ.isOpen_compl.preimage hj.1.continuous).mem_nhds hout') hιout
    show tangentMap (𝓡 3) (𝓡 4) j' (tangentMap (𝓡 3) (𝓡 3) (ι ∘ χ) b) = _
    rw [tangentMap_comp_at (I' := 𝓡 3) b hιd hχd, ← tangentMap_comp_at (I' := 𝓡 3) _
      (hj'.1.mdifferentiableAt (by simp)) hιd, ← hT i s, ← hb]
    exact Bundle.TotalSpace.ext hev.self_of_nhds
      (heq_of_eq (DFunLike.congr_fun hev.mfderiv_eq _))
  have hnew₂ : ∀ l s, tangentMap (𝓡 3) (𝓡 4) j' (tangentMap (𝓡 3) (𝓡 3) ((ι ∘ ψ') ∘ toSphereThree)
      (L.toFramedLink.band l s)) = nodeBand N'' (e (.inr ())) s := fun l s => by
    set p : ℝ × ℂ := (0, (1 : ℝ) • unitPoint (d * s)) with hp
    have hp2 : p.2 ≠ 0 := smul_ne_zero one_ne_zero (Circle.coe_ne_zero _)
    have hb : L.toFramedLink.band l s = (⟨τD i₀ p, fderiv ℝ (τD i₀) p ((2 * π)⁻¹, 0)⟩ :
        TangentBundle (𝓡 3) E3) :=
      Bundle.TotalSpace.ext (hLc l s) (heq_of_eq (hLf l s))
    have hpF : τD i₀ p ∉ F.toLink.image := fun hm =>
      disjoint_left.1 hBd (hτB i₀ p) (.inr (image_toFramedLink F ▸ hm))
    obtain ⟨hχd, hιd⟩ := hread₂ _ hpF (hZ.symm.subset (hoff i₀ p hp2))
    obtain ⟨hdiff, hder⟩ := fderiv_exchangeMap_ringTube one_pos (d * s) (2 * π)⁻¹
    have hτd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τD i₀) p :=
      ((hτD.1.smooth i₀).differentiable (by simp) p).mdifferentiableAt
    have hval : exchangeMap (ringTube p) = birthSolid (d * s, ((1 : ℝ) : ℂ)) := by
      rw [hp, Complex.real_smul, exchangeMap_ringTube _ _ one_pos]
      simp [unitPoint]
    have hsd : MDifferentiableAt (𝓡 4) (𝓡 4) φ.symm (exchangeMap (ringTube p)) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds
        (hval ▸ hst _))).mdifferentiableAt (by simp)
    have hjd : MDifferentiableAt (𝓡 3) (𝓡 4) (j' ∘ (ι ∘ χ)) (τD i₀ p) :=
      (hj'.1.mdifferentiableAt (by simp)).comp _ (hιd.comp _ hχd)
    have hev : (j' ∘ (ι ∘ χ)) ∘ τD i₀ =ᶠ[𝓝 p] φ.symm ∘ fun q => exchangeMap (ringTube q) :=
      eventually_of_mem ((isOpen_ne.preimage continuous_snd).mem_nhds hp2) fun q hq => hιτ i₀ q hq
    have key := DFunLike.congr_fun (hev.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓡 4))
      ((2 * π)⁻¹, 0)
    rw [mfderiv_comp p hjd hτd, mfderiv_comp p hsd hdiff.mdifferentiableAt, mfderiv_eq_fderiv,
      mfderiv_eq_fderiv] at key
    refine Eq.trans ?_ (nodeBand_parallel hφ hst hSn s).symm
    show tangentMap (𝓡 3) (𝓡 4) j' (tangentMap (𝓡 3) (𝓡 3) (ι ∘ χ) _) = _
    rw [hb, ← tangentMap_comp_at (I' := 𝓡 3) _ (hj'.1.mdifferentiableAt (by simp))
      (hιd.comp _ hχd)]
    refine Bundle.TotalSpace.ext ((hev.self_of_nhds).trans (congrArg φ.symm hval))
      (heq_of_eq (key.trans ?_))
    show mfderiv (𝓡 4) (𝓡 4) φ.symm (exchangeMap (ringTube p))
      (fderiv ℝ (fun q => exchangeMap (ringTube q)) p ((2 * π)⁻¹, 0)) = _
    rw [hval, hder, show (2 * π * 1 * (2 * π)⁻¹ : ℝ) = 1 by field_simp]
  -- the loops of the new node
  have hL1 : Subsingleton (Fin L.numComponents) := by rw [hL]; infer_instance
  let l₀ : Fin L.numComponents := ⟨0, by omega⟩
  let e'' : Fin N''.count ≃ Fin (K.join L hKL).numComponents :=
    e.symm.trans ((Equiv.sumCongr e₀ ⟨fun _ => l₀, fun _ => (), fun _ => rfl,
      fun _ => Subsingleton.elim _ _⟩).trans finSumFinEquiv)
  let T' : Fin N''.count → ℝ → TangentBundle (𝓡 3) Y'.carrier := fun i s =>
    tangentMap (𝓡 3) (𝓡 3) ((ι ∘ ψ') ∘ toSphereThree) ((K.join L hKL).toFramedLink.band
      (finSumFinEquiv ((e.symm i).map e₀ fun _ => l₀)) s)
  have hT' : ∀ i s, tangentMap (𝓡 3) (𝓡 4) j' (T' i s) = nodeBand N'' i s := fun i s => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · have hk := hcore i (2 * π * s)
      simp only [T', Equiv.symm_apply_apply, Sum.map_inl, band_join hKL]
      refine (hold₂ i s).trans ?_
      exact Bundle.TotalSpace.ext hk.1.symm (heq_of_eq (DFunLike.congr_fun hk.2.symm _))
    · simp only [T', Equiv.symm_apply_apply, Sum.map_inr, band_join hKL]
      exact hnew₂ _ s
  exact ⟨N'', e, Y', j', T', D, L, hDF, hKL, e'', τD, G, V, δ, i₀, d, hN'', hiso,
    hj'.of_low_eq hN' hN'' rfl rfl, hT', ⟨hKJ, τ', ι ∘ ψ', σ'', hτ', g'', fun i s => rfl⟩,
    fun i => congrArg (fun x => finSumFinEquiv (Equiv.sumCongr e₀ _ x)) (e.symm_apply_apply _),
    hD, hf, hτD, hV, h8, hG, hGi, hGd, hBd, hτG, hδ, hδi, hδj, hδr, hδB, hL, hd, hLc, hLf⟩

end HandleCalculus

end
