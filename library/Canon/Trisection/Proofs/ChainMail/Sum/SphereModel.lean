/-
Surgery on a small split unknot as two discs in a ball of the sphere, glued.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SelfPair
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SplitSum
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PointStraightening
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse
import Canon.Trisection.Proofs.ChainMail.Sum.Gluing

/-!
# An unknot in a ball of the sphere

Surgery on a link in a ball of the three-sphere that presents the product of circle and sphere is
the sphere glued to itself along two discs in that ball, by a map that is the gluing of the
surgery outside the ball.

## Main results

* `HandleCalculus.exists_squeeze_into`
* `HandleCalculus.isIsotopic_moved_of_pos`
* `HandleCalculus.exists_selfPair_in_ball`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

open Canon

namespace HandleCalculus

open Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space has an oriented embedding into an open set about the unit ball that fixes the ball. -/
theorem exists_squeeze_into {A : Set E3} (hA : IsOpen A) (hsub : closedBall (0 : E3) 1 ⊆ A) :
    ∃ ρ : E3 → E3, IsOpenEmbedding ρ ∧ (∀ v, ‖v‖ ≤ 1 → ρ v = v) ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) (standardOrientation 3) ρ ∧
      ∀ v, ρ v ∈ A := by
  obtain ⟨ε, hε, hεA⟩ := (isCompact_closedBall (0 : E3) 1).exists_cthickening_subset_open hA hsub
  rw [cthickening_closedBall hε.le zero_le_one] at hεA
  obtain ⟨ρ, hρ, hfix, hlt, ho⟩ := exists_isOpenEmbedding_squeeze (n := 3) hε
  exact ⟨ρ, hρ, hfix, ho, fun v => hεA (mem_closedBall_zero_iff.2 (by linarith [hlt v]))⟩

/-- Shrinking or stretching a framed link and translating it is an isotopy. -/
theorem isIsotopic_moved_of_pos (F : SpatialFramedLink) {a : ℝ} (ha : 0 < a)
    (c : E3) : F.IsIsotopic (F.moved ha.ne' c) := by
  let M : ℝ → SpatialFramedLink := fun u =>
    F.moved (Real.exp_pos (u * Real.log a)).ne' (u • c)
  refine SpatialFramedLink.isIsotopic_of_family (F := F) (G := F.moved ha.ne' c) (Equiv.refl _)
    (H := fun i u => (M u).curve i) (W := fun i u => (M u).framing i) (fun i => ?_)
    (fun i => (F.isFraming i).smooth.comp contDiff_snd) (fun i u => (M u).periodic i)
    (fun i u => (M u).deriv_ne_zero i) (fun u => (M u).eq_imp) (fun i u => (M u).isFraming i)
    (fun i => funext fun t => by simp [M, SpatialFramedLink.moved]) (fun _ => rfl)
    (fun i => funext fun t => by
      simp [M, SpatialFramedLink.moved, Real.exp_log ha]
      rfl) (fun _ => rfl)
  exact (contDiff_fst.smul contDiff_const).add
    ((Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const)).smul
      ((F.smooth i).comp contDiff_snd))

/-- Off the unit ball about the origin the sphere is the unit ball about the pole. -/
private theorem exists_inversionDisc_eq {q : SphereThree}
    (hq : q ∉ toSphereThree '' ball (0 : E3) 1) :
    ∃ v ∈ closedBall (0 : E3) 1, inversionDisc 1 v = q := by
  by_cases hn : q = SphereThree.northPole
  · exact ⟨0, mem_closedBall_self zero_le_one, (inversionDisc_zero 1).trans hn.symm⟩
  set x := ofSphereThree q
  have hx : toSphereThree x = q := toSphereThree_ofSphereThree hn
  have h1 : 1 ≤ ‖x‖ := not_lt.1 fun h => hq ⟨x, mem_ball_zero_iff.2 h, hx⟩
  have hx0 : 0 < ‖x‖ := one_pos.trans_le h1
  refine ⟨(‖x‖ ^ 2)⁻¹ • x, mem_closedBall_zero_iff.2 ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
    nlinarith
  · have hv : (‖x‖ ^ 2)⁻¹ • x ≠ 0 := smul_ne_zero (by positivity) (norm_pos_iff.1 hx0)
    rw [inversionDisc_apply one_ne_zero hv, smul_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), ← hx]
    congr 1
    field_simp
    simp

/-- The unit ball about the pole misses the open one about the origin. -/
private theorem inversionDisc_notMem {v : E3} (hv : ‖v‖ ≤ 1) :
    inversionDisc 1 v ∉ toSphereThree '' ball (0 : E3) 1 := by
  rintro ⟨w, hw, e⟩
  rw [mem_ball_zero_iff] at hw
  by_cases hv0 : v = 0
  · exact toSphereThree_ne_northPole w (e.trans (by rw [hv0, inversionDisc_zero]))
  have h := congrArg norm
    (toSphereThree_injective (e.trans (inversionDisc_apply one_ne_zero hv0)))
  have hvp := norm_pos_iff.2 hv0
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero 2 hvp.ne')] at h
  nlinarith [mul_lt_mul_of_pos_right hw (pow_pos hvp 2),
    mul_le_mul_of_nonneg_left hv hvp.le]

/-- **The model.**  Surgery on a link in a ball that presents the product of circle and sphere is
glued from the sphere along two discs in the ball, as the surgery prescribes outside it. -/
theorem exists_selfPair_in_ball {U : SpatialFramedLink}
    (hflat : U.IsSurgeryPresentation CircleSurgery.circleTimesSphereManifold.orientation)
    {P : ClosedOrientedManifold 3} {τ : Fin U.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → P.carrier} {σ : Fin U.numComponents → ℝ × ℂ → P.carrier}
    (g : U.toLink.IsSurgeryGluing P.orientation τ ψ σ)
    (hτ : U.toLink.HasTubeFramings τ U.framingNumber) {j : E3 → SphereThree}
    (hj : IsOpenEmbedding j)
    (hjo : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (ManifoldOrientation.sphere 3) j)
    (hU : U.toLink.sphereImage ⊆ j '' ball 0 1) :
    ∃ (C : SphereGluingData Unit Unit) (φ : SphereThree ≃ₜ (C.part ()).carrier)
      (h : ∀ a, (C.part a).carrier → P.carrier),
      IsTopologicallyOrientationPreserving (ManifoldOrientation.sphere 3) (C.part ()).orientation
        φ ∧
      C.IsGluedBy (fun _ : Unit => P) (fun _ => ()) h ∧
      (∀ b v, ‖v‖ ≤ 1 → φ.symm (C.disc () b v) ∈ j '' ball 0 1) ∧
      ∀ q ∉ j '' ball 0 1, h () (φ q) = ψ q := by
  have H : HandleStraightens 0 := handleStraightens_zero
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : ConnectedSpace orientedSphereThree.carrier := ‹ConnectedSpace SphereThree›
  have hP : U.IsSurgeryPresentation P.orientation :=
    ⟨U, SpatialFramedLink.isIsotopicUnoriented_refl _, τ, ψ, σ, hτ, g⟩
  have := hP.connectedSpace
  obtain ⟨C, hC, g₀, hg₀⟩ := exists_isGlued_circleTimesSphere
  obtain ⟨e₀, he₀⟩ := hflat.areOrientedHomeomorphic hP
  have hg₁ := IsGluedBy.homeomorph_comp hg₀ e₀ he₀
  -- the disc outside the ball
  obtain ⟨φ₀, hφ₀, hφ₀d⟩ := exists_homeomorph_eqOn_discs H (M := SphereThree)
    (ManifoldOrientation.sphere 3) (k := Unit) (fun _ => toSphereThree) (fun _ => j)
    (fun _ => isOpenEmbedding_toSphereThree) (fun _ => hj)
    (fun _ => .inl ⟨isTopologicallyOrientationPreserving_of_mdifferentiable
      (contMDiff_toSphereThree.mdifferentiable (by simp)) preservesOrientationAt_toSphereThree,
      hjo⟩)
    Subsingleton.pairwise Subsingleton.pairwise
  set o : E3 → SphereThree := φ₀ ∘ inversionDisc 1
  have ho : IsOpenEmbedding o :=
    φ₀.isOpenEmbedding.comp (isOpenEmbedding_inversionDisc one_ne_zero)
  have hball : φ₀ '' (toSphereThree '' ball (0 : E3) 1) = j '' ball 0 1 := by
    rw [← image_comp]
    exact image_congr fun v hv => hφ₀d () (ball_subset_closedBall hv)
  have hout : ∀ v, ‖v‖ ≤ 1 → o v ∉ j '' ball 0 1 := fun v hv h => by
    rw [← hball] at h
    obtain ⟨q, hq, e⟩ := h
    exact inversionDisc_notMem hv (φ₀.injective e ▸ hq)
  have hout' : ∀ q ∉ j '' ball 0 1, ∃ v ∈ closedBall (0 : E3) 1, o v = q := fun q hq => by
    obtain ⟨v, hv, e⟩ := exists_inversionDisc_eq (q := φ₀.symm q) fun h =>
      hq (hball ▸ ⟨_, h, φ₀.apply_symm_apply q⟩)
    exact ⟨v, hv, (congrArg φ₀ e).trans (φ₀.apply_symm_apply q)⟩
  obtain ⟨ρ, hρ, hρfix, hρo, hρU⟩ := exists_squeeze_into
    (U.toLink.isClosed_sphereImage.isOpen_compl.preimage ho.continuous)
    (fun v hv h => hout v (mem_closedBall_zero_iff.1 hv) (hU h))
  have hψc : ContinuousOn ψ U.toLink.sphereImageᶜ := fun q hq =>
    (g.exterior_localDiffeomorph q hq).contMDiffAt.continuousAt.continuousWithinAt
  have hoo : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (-ManifoldOrientation.sphere 3) (o ∘ ρ) :=
    (IsTopologicallyOrientationPreserving.homeomorph_comp
      (isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨φ₀.continuous, fun q => (hφ₀.at q).neg⟩)
      (isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨(isOpenEmbedding_inversionDisc one_ne_zero).continuous.comp hρ.continuous, fun v =>
          (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
            hρ.continuous.continuousOn hρ.injective.injOn isOpen_univ (mem_univ _)
            (isOpenEmbedding_inversionDisc one_ne_zero).continuous.continuousOn
            (inversionDisc_injective one_ne_zero).injOn (hρo.at v)).2
              ((isTopologicallyOrientationPreserving_of_mdifferentiable
                ((isLocalDiffeomorph_inversionDisc one_ne_zero).contMDiff.mdifferentiable
                  (by simp)) (preservesOrientationAt_inversionDisc one_pos)).at _)⟩) :)
  set i : E3 → P.carrier := ψ ∘ o ∘ ρ
  have hic : Continuous i := hψc.comp_continuous (ho.continuous.comp hρ.continuous) hρU
  have hii : Injective i := fun v w e =>
    (ho.comp hρ).injective (g.exterior_injective (hρU v) (hρU w) e)
  have hi : IsOpenEmbedding i := .of_continuous_injective_isOpenMap hic hii
    (isOpenMap_of_injective_interior
      (fun _ => (manifoldInterior_eq_univ_of_chartedSpace (n := 3)).superset (mem_univ _))
      (fun _ => (manifoldInterior_eq_univ_of_chartedSpace (n := 3)).superset (mem_univ _)) hic hii)
  have hio : IsTopologicallyOrientationPreserving (standardOrientation 3) (-P.orientation) i := by
    refine isTopologicallyOrientationPreserving_iff_forall_at.2 ⟨hic, fun v => ?_⟩
    refine (isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ v)
      (ho.comp hρ).continuous.continuousOn (ho.comp hρ).injective.injOn
      U.toLink.isClosed_sphereImage.isOpen_compl (hρU v) hψc g.exterior_injective
      (hoo.at v)).2 ?_
    exact (isTopologicallyOrientationPreservingAt_of_preservesOrientation
      U.toLink.isClosed_sphereImage.isOpen_compl (hρU v) hψc g.exterior_injective
      ((g.exterior_localDiffeomorph _ (hρU v)).mdifferentiableAt (by simp))
      (g.preservesOrientationAt_exterior (hρU v) U.toLink.isClosed_sphereImage)).neg
  -- a disc of the piece off the two discs, brought into agreement
  obtain ⟨x, hx⟩ : (C.interior () : Set (C.part ()).carrier).Nonempty := by
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3))).2 zero_le_one
    rw [mem_sphere_zero_iff_norm] at hv
    have : C.discIn () true v ∈ C.exterior :=
      SphereGluingData.mem_exterior_iff.2 fun s b w hw e => by
        obtain ⟨-, -, rfl⟩ := SphereGluingData.eq_of_discIn_eq hv.le hw.le e
        exact hw.ne hv
    exact (closure_nonempty_iff.1
      ⟨_, SphereGluingData.exterior_subset_closure this⟩).elim fun z hz => ⟨z.2, hz⟩
  obtain ⟨k, hk, hkU, hko⟩ :=
    exists_disc_subset (-(C.part ()).orientation) (C.interior ()).isOpen hx
  have hk' : ∀ v, k v ∈ C.interior () := fun v => hkU (mem_range_self v)
  obtain ⟨hgk, hgko⟩ := IsGluedBy.isOpenEmbedding_comp hg₁ hk hk'
  obtain ⟨Φ, hΦ, hΦd⟩ := exists_homeomorph_eqOn_discs H P.orientation (k := Unit)
    (fun _ => (fun x => e₀ (g₀ () x)) ∘ k) (fun _ => i) (fun _ => hgk) (fun _ => hi)
    (fun _ => .inr ⟨hgko (fun x hx => (hg₁.at_interior hx).neg) hko, hio⟩)
    Subsingleton.pairwise Subsingleton.pairwise
  obtain ⟨φ₁, hφ₁, hφd₁⟩ := hC.symm.exists_homeomorph_discs H (P := orientedSphereThree)
    (R := C.part ()) (k := Unit) (fun _ => o ∘ ρ) (fun _ => k) (fun _ => ho.comp hρ)
    (fun _ => hk) (fun _ => .inr ⟨hoo, hko⟩) Subsingleton.pairwise Subsingleton.pairwise
  obtain ⟨φ, hφ, hφd⟩ : ∃ φ : SphereThree ≃ₜ (C.part ()).carrier,
      IsTopologicallyOrientationPreserving (ManifoldOrientation.sphere 3) (C.part ()).orientation
        φ ∧ ∀ v, ‖v‖ ≤ 1 → φ (o (ρ v)) = k v := ⟨φ₁, hφ₁, hφd₁ ()⟩
  refine ⟨C, φ, fun a x => Φ (e₀ (g₀ a x)), hφ, IsGluedBy.homeomorph_comp hg₁ Φ hΦ,
    fun b v hv => ?_, fun q hq => ?_⟩
  · by_contra hb
    obtain ⟨w, hw, e⟩ := hout' _ hb
    rw [mem_closedBall_zero_iff] at hw
    have e' : k w = C.disc () b v := by
      rw [← hφd w hw, hρfix w hw, e, φ.apply_symm_apply]
    exact SphereGluingData.notMem_interior_of_eq_discIn (D := C) (s := ()) (b := b) hv
      (congrArg (Sigma.mk ()) e') (hk' w)
  · obtain ⟨v, hv, rfl⟩ := hout' q hq
    have hv' := mem_closedBall_zero_iff.1 hv
    have e' : φ (o v) = k v := by
      have := hφd v hv'
      rwa [hρfix v hv'] at this
    show Φ (e₀ (g₀ () (φ (o v)))) = _
    rw [e']
    refine (hΦd () hv).trans ?_
    show ψ (o (ρ v)) = _
    rw [hρfix v hv']

end HandleCalculus

end
