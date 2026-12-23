/-
The rank of the space of the torus.
-/
import Canon.Lemmas.Skein.StripGraphExamples
import Canon.Lemmas.WRT.PointStateSpace.SolidTorusModel
import Canon.WRT.IntegralLattice.Proofs.Freeness
import Canon.WRT.IntegralLattice.Proofs.LollipopBasis

/-!
# The rank of `V_p` of the torus

The loop of an annulus is a lollipop tree of genus one, so its `(p - 1) / 2` small colourings
index a basis of the lattice of the torus at a prime `p ≥ 5`; the lattice is full.

## Main results

* `WRT.PointStateSpace.finrank_torus`: the space of the torus has dimension `(p - 1) / 2`.
-/

open scoped Manifold ContDiff
open BordismB Set Module

noncomputable section

namespace WRT.PointStateSpace

/-- The open ring `1 < ‖x‖ < 3` is the plane without its origin, radially. -/
theorem exists_diffeomorph_ring_planeWithoutOrigin :
    Nonempty (Skein.RingGraph.region ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ planeWithoutOrigin) := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x =>
    ((‖x‖ - 1) / (3 - ‖x‖) / ‖x‖) • x
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y =>
    ((1 + 3 * ‖y‖) / (1 + ‖y‖) / ‖y‖) • y
  have hf : ∀ x : Skein.RingGraph.region, ‖f x‖ = (‖x.1‖ - 1) / (3 - ‖x.1‖) := fun x => by
    have := x.2.1
    have := x.2.2
    have h0 : 0 < (‖x.1‖ - 1) / (3 - ‖x.1‖) := div_pos (by linarith) (by linarith)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg h0.le (norm_nonneg _)),
      div_mul_cancel₀ _ (by linarith)]
  have hg : ∀ y : planeWithoutOrigin, ‖g y‖ = (1 + 3 * ‖y.1‖) / (1 + ‖y.1‖) := fun y => by
    have h0 : 0 < ‖y.1‖ := norm_pos_iff.2 y.2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
  have hmf : ∀ x : Skein.RingGraph.region, f x ≠ 0 := fun x h => by
    have e := hf x
    rw [h, norm_zero] at e
    linarith [div_pos (show 0 < ‖x.1‖ - 1 by linarith [x.2.1])
      (show 0 < 3 - ‖x.1‖ by linarith [x.2.2])]
  have hmg : ∀ y : planeWithoutOrigin, g y ∈ Skein.RingGraph.region := fun y => by
    have h0 : 0 < ‖y.1‖ := norm_pos_iff.2 y.2
    refine ⟨?_, ?_⟩ <;> rw [hg]
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hsf : ∀ x : Skein.RingGraph.region, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun x => f x.1) x :=
    fun x => contMDiffAt_subtype_iff.2 <| contMDiffAt_iff_contDiffAt.2 <|
      ((((contDiffAt_norm ℝ (norm_pos_iff.1 (by linarith [x.2.1]))).sub contDiffAt_const).div
        (contDiffAt_const.sub (contDiffAt_norm ℝ (norm_pos_iff.1 (by linarith [x.2.1]))))
        (by linarith [x.2.2])).div (contDiffAt_norm ℝ (norm_pos_iff.1 (by linarith [x.2.1])))
        (by linarith [x.2.1])).smul contDiffAt_id
  have hsg : ∀ y : planeWithoutOrigin, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun y => g y.1) y :=
    fun y => contMDiffAt_subtype_iff.2 <| contMDiffAt_iff_contDiffAt.2 <|
      (((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_norm ℝ y.2))).div
        (contDiffAt_const.add (contDiffAt_norm ℝ y.2)) (by positivity)).div
        (contDiffAt_norm ℝ y.2) (norm_ne_zero_iff.2 y.2)).smul contDiffAt_id
  refine ⟨{
    toFun := fun x => ⟨f x, hmf x⟩
    invFun := fun y => ⟨g y, hmg y⟩
    left_inv := fun x => Subtype.ext ?_
    right_inv := fun y => Subtype.ext ?_
    contMDiff_toFun := fun x => (planeWithoutOrigin.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
      ((hsf x).continuousAt.codRestrict hmf) (hsf x)
    contMDiff_invFun := fun y =>
      (Skein.RingGraph.region.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
        ((hsg y).continuousAt.codRestrict hmg) (hsg y) }⟩
  · have h1 := x.2.1
    have h3 := x.2.2
    show ((1 + 3 * ‖f x‖) / (1 + ‖f x‖) / ‖f x‖) • f x = x.1
    rw [hf, smul_smul]
    refine (congrArg (· • x.1) ?_).trans (one_smul ℝ x.1)
    have : ‖x.1‖ - 1 ≠ 0 := by linarith
    have : 3 - ‖x.1‖ ≠ 0 := by linarith
    field_simp
    ring
  · have h0 : 0 < ‖y.1‖ := norm_pos_iff.2 y.2
    show ((‖g y‖ - 1) / (3 - ‖g y‖) / ‖g y‖) • g y = y.1
    rw [hg, smul_smul]
    refine (congrArg (· • y.1) ?_).trans (one_smul ℝ y.1)
    have : (1 + ‖y.1‖) ≠ 0 := by linarith
    field_simp
    ring

open Skein.StripGraphExamples in
/-- The space of the torus at a prime `p ≥ 5` has dimension `(p - 1) / 2`. -/
theorem finrank_torus {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    finrank ℂ (PointStateSpace p A (BandedPoints.empty flatTorusExtended)) = (p - 1) / 2 := by
  classical
  obtain ⟨o, H, ι, h₁, h₂, h₃, h₄, -, -, -, -, hH⟩ := exists_solidTorusModel_handlebody
  obtain ⟨φ⟩ := exists_diffeomorph_ring_planeWithoutOrigin
  let ψ := φ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  let ι' : Skein.RingGraph.region × ℝ → H.toBordismB.carrier := ι ∘ ψ
  have hι : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι' := fun q =>
    (ψ.isLocalDiffeomorph q).comp _ _ (h₁ _)
  have hr : range ι' = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ := by
    exact (ψ.surjective.range_comp ι).trans h₄
  have hconn : PreconnectedSpace Skein.RingGraph.region :=
    have : PreconnectedSpace planeWithoutOrigin := Subtype.preconnectedSpace
      (isConnected_compl_singleton_of_one_lt_rank (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).isPreconnected
    φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous
  have hι1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) 1 ι' :=
    hι.contMDiff.of_le (by norm_num)
  have hι2 : ∀ x, Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ι' x) :=
    fun x => (hι.mfderivToContinuousLinearEquiv (by norm_num) x).bijective
  let o₀ := (Manifold.Orientation.euclidean 2).restrictOpens Skein.RingGraph.region
  obtain ⟨o', ho'⟩ :
      ∃ o', (Skein.thickenedOrientation o').Preserves H.toBordismB.orientation ι' := by
    rcases Manifold.Orientation.eq_or_eq_neg (Skein.thickenedOrientation o₀)
        (H.toBordismB.orientation.comap ι' hι1 hι2) with h | h
    · exact ⟨o₀, (Manifold.Orientation.preserves_iff_eq_comap hι1 hι2).2 h⟩
    · refine ⟨-o₀, (Manifold.Orientation.preserves_iff_eq_comap hι1 hι2).2 ?_⟩
      rw [Skein.thickenedOrientation, Manifold.Orientation.neg_prod]
      exact (congrArg Neg.neg h).trans (Manifold.Orientation.neg_neg _)
  have hcard : ∀ v, (ring.halfEdges v).card = 2 :=
      fun v => Subsingleton.elim 0 v ▸ card_halfEdges_ring
  have hG : IsLollipopTree ring (id : Fin 1 → Fin 1) :=
    ⟨Skein.RingGraph.nonempty_homeomorph_region,
      support_ring.symm ▸ Skein.RingGraph.isDeformationRetract_ring, Function.injective_id,
      fun e => ⟨fun _ => ⟨e, rfl⟩, fun _ => rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩,
      fun ⟨v, hv⟩ => by rw [hcard] at hv; omega⟩
  obtain ⟨hx, Φ, -, hb⟩ := exists_lollipopBasis_proved p hp hp₅ A hA 1 le_rfl _ o' ring id hG
    (fun v h => by
      have := hcard v
      rw [Skein.StripGraph.halfEdges] at this
      omega)
    flatTorusExtended ExtendedSurface.empty H hH ι' hι (h₂.comp ψ.injective) ho' hr
  choose x hx' using fun σ : lollipopColourings ring (id : Fin 1 → Fin 1) p =>
    (hx σ.1 σ.2).exists
  obtain ⟨b, -⟩ := hb x hx'
  have : ConnectedSpace flatTorusExtended.surface.carrier :=
    Manifold.FlatTorus.circleProd.symm.surjective.connectedSpace
      Manifold.FlatTorus.circleProd.symm.continuous
  obtain ⟨n, b', hspan, -⟩ := exists_basis_lattice_proved p hp hp₅ A hA flatTorusExtended
    (BandedPoints.empty _) (fun i => i.elim0)
  have hli : LinearIndependent (integralRing p A) b' :=
    b'.linearIndependent.restrict_scalars (fun r s h => Subtype.ext (by simpa using h))
  let c := (Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
  have hst : lollipopColourings ring (id : Fin 1 → Fin 1) p ≃ Fin ((p - 1) / 2) :=
    have h0 : ∀ σ (i : Fin 1), stickColour ring (id : Fin 1 → Fin 1) σ i = 0 := fun σ i => by
      rw [stickColour, Finset.sum_eq_zero]
      exact fun h hh => absurd (Subsingleton.elim h.1 i) (Finset.mem_filter.1 hh).2
    { toFun := fun σ => ⟨σ.1 0, by
        obtain ⟨k, -, -, hk⟩ := σ.2.1 0
        exact hk⟩
      invFun := fun i => ⟨fun _ => i, fun _ => ⟨0, h0 _ _, Nat.zero_le _, i.2⟩,
        fun v hv => by rw [hcard] at hv; omega, fun v hv => by rw [hcard] at hv; omega⟩
      left_inv := fun σ => Subtype.ext (funext fun e => congrArg σ.1 (Subsingleton.elim 0 e))
      right_inv := fun _ => rfl }
  rw [finrank_eq_card_basis b', Fintype.card_congr (c.indexEquiv (b.reindex hst)),
    Fintype.card_fin]

end WRT.PointStateSpace
