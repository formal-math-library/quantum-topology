/-
The level with the circles of a node presented by round circles and crossings.
-/
import Canon.Bridge.Proofs.Kirby.PairPresentation
import Canon.Lemmas.Knot.TubeOffset
import Canon.Lemmas.Skein.SphereRotation
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.CrossingModel
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.HollowLevel
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.PoleChoice

/-!
# A node read on a link with dots

Let the cut of a node be the cut inside a hollow ball, and let its tubes be crossings with the
sphere of radius `ρ`, which on the unit sphere are joined, off the solid tori of the dots, to
tubes of the components without dots.  Then the level with the circles of the tubes is presented
by zero-framed round circles beside the crossings, and these together are a model of the link with
dots.

## Main results

* `HandleCalculus.exists_pairPresentation_of_crossings`
-/

open scoped Manifold ContDiff Real Topology
open Set Function Metric Filter
open Kirby (secondCoord)
open Canon (ClosedOrientedManifold SpatialFramedLink SphereThree toSphereThree)
open HandleCalculus.HollowCut (cutFun IsCutData)

noncomputable section

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : E4) 1

private theorem fact_finrank : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

attribute [local instance] fact_finrank

private theorem secondCoord_smul (r : ℝ) (x : E4) : secondCoord (r • x) = r • secondCoord x := by
  apply Complex.ext <;> simp [secondCoord]

/-- A rotation joined to the identity with the pole off the holes and off given curves. -/
private theorem exists_pole_path {k m : ℕ} {c : Fin k → ℂ} {ε μ ν ρ : ℝ}
    (h : IsCutData c ε μ ν ρ) (γ : Fin m → ℝ → E4) (hγ : ∀ j, ContDiff ℝ 1 (γ j)) :
    ∃ R : ℝ → E4 ≃ₗᵢ[ℝ] E4, R 0 = LinearIsometryEquiv.refl ℝ E4 ∧
      ContDiff ℝ ∞ (fun q : ℝ × E4 => R q.1 q.2) ∧
      0 < LinearMap.det ((R 1).toLinearEquiv : E4 →ₗ[ℝ] E4) ∧
      (∀ i, ν ≤ ‖ρ • poleCoord (R 1) - c i‖ ^ 2) ∧
      ∀ j t, R 1 (γ j t) ≠ SphereThree.northPole.1 := by
  obtain ⟨A, -, hAc, hAγ⟩ := exists_pole h γ hγ
  set q : S3 := ⟨A.symm SphereThree.northPole.1, mem_sphere_zero_iff_norm.2 (by
    rw [A.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 SphereThree.northPole.2)⟩
  obtain ⟨R, hR0, hR1, hRs⟩ := Skein.exists_rotation_path_pole q
  have hq : (R 1).symm SphereThree.northPole.1 = A.symm SphereThree.northPole.1 := by
    rw [LinearIsometryEquiv.symm_apply_eq, Knot.coe_northPole]
    exact hR1.symm.trans (by rw [← Knot.coe_northPole])
  refine ⟨R, hR0, hRs, Skein.det_pos_of_path hR0 hRs 1, fun i => ?_, fun j t e => hAγ j t ?_⟩
  · show ν ≤ ‖ρ • secondCoord ((R 1).symm _) - c i‖ ^ 2
    rw [hq]
    exact (hAc i).le
  · rw [← (R 1).eq_symm_apply, hq] at e
    rw [e, A.apply_symm_apply]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- Where the surgery map reads in the coordinates `g` as the rotation `A` back and the scaling,
it carries a framing vector to the scaled direction that the rotation carries to it. -/
private theorem tangentMap_band {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    {ψ : SphereThree → Y.carrier} {g : E4 → M} {ρ : ℝ} {A : E4 ≃ₗᵢ[ℝ] E4} {x v : E3}
    {Φ : ℝ × ℂ → E4} {p : ℝ × ℂ}
    (hjd : MDifferentiableAt (𝓡 3) (𝓡 4) j (ψ (toSphereThree x)))
    (hψ : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) x)
    (hev : j ∘ ψ ∘ toSphereThree =ᶠ[𝓝 x]
      g ∘ fun y => (ρ • (A.symm.toContinuousLinearEquiv : E4 →L[ℝ] E4)) (toSphereThree y).1)
    (hgd : MDifferentiableAt (𝓡 4) (𝓡 4) g (ρ • A.symm (toSphereThree x).1))
    (hΦ : DifferentiableAt ℝ Φ p) (hx : A.symm (toSphereThree x).1 = Φ p)
    (hv : fderiv ℝ (fun y => (toSphereThree y).1) x v = A (fderiv ℝ Φ p (0, 1))) :
    tangentMap (𝓡 3) (𝓡 4) j (tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ⟨x, v⟩) =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (g ∘ fun q => ρ • Φ q) ⟨p, ((0 : ℝ), (1 : ℂ))⟩ := by
  rw [← tangentMap_comp_at (⟨x, v⟩ : TangentBundle (𝓡 3) E3) hjd hψ]
  have hfst : ∀ {u : M} {v w : TangentSpace (𝓡 4) u}, v = w →
      (⟨u, v⟩ : TangentBundle (𝓡 4) M) = ⟨u, w⟩ := fun h => by rw [h]
  set S : E4 →L[ℝ] E4 := ρ • (A.symm.toContinuousLinearEquiv : E4 →L[ℝ] E4)
  have hd₁ := S.hasFDerivAt.comp x
    (Kirby.Straightening.contDiff_toSphereThree.differentiable (by simp) x).hasFDerivAt
  have hd₂ := (hΦ.hasFDerivAt (𝕜 := ℝ)).fun_const_smul ρ
  simp only [tangentMap]
  rw [hev.mfderiv_eq, hev.eq_of_nhds]
  simp only [comp_apply]
  rw [show S (toSphereThree x).1 = ρ • Φ p from congrArg (ρ • ·) hx]
  refine hfst ?_
  rw [mfderiv_comp x (show MDifferentiableAt (𝓡 4) (𝓡 4) g (S (toSphereThree x).1) from hgd)
      (show DifferentiableAt ℝ (fun y => S (toSphereThree y).1) x from
        hd₁.differentiableAt).mdifferentiableAt,
    mfderiv_comp p (show MDifferentiableAt (𝓡 4) (𝓡 4) g (ρ • Φ p) from hx ▸ hgd)
      hd₂.differentiableAt.mdifferentiableAt]
  simp only [mfderiv_eq_fderiv]
  rw [show S (toSphereThree x).1 = ρ • Φ p from congrArg (ρ • ·) hx]
  refine congrArg (fun u : E4 => mfderiv (𝓡 4) (𝓡 4) g (ρ • Φ p) u) ?_
  refine (DFunLike.congr_fun hd₁.fderiv v).trans (Eq.trans ?_
    (DFunLike.congr_fun hd₂.fderiv ((0 : ℝ), (1 : ℂ))).symm)
  show ρ • A.symm (fderiv ℝ (fun y => (toSphereThree y).1) x v) = ρ • _
  rw [hv, A.symm_apply_apply]
  rfl

/-- **The level of a node with crossings is presented by the link with dots.**  In the coordinates
`g` the cut is the cut inside a hollow ball around the centres of the dots and the tube `e₀ i` is
the crossing `ρ • P 0`; the tube systems `P u` stay off the solid tori of the dots and end about
the components without dots, with parallels of the tube `T₀`. -/
theorem exists_pairPresentation_of_crossings {o : Manifold.Orientation (𝓡 4) M}
    {N : Cerf.Node M} {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    (hN : N.IsRegular) (hj : IsLevelCopy N o Y j) {n m k : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) S3 n} (T₀ : Knot.Tube L.toLink) {d : Set (Fin n)}
    {c : Fin n → ℂ} {f : Fin m ↪ Fin n} {a : Fin k ↪ Fin n} (hf : range f = dᶜ)
    (ha : range a = d) {ε ε' μ ν ρ : ℝ} (hconf : Kirby.IsDotConfiguration (c '' d) ε)
    (hT₀ : ∀ i ∈ d,
      T₀ i '' (univ ×ˢ closedBall (0 : ℂ) 1) = {x : S3 | ‖secondCoord x - c i‖ ≤ ε})
    (h0 : ∀ i ∈ d, L.framing i = 0)
    (hlk : ∀ i ∉ d, (T₀.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (h : IsCutData (fun l => c (a l)) ε' μ ν ρ) {g : E4 → M}
    (hinj : InjOn g {p | cutFun (fun l => c (a l)) μ ν ρ p = 0})
    (hg : ∀ p, cutFun (fun l => c (a l)) μ ν ρ p = 0 → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g p)
    (hgo : ∀ p, cutFun (fun l => c (a l)) μ ν ρ p = 0 →
      (Manifold.Orientation.euclidean 4).PreservesAt o g p)
    (hlevel : N.level = g '' {p | cutFun (fun l => c (a l)) μ ν ρ p = 0})
    (hcut : ∀ p, cutFun (fun l => c (a l)) μ ν ρ p = 0 →
      N.cut ∘ g =ᶠ[𝓝 p] cutFun (fun l => c (a l)) μ ν ρ)
    (hnear : ∀ l, ‖ρ⁻¹ • c (a l) - c (a l)‖ < ε) (P : ℝ → Fin m → ℝ × ℂ → S3)
    (hP : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => P q.1 i q.2)
    (hper : ∀ u i s w, P u i (s + 2 * π, w) = P u i (s, w))
    (hPd : ∀ u i p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (P u i) p))
    (hPi : ∀ u i i' s s' w w', P u i (s, w) = P u i' (s', w') →
      i = i' ∧ w = w' ∧ ∃ k : ℤ, s - s' = k * (2 * π))
    (hoff : ∀ u i p l, ε < ‖secondCoord (P u i p : E4) - c (a l)‖)
    (hclear : ∀ i p l, ν ≤ ‖ρ • secondCoord (P 0 i p : E4) - c (a l)‖ ^ 2)
    (e₀ : Fin N.count ≃ Fin m) (htube : ∀ i p, N.tube i p = g (ρ • (P 0 (e₀ i) p : E4)))
    (hcore : ∀ i t, P 1 i (t, 0) = L.toLink (f i) t) {z : Fin m → ℂ} (hz : ∀ i, z i ≠ 0)
    (hpar : ∀ i t, P 1 i (t, 1) = T₀ (f i) (t, z i)) :
    ∃ (T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier) (F G : SpatialFramedLink)
      (e : Fin N.count ≃ Fin G.numComponents) (hFG : F.IsApart G) (b : Fin n → Bool)
      (q : Fin n ≃ Fin (F.join G hFG).numComponents),
      (∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t) ∧
        IsPairPresentation Y T F G e ∧ F.linkingMatrix = 0 ∧
        SpatialModel ⟨L.toLink.reorient b, L.framing⟩ (F.join G hFG) q ∧
        ∀ i, i ∈ d ↔ (q i).val < F.numComponents := by
  -- the moved tubes, starting at the link
  choose K Q hQ using fun u => Knot.Tube.exists_of_family (P (1 - u))
    (fun i => (hP i).comp (contMDiff_const.prodMk contMDiff_id)) (hper _) (hPd _) (hPi _)
  -- the circles, moved inside the solid tori of the dots
  set γ : ℝ → Fin k → ℂ :=
    fun u l => c (a l) + Real.smoothTransition u • (ρ⁻¹ • c (a l) - c (a l))
  obtain ⟨-, hε, hlt, hsep⟩ := hconf
  have hcd : ∀ l, c (a l) ∈ c '' d := fun l => mem_image_of_mem c (ha.subset (mem_range_self l))
  have hγc : ∀ u l, ‖γ u l - c (a l)‖ < ε := fun u l => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg u)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one u)).trans_lt
      (hnear l)
  have hca : Injective fun l => c (a l) := fun l l' e => by
    by_contra hne
    have := h.separated l l' hne
    simp only [show c (a l) = c (a l') from e, sub_self, norm_zero] at this
    linarith [Real.sqrt_nonneg ν]
  have hγ1 : γ 1 = fun l => ρ⁻¹ • c (a l) := funext fun l => by
    simp [γ, Real.smoothTransition.one]
  -- the pole and the surgery
  obtain ⟨R, hR0, hRs, hdet, hp, hpole⟩ := exists_pole_path h
    (fun i t => (Q 1 i (t, 0) : E4)) fun i =>
      ((contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp ((Q 1).contMDiff_self i))).comp
        (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  obtain ⟨ψ, σ, hgl, hjψ⟩ :=
    exists_isSurgeryGluing_of_cutFun hN hj h hinj hg hgo hlevel hcut hdet hp
  -- the model
  have hCS : IsCircleSystem (R 1) (γ 1) (√ν / ρ) := hγ1 ▸ isCircleSystem_of_isCutData h hp
  have hmodel := exists_spatialModel_of_crossings (γ := γ) T₀ ⟨(toFinite d).image c, hε, hlt, hsep⟩
    hT₀ h0 hlk hf ha Q
    (fun i => by
      simp only [hQ]
      exact (hP i).comp (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd))
    (fun i t => by rw [hQ, sub_zero]; exact hcore i t) hz
    (fun i t => by rw [hQ, sub_zero]; exact hpar i t)
    (fun l => contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const))
    (fun l => by simp [γ, Real.smoothTransition.zero])
    (fun u l => (norm_le_norm_add_norm_sub' _ (c (a l))).trans_lt (by
      linarith [hlt _ (hcd l), hγc u l]))
    (fun u l l' e => by
      by_contra hne
      have := hsep _ (hcd l) _ (hcd l') fun e' => hne (hca e')
      linarith [norm_sub_le_norm_sub_add_norm_sub (c (a l)) (γ u l) (c (a l')),
        norm_sub_rev (c (a l)) (γ u l), hγc u l, e ▸ hγc u l'])
    (fun u i t l e => by
      have := hoff (1 - u) i (t, 0) l
      rw [← hQ, e] at this
      exact absurd (hγc u l) this.le.not_gt)
    hR0 hRs hCS hpole
  have hQ1 : ∀ i, Q 1 i = P 0 i := fun i => by rw [hQ, sub_self]
  revert hCS
  rw [hγ1]
  intro hCS hmodel
  obtain ⟨G, e, hFG, b, q, hGc, hGd, hmod, hd⟩ := hmodel
  set F := roundFramedLink (isCircleSystem_of_isCutData h hp)
  refine ⟨fun i t => tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      (G.toFramedLink.band (e (e₀ i)) t), F, G, e₀.trans e, hFG, b, q, fun i t => ?_,
    ⟨?_, _, ψ, σ, hasTubeFramings_roundTube _, hgl, fun _ _ => rfl⟩,
    linkingMatrix_roundFramedLink _, hmod, hd⟩
  · -- the band of a crossing
    set x := G.curve (e (e₀ i)) t
    have hx : (R 1).symm (toSphereThree x).1 = P 0 (e₀ i) (2 * π * t, 0) := by
      rw [hGc, LinearIsometryEquiv.symm_apply_apply, hQ1]
    set U : Set E3 := toSphereThree ⁻¹' range ((Q 1).rotate (R 1) (e₀ i))
    have hxU : x ∈ U := ⟨(2 * π * t, 0), Subtype.ext (hGc (e₀ i) t).symm⟩
    have hU : IsOpen U :=
      (((Q 1).rotate (R 1)).isOpenMap (e₀ i)).isOpen_range.preimage Canon.continuous_toSphereThree
    have hUν : ∀ y ∈ U, ∀ l,
        ν ≤ ‖ρ • secondCoord ((R 1).symm (toSphereThree y).1) - c (a l)‖ ^ 2 := by
      rintro y ⟨p, hy⟩ l
      rw [show (toSphereThree y).1 = R 1 (Q 1 (e₀ i) p) from (congrArg Subtype.val hy).symm,
        LinearIsometryEquiv.symm_apply_apply, hQ1]
      exact hclear _ p l
    let S : E4 →L[ℝ] E4 := ρ • ((R 1).symm.toContinuousLinearEquiv : E4 →L[ℝ] E4)
    have hev : j ∘ ψ ∘ toSphereThree =ᶠ[𝓝 x] g ∘ fun y => S (toSphereThree y).1 :=
      eventually_of_mem (hU.mem_nhds hxU) fun y hy => hjψ _ (hUν y hy)
    have hq : toSphereThree x ∉ F.toLink.sphereImage := fun hm => by
      obtain ⟨l, hl⟩ := (mem_sphereImage_roundFramedLink_iff _ _).1 hm
      have := hUν x hxU l
      simp only [hl, smul_inv_smul₀ h.pos.ne', sub_self, norm_zero] at this
      nlinarith [h.nu_pos]
    have hψ : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) x :=
      ((hgl.exterior_localDiffeomorph _ hq).mdifferentiableAt (by simp)).comp x
        ((Canon.contMDiff_toSphereThree x).mdifferentiableAt (by simp))
    have hz0 : cutFun (fun l => c (a l)) μ ν ρ (S (toSphereThree x).1) = 0 := by
      have hn : ‖(P 0 (e₀ i) (2 * π * t, 0) : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 (P 0 _ _).2
      show cutFun _ μ ν ρ (ρ • (R 1).symm _) = 0
      rw [hx]
      have hs : ∀ l, ν ≤ ‖secondCoord (ρ • (P 0 (e₀ i) (2 * π * t, 0) : E4)) - c (a l)‖ ^ 2 :=
        fun l => by rw [secondCoord_smul]; exact hclear _ _ l
      rw [IsCutData.cutFun_eq_of_forall hs, norm_smul, hn, mul_one,
        Real.norm_of_nonneg h.pos.le, sub_self]
    have hnb : nodeBand N i t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (N.tube i)
        ⟨(2 * π * t, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
      rw [nodeBand, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      rfl
    have hΦ : ContDiff ℝ ∞ fun p => (P 0 (e₀ i) p : E4) := by
      rw [← hQ1]
      exact contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp ((Q 1).contMDiff_self (e₀ i)))
    rw [hnb, show N.tube i = g ∘ fun p => ρ • (P 0 (e₀ i) p : E4) from funext (htube i)]
    refine tangentMap_band (hj.1.mdifferentiableAt (by simp)) hψ hev
      ((hg _ hz0).mdifferentiableAt (by simp)) (hΦ.differentiable (by simp) _) hx ?_
    rw [← hQ1]
    exact hGd (e₀ i) t
  · rw [Set.disjoint_left]
    rintro y hy hy'
    obtain ⟨_, hp, rfl⟩ := hy
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨_, hp', hs⟩ := hy'
    obtain ⟨l, s, rfl⟩ := mem_iUnion.1 hp'
    exact hFG l i s t hs

end HandleCalculus

end
