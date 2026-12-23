import Canon.Other.Proofs.Lemmas.Manifold.BallsDiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.RadialPush
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPreimage
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Computable
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.TurnChart

/-!
# A reading that sees given balls in given charts

In a triple with a non-integral class the new cores of a surgery are pushed out of balls about
points of the graph along their radii, and the disc theorem then carries the balls to given balls
of the three-sphere. So the triple is read by a link that misses those balls, its charts being
seen there, with non-integral class on every new core.

## Main results

* `Canon.IsIsotopicToIdIn.loopHomologyClass_eq`
* `Canon.ColouredTriple.exists_surgery_charts`
-/

noncomputable section

open Set Function Topology Filter Metric
open scoped Real Manifold ContDiff

namespace Canon

open Link (tubeCover onSolidTorus onSolidTorus_tubeCover)
open Link.IsOpenTubeFamily (sphereTube)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An isotopy that leaves `Z` alone keeps the classes of loops off `Z`. -/
theorem IsIsotopicToIdIn.loopHomologyClass_eq {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    {Z U : Set M} {D : M → M} (hD : IsIsotopicToIdIn (𝓡 3) U D) (hU : U ⊆ Zᶜ) {c : ℝ → M}
    (hc : Continuous c) (hp : Periodic c 1) (hoff : ∀ t, c t ∉ Z) {γ₀ γ : C(Circle, ↥Zᶜ)}
    (h₀ : ∀ t : ℝ, (γ₀ (Circle.exp (2 * π * t)) : M) = c t)
    (h₁ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : M) = D (c t)) :
    loopHomologyClass γ₀ = loopHomologyClass γ := by
  obtain ⟨Ψ, hΨ, -, hΨ0, rfl, K, -, hKU, hfix⟩ := hD
  refine loopHomologyClass_eq_of_periodic (S := Zᶜ) (H := fun u t => Ψ u (c t))
    (hΨ.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd)))
    (fun u t => congrArg (Ψ u) (hp t)) (fun u _ t hm => ?_)
    (fun t => (h₀ t).trans (hΨ0 _).symm) fun t => h₁ t
  by_cases hK : Ψ u (c t) ∈ K
  · exact hU (hKU hK) hm
  · have he : c t = Ψ u (c t) := ((Ψ u).injective (hfix u _ hK)).symm
    exact hoff t (he ▸ hm)

/-- A closed set off `F` is pushed out of finitely many disjoint balls about points of `F`, in
each of which `F` is star-shaped, by one isotopy off `F`. -/
private theorem exists_isIsotopicToIdIn_off_closedBalls {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E3 M] {ι : Type*} [Finite ι] {φ : ι → E3 → M}
    (hφ : ∀ j, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ j)) (hinj : ∀ j, Injective (φ j)) {F K : Set M}
    (hF : IsClosed F) (hK : IsClosed K) (hFK : Disjoint F K) (h0 : ∀ j, φ j 0 ∈ F) {R : ℝ}
    (hd : Pairwise (Disjoint on fun j => φ j '' closedBall 0 R))
    (hstar : ∀ j x, φ j x ∈ F → ‖x‖ ≤ R → ∀ s ∈ Icc (0 : ℝ) 1, φ j (s • x) ∈ F) :
    ∃ D, IsIsotopicToIdIn (𝓡 3) Fᶜ D ∧ ∀ j, Disjoint (D '' K) (φ j '' closedBall 0 R) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ D, IsIsotopicToIdIn (𝓡 3) Fᶜ D ∧
      ∀ j ∈ s, Disjoint (D '' K) (φ j '' closedBall 0 R) by
    obtain ⟨D, hD, h⟩ := h Finset.univ
    exact ⟨D, hD, fun j => h j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, .id, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | @insert a s ha ih =>
    obtain ⟨D, hD, hDK⟩ := ih
    obtain ⟨e, rfl⟩ := hD.exists_diffeomorph
    set F' := F ∪ ⋃ j ∈ s, φ j '' closedBall 0 R
    have hF' : IsClosed F' := hF.union (s.finite_toSet.isClosed_biUnion fun j _ =>
      ((isCompact_closedBall 0 R).image (hφ j).contMDiff.continuous).isClosed)
    have heK : IsClosed (e '' K) := e.toHomeomorph.isClosed_image.2 hK
    have hd' : Disjoint F' (e '' K) := disjoint_union_left.2 ⟨disjoint_right.2 fun x hx hxF => by
        obtain ⟨y, hy, rfl⟩ := hx
        have h : e y = y := e.injective (hD.apply_of_notMem (x := e y) fun h' => h' hxF)
        exact disjoint_left.1 hFK (h ▸ hxF) hy,
      disjoint_iUnion₂_left.2 fun j hj => (hDK j hj).symm⟩
    obtain ⟨D', hD', hDK'⟩ := exists_isIsotopicToIdIn_off_closedBall (hφ a) (hinj a) hF' heK hd'
      (.inl (h0 a)) (R := R) fun x hx hxR t ht => hx.elim (fun h => .inl (hstar a x h hxR t ht))
        fun h => by
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
          exact absurd hxj (disjoint_left.1 (hd (ne_of_mem_of_not_mem hj ha).symm)
            ⟨x, mem_closedBall_zero_iff.2 hxR, rfl⟩)
    refine ⟨D' ∘ e, (hD'.mono (compl_subset_compl.2 subset_union_left)).comp hD, fun j hj => ?_⟩
    rw [image_comp]
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hDK'
    · refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ hz
      have hzF : D' y ∈ F' := .inr (mem_iUnion₂.2 ⟨j, hj, hz⟩)
      have h := hD'.bijective.1 (hD'.apply_of_notMem fun h' => h' hzF)
      exact disjoint_left.1 hd' (h ▸ hzF) hy

/-- An open set that holds the closed ball of radius four holds an open ball of larger radius. -/
private lemma eventually_ball_subset {W : Set E3} (hW : IsOpen W)
    (h : closedBall (0 : E3) 4 ⊆ W) : ∀ᶠ R in 𝓝[>] (4 : ℝ), ball (0 : E3) R ⊆ W := by
  obtain ⟨ε, hε, hεW⟩ := (isCompact_closedBall (0 : E3) 4).exists_thickening_subset_open hW h
  rw [thickening_closedBall hε (by norm_num)] at hεW
  filter_upwards [Ioo_mem_nhdsGT (show (4 : ℝ) < ε + 4 by linarith)] with R hR
  exact (ball_subset_ball hR.2.le).trans hεW

/-- Continuous images of closed balls that are disjoint from each other and from a closed set stay
so for balls slightly larger. -/
private lemma eventually_disjoint_balls {T : Type*} [TopologicalSpace T] [T2Space T] {ι : Type*}
    [Finite ι] {f : ι → E3 → T} (hf : ∀ j, Continuous (f j))
    (hd : Pairwise (Disjoint on fun j => f j '' closedBall 0 4)) {K : Set T} (hK : IsClosed K)
    (hKd : ∀ j, Disjoint K (f j '' closedBall 0 4)) :
    ∀ᶠ R in 𝓝[>] (4 : ℝ), Pairwise (Disjoint on fun j => f j '' ball 0 R) ∧
      ∀ j, Disjoint K (f j '' ball 0 R) := by
  refine .and ?_ (eventually_all.2 fun j => ?_)
  · refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    rcases eq_or_ne i j with rfl | hij
    · exact .of_forall fun _ h => absurd rfl h
    obtain ⟨U, V, hU, hV, hUs, hVs, hUV⟩ := generalized_tube_lemma
      (isCompact_closedBall (0 : E3) 4) (isCompact_closedBall (0 : E3) 4)
      (isOpen_ne_fun ((hf i).comp continuous_fst) ((hf j).comp continuous_snd))
      fun p hp => fun e : f i p.1 = f j p.2 =>
        disjoint_left.1 (hd hij) ⟨p.1, hp.1, rfl⟩ ⟨p.2, hp.2, e.symm⟩
    filter_upwards [eventually_ball_subset hU hUs, eventually_ball_subset hV hVs] with R hi hj _
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
    exact hUV (mk_mem_prod (hi hv) (hj hw)) e.symm
  · filter_upwards [eventually_ball_subset (hK.isOpen_compl.preimage (hf j)) fun v hv hm =>
      disjoint_left.1 (hKd j) hm ⟨v, hv, rfl⟩] with R hR
    refine disjoint_right.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hR hv

/-- Space squeezed into the ball of radius `R > 4`, so that the unit ball goes over the closed
ball of radius four. -/
private lemma exists_squeeze_ball {R : ℝ} (hR : 4 < R) :
    ∃ ρ : E3 → E3, Injective ρ ∧ (∀ v, ρ v ∈ ball (0 : E3) R) ∧
      (∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ρ v ∧
        PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) ρ v) ∧
      closedBall (0 : E3) 4 ⊆ ρ '' ball (0 : E3) 1 := by
  have hR0 : 0 < R := by linarith
  set U := OpenPartialHomeomorph.univBall (0 : E3) R
  have hsub : closedBall (0 : E3) 4 ⊆ U.target := by
    rw [OpenPartialHomeomorph.univBall_target _ hR0]
    exact closedBall_subset_ball hR
  obtain ⟨b, hb⟩ := (((isCompact_closedBall (0 : E3) 4).image_of_continuousOn
    (U.continuousOn_symm.mono hsub)).isBounded).subset_closedBall 0
  set m := |b| + 1
  have hm : 0 < m := by positivity
  have hs : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun w : E3 => m • w) v := fun v =>
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E3)
      (Units.mk0 m hm.ne')).toDiffeomorph.isLocalDiffeomorph v
  have hUl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ U := fun v => isLocalDiffeomorphAt_univBall hR0 v
  refine ⟨fun v => U (m • v), fun v w e => smul_right_injective E3 hm.ne' (U.injOn ?_ ?_ e),
    fun v => ?_, fun v => ⟨(hs v).comp (hg := hUl _), ?_⟩, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.univBall_source]; trivial
  · rw [OpenPartialHomeomorph.univBall_source]; trivial
  · have h := U.map_source (x := m • v) (by
      rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rwa [OpenPartialHomeomorph.univBall_target _ hR0] at h
  · refine PreservesOrientationAt.comp (isOrientationPreserving_univBall hR0 _) ?_
      ((hUl _).mdifferentiableAt (by simp)) ((hs v).mdifferentiableAt (by simp))
    show PreservesOrientation _ _ _
    rw [show differential (𝓡 3) (𝓡 3) (fun w : E3 => m • w) v = m • ContinuousLinearMap.id ℝ E3
      from mfderiv_eq_fderiv.trans ((hasFDerivAt_id v).const_smul m).fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    simp [LinearMap.det_smul, hm]
  · refine ⟨m⁻¹ • U.symm y, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm.le),
        inv_mul_lt_iff₀ hm, mul_one]
      have := mem_closedBall_zero_iff.1 (hb (mem_image_of_mem _ hy))
      exact lt_of_le_of_lt (this.trans (le_abs_self b)) (lt_add_one _)
    · simp only
      rw [smul_inv_smul₀ hm.ne', U.right_inv (hsub hy)]

/-- Surgery data moved by a diffeomorphism of the sphere so that finitely many balls, on which it
is the inverse of given charts, are seen in given charts, tubes and cores being kept. -/
private theorem exists_gluing_charts {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) N} {n : ℕ}
    {T : Fin n → Circle × ℂ → SphereThree} {σ : Fin n → Circle × ℂ → N} {ψ : SphereThree → N}
    (h : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) o T σ ψ) {l : ℕ}
    {a b : Fin l → E3 → SphereThree}
    (ha : ∀ j v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (a j) v ∧ Injective (a j) ∧
      PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) (a j) v)
    (hb : ∀ j v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b j) v ∧ Injective (b j) ∧
      PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) (b j) v)
    (had : Pairwise (Disjoint on fun j => a j '' ball 0 2))
    (hbd : Pairwise (Disjoint on fun j => b j '' ball 0 2))
    (hT : ∀ i j, Disjoint (range (T i)) (a j '' ball 0 1))
    (hN : ∃ j, SphereThree.northPole ∈ b j '' ball 0 1) :
    ∃ (L : SpatialFramedLink) (hn : L.numComponents = n)
      (τ : Fin L.numComponents → ℝ × ℂ → E3) (ψ' : SphereThree → N),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing o τ ψ' (fun i => σ (Fin.cast hn i) ∘ tubeCover) ∧
      ∀ j, ∀ v ∈ ball (0 : E3) 1, b j v ∉ L.toLink.sphereImage ∧ ψ' (b j v) = ψ (a j v) := by
  have : ConnectedSpace GreatCircle.sphereManifold.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨Φ, hΦ, hΦab⟩ := exists_diffeomorph_eqOn_balls (C := GreatCircle.sphereManifold)
    (g := a) (g' := b) (fun j => ⟨(ha j 0).2.1.injOn, fun v _ => ⟨(ha j v).1, (ha j v).2.2⟩⟩)
    (fun j => ⟨(hb j 0).2.1.injOn, fun v _ => ⟨(hb j v).1, (hb j v).2.2⟩⟩) had hbd
  have hmiss : ∀ i j q, ∀ v ∈ ball (0 : E3) 1, Φ (T i q) ≠ b j v := fun i j q v hv e => by
    rw [← hΦab j v hv] at e
    exact disjoint_left.1 (hT i j) ⟨q, rfl⟩ ⟨v, hv, (Φ.injective e).symm⟩
  obtain ⟨j₀, v₀, hv₀, hjN⟩ := hN
  obtain ⟨L, hn, τ, hτ, hg, hsph⟩ := (h.comp_diffeomorph Φ hΦ).exists_spatialFramedLink_tubes
    fun i q e => hmiss i j₀ q v₀ hv₀ (e.trans hjN.symm)
  refine ⟨L, hn, τ, _, hτ, hg, fun j v hv => ⟨fun hm => ?_, ?_⟩⟩
  · obtain ⟨i, z, hz⟩ := hτ.1.mem_sphereImage_iff.1 hm
    rw [hsph i] at hz
    exact hmiss _ j _ v hv hz
  · show ψ (Φ.symm (b j v)) = ψ (a j v)
    rw [← hΦab j v hv, Φ.symm_apply_apply]

namespace ColouredTriple

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- **A reading that sees given balls in given charts.** A connected compatible triple with a
non-integral class is surgery on a framed link that misses given disjoint balls of the sphere,
which are carried onto given balls of the triple about points of the graph as their charts say,
with non-integral class on every new core off the graph; the pole goes off the graph unless it
lies in one of the balls. -/
theorem exists_surgery_charts
    (hread : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
      ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
        (ψ : SphereThree → X.manifold.carrier)
        (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
        (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        L.toLink.HasTubeFramings τ L.framingNumber ∧
        L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g)
    (X : ColouredTriple r) (hc : ConnectedSpace X.manifold.carrier) (hX : X.IsCompatible)
    (hω : ∃ γ : C(Circle, ↥X.graph.imageᶜ),
      ∀ m : ℤ, X.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
    {l : ℕ} {φ : Fin l → E3 → X.manifold.carrier} (hφ : ∀ j, X.IsBallChart (φ j))
    (hφd : Pairwise (Disjoint on fun j => φ j '' closedBall 0 4))
    {k : Fin l → E3 → SphereThree} (hk : ∀ j, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (k j) ∧
      Injective (k j) ∧
      IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3) (k j))
    (hkd : Pairwise (Disjoint on fun j => k j '' closedBall 0 4)) :
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧
      (∀ i t, σ i (t, 0) ∉ X.graph.image) ∧
      (∀ i (γ : C(Circle, ↥X.graph.imageᶜ)),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) = σ i (t, 0)) →
          X.omega (loopHomologyClass γ) ∉ integralDegrees) ∧
      (∀ j, ∀ v ∈ closedBall (0 : E3) 4, k j v ∉ L.toLink.sphereImage ∧ ψ (k j v) = φ j v) ∧
      ((∀ j, SphereThree.northPole ∉ k j '' closedBall 0 4) →
        ψ SphereThree.northPole ∉ X.graph.image) := by
  -- a reading without integral degrees
  obtain ⟨L₁, τ₁, ψ₁, σ₁, G₁, g₁, hτ₁, hg₁, hR₁⟩ := hread X hc hX
  obtain ⟨L, τ, ψ, σ, G, g, hτ, hg, hR, hgI⟩ :
      ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
        (ψ : SphereThree → X.manifold.carrier)
        (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
        (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        L.toLink.HasTubeFramings τ L.framingNumber ∧
        L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g ∧
          ∀ i, g i ∉ integralDegrees := by
    rcases hR₁.exists_isReadBy_computable hg₁ hτ₁ hX hω with
      ⟨-, hn⟩ | ⟨L', τ', ψ', σ', G', g', -, hτ', hg', hR', hI⟩
    · exact ⟨L₁, τ₁, ψ₁, σ₁, G₁, g₁, hτ₁, hg₁, hR₁, fun i => (Fin.cast hn i).elim0⟩
    · exact ⟨L', τ', ψ', σ', G', g', hτ', hg', hR', fun i => notMem_integralDegrees.2 (hI i)⟩
  -- cores and pole are pushed out of the balls
  set K := (⋃ i, range fun t => σ i (t, 0)) ∪ {ψ SphereThree.northPole}
  have hσc : ∀ i, Continuous fun t => σ i (t, 0) := fun i =>
    (continuous_iff_continuousAt.2 fun q =>
      (hg.solid_localDiffeomorph i q).contMDiffAt.continuousAt).comp
      (continuous_id.prodMk continuous_const)
  have hσp : ∀ i, Periodic (fun t => σ i (t, 0)) 1 := fun i t => hg.solid_periodic i t 0
  have hK : IsClosed K := IsClosed.union (isClosed_iUnion_of_finite fun i => by
    rw [← (hσp i).image_Icc one_pos 0]
    exact (isCompact_Icc.image (hσc i)).isClosed) isClosed_singleton
  have hKg : Disjoint X.graph.image K := disjoint_right.2 fun x hx hxg => by
    rcases hx with hx | rfl
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact hR.core_notMem_graph hg i t hxg
    · exact hR.pole_notMem_graph hg hxg
  obtain ⟨D, hD, hDK⟩ := exists_isIsotopicToIdIn_off_closedBalls
    (fun j => (hφ j).isLocalDiffeomorph) (fun j => (hφ j).injective)
    X.graph.isCompact_image.isClosed hK hKg (fun j => (hφ j).center_mem) hφd
    fun j x hx hx4 => (hφ j).star x (mem_closedBall_zero_iff.2 hx4) hx
  obtain ⟨D, rfl⟩ := hD.exists_diffeomorph
  have hDg : ∀ x, D x ∈ X.graph.image → x ∈ X.graph.image := fun x hx => by
    have h := D.injective (hD.apply_of_notMem (x := D x) fun h => h hx)
    rwa [← h]
  have hg₂ := hg.postcomp_diffeomorph D hD.isCompactlyIsotopicToId.isOrientationPreserving
  have hpole : D (ψ SphereThree.northPole) ∉ X.graph.image := fun h =>
    hR.pole_notMem_graph hg (hDg _ h)
  obtain ⟨G₂, g₂, hR₂, hI₂⟩ := exists_isReadBy_of_core_class hg₂
    (fun i t h => hR.core_notMem_graph hg i t (hDg _ h)) hpole fun i γ hγ => by
      obtain ⟨γ₀, hγ₀⟩ := exists_circleLoop (S := X.graph.imageᶜ) (hσc i) (hσp i)
        (hR.core_notMem_graph hg i)
      rw [← hD.loopHomologyClass_eq subset_rfl (hσc i) (hσp i) (hR.core_notMem_graph hg i) hγ₀ hγ]
      exact fun h => hgI i ((hR.degree_mem_iff hg i hγ₀).2 h)
  -- the balls pulled back to the sphere
  set ψ₂ := D ∘ ψ
  set σ₂ := fun i => D ∘ σ i
  set K₂ := (⋃ i, range fun t => σ₂ i (t, 0)) ∪ {ψ₂ SphereThree.northPole}
  have hK₂ : K₂ = D '' K := by
    simp only [K, K₂, image_union, image_iUnion, image_singleton, ← range_comp]
    rfl
  have hφc : ∀ j, Continuous (φ j) := fun j => (hφ j).isLocalDiffeomorph.contMDiff.continuous
  have hkc : ∀ j, Continuous (k j) := fun j => (hk j).1.contMDiff.continuous
  obtain ⟨P, hPc, hPk, hPN⟩ : ∃ P : Set SphereThree, IsClosed P ∧
      (∀ j, Disjoint P (k j '' closedBall 0 4)) ∧
      ((∀ j, SphereThree.northPole ∉ k j '' closedBall 0 4) → SphereThree.northPole ∈ P) := by
    by_cases h : ∀ j, SphereThree.northPole ∉ k j '' closedBall 0 4
    · exact ⟨{SphereThree.northPole}, isClosed_singleton,
        fun j => disjoint_singleton_left.2 (h j), fun _ => rfl⟩
    · exact ⟨∅, isClosed_empty, fun _ => empty_disjoint _, fun h' => absurd h' h⟩
  have he₁ : ∀ᶠ R in 𝓝[>] (4 : ℝ), 4 < R := self_mem_nhdsWithin
  obtain ⟨R₀, hR₀, ⟨hdφ, hKφ⟩, hdk, hPR⟩ := (he₁.and ((eventually_disjoint_balls hφc hφd
    (K := K₂) (hK₂ ▸ D.toHomeomorph.isClosed_image.2 hK) fun j => hK₂ ▸ hDK j).and
      (eventually_disjoint_balls hkc hkd hPc hPk))).exists
  set R := (4 + R₀) / 2
  have hRR : closedBall (0 : E3) R ⊆ ball 0 R₀ := closedBall_subset_ball (by
    simp only [R]; linarith)
  obtain ⟨ρ, hρi, hρm, hρ, hρc⟩ := exists_squeeze_ball (show (4 : ℝ) < R by
    simp only [R]; linarith)
  have hρR : ∀ v, ρ v ∈ ball (0 : E3) R₀ := fun v => hRR (ball_subset_closedBall (hρm v))
  -- the inverse of the gluing on the balls
  obtain ⟨τa, σa, hτa, hga, hla, -⟩ := hg₂.exists_oriented_avoiding hτ isClosed_empty
    (empty_disjoint _)
  have gF := hga.isFramedSurgeryGluing hla
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  obtain ⟨f, hf, -⟩ := gF.exists_rightInverse
  have hcore : (⋃ i, coreCircle (sphereTube τa i)) = L.toLink.sphereImage := by
    ext q
    simp [coreCircle, hga.tubes.mem_sphereImage_iff]
  have hV : ∀ j, ∀ v ∈ ball (0 : E3) R₀,
      φ j v ∈ (⋃ i, coreCircle (onSolidTorus (σa i)))ᶜ := fun j v hv hm => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    obtain ⟨⟨t, w⟩, e⟩ := Link.surjective_tubeCover ((z, 0) : Circle × ℂ)
    obtain rfl : w = 0 := congrArg Prod.snd e
    have hz' : σa i (t, 0) = φ j v :=
      (onSolidTorus_tubeCover (hga.solid_periodic i) (t, 0)).symm.trans
        ((congrArg (onSolidTorus (σa i)) e).trans hz)
    rcases hg₂.cover (σa i (t, 0)) with ⟨q, hq, e'⟩ | ⟨i', t', e'⟩
    · exact hga.core_notMem i t ⟨q, hq, e'⟩
    · exact disjoint_left.1 (hKφ j) (.inl (mem_iUnion.2 ⟨i', t', e'⟩)) ⟨v, hv, hz'.symm⟩
  have hfφ : ∀ j, ∀ v ∈ ball (0 : E3) R₀,
      f (φ j v) ∉ L.toLink.sphereImage ∧ ψ₂ (f (φ j v)) = φ j v := fun j v hv =>
    ⟨hcore ▸ (hf _ (hV j v hv)).1, (hf _ (hV j v hv)).2.1⟩
  set a : Fin l → E3 → SphereThree := fun j v => f (φ j (ρ v))
  set b : Fin l → E3 → SphereThree := fun j v => k j (ρ v)
  have ha : ∀ j v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (a j) v ∧ Injective (a j) ∧
      PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) (a j) v :=
    fun j v => by
    obtain ⟨-, -, hfl, hfo⟩ := hf _ (hV j _ (hρR v))
    have hφl := (hφ j).isLocalDiffeomorph (ρ v)
    have hc := (hρ v).1.comp (hg := hφl)
    refine ⟨hc.comp (hg := hfl), fun x y e => hρi ((hφ j).injective ?_), ?_⟩
    · rw [← (hfφ j _ (hρR x)).2, ← (hfφ j _ (hρR y)).2]
      exact congrArg ψ₂ e
    · exact PreservesOrientationAt.comp hfo (PreservesOrientationAt.comp ((hφ j).positive _)
        (hρ v).2 (hφl.mdifferentiableAt (by simp))
        ((hρ v).1.mdifferentiableAt (by simp))) (hfl.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))
  have hb : ∀ j v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b j) v ∧ Injective (b j) ∧
      PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) (b j) v :=
    fun j v => ⟨(hρ v).1.comp (hg := (hk j).1 _), (hk j).2.1.comp hρi,
      PreservesOrientationAt.comp ((hk j).2.2 _) (hρ v).2 (((hk j).1 _).mdifferentiableAt (by simp))
        ((hρ v).1.mdifferentiableAt (by simp))⟩
  -- the closed balls in the sphere, and a ball about the pole
  have hCR : ∀ j, IsCompact ((f ∘ φ j) '' closedBall 0 R) := fun j =>
    (isCompact_closedBall (0 : E3) R).image_of_continuousOn fun v hv =>
      (((hf _ (hV j v (hRR hv))).2.2.1.contMDiffAt.continuousAt).comp
        (hφc j).continuousAt).continuousWithinAt
  set A := (⋃ j, (f ∘ φ j) '' closedBall 0 R) ∪ ⋃ j, k j '' closedBall 0 R with hA
  have hAc : IsClosed A := (isClosed_iUnion_of_finite fun j => (hCR j).isClosed).union
    (isClosed_iUnion_of_finite fun j => ((isCompact_closedBall 0 R).image (hkc j)).isClosed)
  have hfA : ∀ j v, a j v ∈ A := fun j v =>
    .inl (mem_iUnion.2 ⟨j, ρ v, ball_subset_closedBall (hρm v), rfl⟩)
  have hbA : ∀ j v, b j v ∈ A := fun j v =>
    .inr (mem_iUnion.2 ⟨j, ρ v, ball_subset_closedBall (hρm v), rfl⟩)
  have had : Pairwise (Disjoint on fun j => a j '' ball 0 2) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
    refine disjoint_left.1 (hdφ hij) ⟨_, hρR x, rfl⟩ ⟨_, hρR y, ?_⟩
    rw [← (hfφ j _ (hρR y)).2, ← (hfφ i _ (hρR x)).2]
    exact congrArg ψ₂ e
  have hbd : Pairwise (Disjoint on fun j => b j '' ball 0 2) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
    exact disjoint_left.1 (hdk hij) ⟨_, hρR x, rfl⟩ ⟨_, hρR y, e⟩
  set C₀ := ⋃ j, (f ∘ φ j) '' closedBall 0 R
  have hC₀ : IsClosed C₀ := isClosed_iUnion_of_finite fun j => (hCR j).isClosed
  have hC₀L : Disjoint C₀ L.toLink.sphereImage := disjoint_left.2 fun x hx => by
    obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 hx
    exact (hfφ j v (hRR hv)).1
  have aC₀ : ∀ j v, a j v ∈ C₀ := fun j v =>
    mem_iUnion.2 ⟨j, ρ v, ball_subset_closedBall (hρm v), rfl⟩
  have key : ∀ {m : ℕ} (a' b' : Fin m → E3 → SphereThree),
      (∀ j v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (a' j) v ∧ Injective (a' j) ∧
        PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) (a' j) v) →
      (∀ j v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b' j) v ∧ Injective (b' j) ∧
        PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) (b' j) v) →
      Pairwise (Disjoint on fun j => a' j '' ball 0 2) →
      Pairwise (Disjoint on fun j => b' j '' ball 0 2) →
      ∀ C : Set SphereThree, IsClosed C → Disjoint C L.toLink.sphereImage →
      (∀ j, a' j '' ball 0 1 ⊆ C) → (∃ j, SphereThree.northPole ∈ b' j '' ball 0 1) →
      ∃ (L' : SpatialFramedLink) (τ' : Fin L'.numComponents → ℝ × ℂ → E3)
        (ψ' : SphereThree → X.manifold.carrier)
        (σ' : Fin L'.numComponents → ℝ × ℂ → X.manifold.carrier),
        L'.toLink.HasTubeFramings τ' L'.framingNumber ∧
        L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ' ∧
        (∀ i t, σ' i (t, 0) ∉ X.graph.image) ∧
        (∀ i (γ : C(Circle, ↥X.graph.imageᶜ)),
          (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) = σ' i (t, 0)) →
            X.omega (loopHomologyClass γ) ∉ integralDegrees) ∧
        ∀ j, ∀ v ∈ ball (0 : E3) 1, b' j v ∉ L'.toLink.sphereImage ∧
          ψ' (b' j v) = ψ₂ (a' j v) := by
    intro m a' b' ha' hb' had' hbd' C hC hCL haC hN
    obtain ⟨τb, σb, hτb, hgb, hlb, hTC⟩ := hga.exists_oriented_avoiding hτa hC hCL
    obtain ⟨L', hn, τ', ψ', hτ', hg', hv'⟩ := exists_gluing_charts
      (hgb.isFramedSurgeryGluing hlb) ha' hb' had' hbd'
      (fun i j => (hTC i).mono_right (haC j)) hN
    have hσ : ∀ i t, (onSolidTorus (σb (Fin.cast hn i)) ∘ tubeCover) (t, 0) =
        σb (Fin.cast hn i) (t, 0) := fun i t =>
      onSolidTorus_tubeCover (hgb.solid_periodic _) (t, 0)
    refine ⟨L', τ', ψ', _, hτ', hg', fun i t h => ?_, fun i γ hγ => ?_, hv'⟩
    · exact hR₂.core_notMem_graph hgb _ t (hσ i t ▸ h)
    · exact fun h => hI₂ (Fin.cast hn i)
        ((hR₂.degree_mem_iff hgb _ fun t => (hγ t).trans (hσ i t)).2 h)
  have hball : ∀ j, ∀ v ∈ closedBall (0 : E3) 4, ∃ w ∈ ball (0 : E3) 1,
      b j w = k j v ∧ ψ₂ (a j w) = φ j v := fun j v hv => by
    obtain ⟨w, hw, rfl⟩ := hρc hv
    exact ⟨w, hw, rfl, (hfφ j _ (hρR w)).2⟩
  by_cases hN : ∀ j, SphereThree.northPole ∉ k j '' closedBall 0 4
  · have hNA : SphereThree.northPole ∉ A := fun h => by
      rcases h with h | h <;> obtain ⟨j, v, hv, e⟩ := mem_iUnion.1 h
      · exact disjoint_left.1 (hKφ j) (.inr rfl) ⟨v, hRR hv,
          ((hfφ j v (hRR hv)).2.symm.trans (congrArg ψ₂ e))⟩
      · exact disjoint_left.1 (hPR j) (hPN hN) ⟨v, hRR hv, e⟩
    have hW : IsOpen (turnChart ⁻¹' (A ∪ L.toLink.sphereImage)ᶜ) :=
      (hAc.union L.toLink.isClosed_sphereImage).isOpen_compl.preimage
        isLocalDiffeomorph_turnChart.contMDiff.continuous
    obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW 0 (by
      simpa [turnChart_zero, hNA] using L.toLink.northPole_notMem_sphereImage)
    set c : E3 → SphereThree :=
      fun v => turnChart (OpenPartialHomeomorph.univBall (0 : E3) (δ / 2) v)
    have hcm : ∀ v, OpenPartialHomeomorph.univBall (0 : E3) (δ / 2) v ∈ ball (0 : E3) (δ / 2) :=
      fun v => by
      have h := (OpenPartialHomeomorph.univBall (0 : E3) (δ / 2)).map_source (x := v) (by
        rw [OpenPartialHomeomorph.univBall_source]; trivial)
      rwa [OpenPartialHomeomorph.univBall_target _ (half_pos hδ)] at h
    have hcA : ∀ v, c v ∉ A := fun v h =>
      hδW (ball_subset_ball (by linarith) (hcm v)) (.inl h)
    have hc : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c v ∧ Injective c ∧
        PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3) c v :=
      fun v => ⟨(isLocalDiffeomorphAt_univBall (half_pos hδ) v).comp
          (hg := isLocalDiffeomorph_turnChart _),
        fun x y e => (OpenPartialHomeomorph.univBall (0 : E3) (δ / 2)).injOn
          (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
          (by rw [OpenPartialHomeomorph.univBall_source]; trivial) (turnChart_injective e),
        PreservesOrientationAt.comp (g := turnChart)
          (f := OpenPartialHomeomorph.univBall (0 : E3) (δ / 2))
          (isOrientationPreserving_turnChart _) (isOrientationPreserving_univBall (half_pos hδ) v)
          ((isLocalDiffeomorph_turnChart _).mdifferentiableAt (by simp))
          ((isLocalDiffeomorphAt_univBall (half_pos hδ) v).mdifferentiableAt (by simp))⟩
    have hpair : ∀ e : Fin l → E3 → SphereThree, (∀ j v, e j v ∈ A) →
        Pairwise (Disjoint on fun j => e j '' ball 0 2) →
        Pairwise (Disjoint on fun j =>
          (Fin.snoc e c : Fin (l + 1) → E3 → SphereThree) j '' ball 0 2) :=
      fun e he hd i j hij => by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · exact absurd rfl hij
      · simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
        refine disjoint_left.2 ?_
        rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
        exact hcA x ((show e _ y = c x from h) ▸ he _ y)
      · simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
        refine disjoint_right.2 ?_
        rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
        exact hcA x ((show e _ y = c x from h) ▸ he _ y)
      · simpa only [Function.onFun, Fin.snoc_castSucc] using
          hd fun h => hij (congrArg Fin.castSucc h)
    set C := C₀ ∪ turnChart '' closedBall 0 (δ / 2)
    have hc0 : c 0 = SphereThree.northPole := by
      simp [c, OpenPartialHomeomorph.univBall_apply_zero, turnChart_zero]
    obtain ⟨L', τ', ψ', σ', hτ', hg', hgr, hcl, hv⟩ := key (Fin.snoc a c) (Fin.snoc b c)
      (fun j v => by
        induction j using Fin.lastCases
        · simpa using hc v
        · simpa using ha _ v)
      (fun j v => by
        induction j using Fin.lastCases
        · simpa using hc v
        · simpa using hb _ v)
      (hpair a hfA had) (hpair b hbA hbd) C
      (hC₀.union ((isCompact_closedBall (0 : E3) (δ / 2)).image
        isLocalDiffeomorph_turnChart.contMDiff.continuous).isClosed)
      (disjoint_union_left.2 ⟨hC₀L, disjoint_left.2 fun x hx hm => by
        obtain ⟨v, hv, rfl⟩ := hx
        exact hδW (closedBall_subset_ball (by linarith) hv) (.inr hm)⟩)
      (fun j => by
        induction j using Fin.lastCases
        · rintro _ ⟨v, -, rfl⟩
          simp only [Fin.snoc_last]
          exact .inr ⟨_, ball_subset_closedBall (hcm v), rfl⟩
        · rintro _ ⟨v, -, rfl⟩
          simp only [Fin.snoc_castSucc]
          exact .inl (aC₀ _ v))
      ⟨Fin.last l, 0, mem_ball_self one_pos, by simpa using hc0⟩
    refine ⟨L', τ', ψ', σ', hτ', hg', hgr, hcl, fun j v hv4 => ?_, fun _ => ?_⟩
    · obtain ⟨w, hw, hbw, haw⟩ := hball j v hv4
      have h := hv j.castSucc w hw
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hbw, haw] at h
      exact h
    · have h := (hv (Fin.last l) 0 (mem_ball_self one_pos)).2
      rw [Fin.snoc_last, Fin.snoc_last, hc0] at h
      rw [h]
      exact hpole
  · obtain ⟨L', τ', ψ', σ', hτ', hg', hgr, hcl, hv⟩ := key a b ha hb had hbd C₀ hC₀ hC₀L
      (fun j => image_subset_iff.2 fun v _ => aC₀ j v) (by
        obtain ⟨j, hj⟩ := not_forall.1 hN
        obtain ⟨v, hv, e⟩ := not_not.1 hj
        obtain ⟨w, hw, hbw, -⟩ := hball j v hv
        exact ⟨j, w, hw, hbw.trans e⟩)
    refine ⟨L', τ', ψ', σ', hτ', hg', hgr, hcl, fun j v hv4 => ?_, fun h => absurd h hN⟩
    obtain ⟨w, hw, hbw, haw⟩ := hball j v hv4
    obtain ⟨h1, h2⟩ := hv j w hw
    exact ⟨hbw ▸ h1, by rw [← hbw, h2, haw]⟩

end ColouredTriple

end Canon

end
