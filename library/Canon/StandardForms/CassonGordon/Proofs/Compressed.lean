/-
A weakly reducible splitting that is not reducible has a compressed surface of the kind claimed by
the theorem of Casson and Gordon.
-/
import Canon.Bridge.Proofs.CassonGordon.Dichotomy
import Canon.StandardForms.CassonGordon.Proofs.SphereBalls

/-!
# The compressed surface of a minimal weakly reducing pair

A minimal pair of disc systems without inessential rims gives two nonempty families of essential
discs with disjoint boundaries.  Unless the splitting is reducible, each component of the surface
compressed along them is a sphere bounding a ball on one of its two sides or is a closed
incompressible surface, and one is of the second kind.

## Main results

* `StandardForms.CassonGordon.isEssentialDiscIn_disc`
* `StandardForms.CassonGordon.isClosedIncompressibleSurface_component`
* `StandardForms.CassonGordon.isReducible_or_exists_compressed`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.CassonGordon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

omit [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A disc of a system without inessential rims is an essential disc of the side. -/
theorem isEssentialDiscIn_disc (D : DiscSystem h) (hE : CassonGordon.EssentialRims D) {H : Set N}
    (hH : H = {x | 0 ≤ h x}) (hS : frontier H = {x | h x = 0}) (i : Fin D.card) :
    Manifold3.IsEssentialDiscIn H (D.disc i) ∧ D.disc i ∩ frontier H = D.rim i := by
  subst hH
  set f : ℂ → N := fun z => D.chart i (z, 0)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ (D.chart i).source := fun z hz =>
    D.disc_subset_source (mem_closedBall_zero_iff.1 hz)
  have hincl : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ fun z : ℂ => (z, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have he := (D.isMeridianChart i).contMDiffOn
  have he' := (D.isMeridianChart i).contMDiffOn_symm
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z) := fun z hz => by
    have hP : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => ((D.chart i).symm x).1) (f z) :=
      (contDiff_fst.contMDiff.contMDiffAt).comp _
        (he'.contMDiffAt ((D.chart i).open_target.mem_nhds ((D.chart i).map_source (hmem z hz))))
    have hf : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z :=
      (he.contMDiffAt ((D.chart i).open_source.mem_nhds (hmem z hz))).comp z hincl.contMDiffAt
    have hid : (fun x => ((D.chart i).symm x).1) ∘ f =ᶠ[𝓝 z] id := by
      filter_upwards [hincl.continuous.continuousAt.preimage_mem_nhds
        ((D.chart i).open_source.mem_nhds (hmem z hz))] with w hw
      simp [f, (D.chart i).left_inv hw]
    have h1 := mfderiv_comp z (hP.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rw [hid.mfderiv_eq, mfderiv_id] at h1
    exact Function.LeftInverse.injective (g := fun v => mfderiv (𝓡 3) 𝓘(ℝ, ℂ) _ (f z) v)
      fun v => (congrArg (fun L => L v) h1).symm
  have hrim : D.disc i ∩ {x | h x = 0} = D.rim i := by
    refine Subset.antisymm ?_ fun x hx => ⟨D.rim_subset_disc i hx, D.rim_subset_zeros i hx⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hz0⟩
    exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2
      (((D.isMeridianChart i).eq_zero_iff _ (hmem z hz)).1 hz0))
  refine ⟨⟨⟨f, ⟨{z | (z, (0 : ℝ)) ∈ (D.chart i).source},
    (D.chart i).open_source.preimage hincl.continuous, hmem,
    he.comp hincl.contMDiffOn fun z hz => hz⟩, fun z hz w hw hzw =>
      congrArg Prod.fst ((D.chart i).injOn (hmem z hz) (hmem w hw) hzw), hd, rfl, ?_⟩,
    D.disc_subset_nonneg i, ?_⟩, by rw [hS, hrim]⟩
  · rw [hS, hrim]
    rfl
  rw [hS]
  intro hb
  obtain ⟨G, hG, hGS, hGa⟩ := CassonGordon.exists_disc_of_boundsDisk hb
    (a := f) ((D.chart i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun z hz => hmem z (sphere_subset_closedBall hz))
    (fun z hz => mem_image_of_mem _ (sphere_subset_closedBall hz))
    fun z hz => D.rim_subset_zeros i (mem_image_of_mem _ hz)
  obtain ⟨z, hz, hne⟩ := hE i G hG hGS
  exact hne (hGa hz)

/-- A component that is not a sphere of a regular level which injects in the manifold is a closed
incompressible surface. -/
theorem isClosedIncompressibleSurface_component {g : N → ℝ} (o : ManifoldOrientation (𝓡 3) N)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) (hin : InjectsIn g univ) {x : N}
    (hx : g x = 0) (hns : ¬ Nonempty (connectedComponentIn {y | g y = 0} x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Manifold3.IsClosedIncompressibleSurface (connectedComponentIn {y | g y = 0} x) := by
  set Z := {y | g y = 0}
  set K := connectedComponentIn Z x
  have hKZ : K ⊆ Z := connectedComponentIn_subset _ _
  obtain ⟨n, hn⟩ := CassonGordon.exists_isOfType_component o hg hreg hx
  refine ⟨CassonGordon.isSmoothSurface_component hg hreg hx, ⟨n, ?_, hn⟩, ?_⟩
  · by_contra hn0
    obtain rfl : n = 0 := by omega
    obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := id hn
    obtain rfl := Finset.card_eq_zero.1 hP
    exact hns ⟨(e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))).trans
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere)⟩
  rintro D ⟨⟨f, ⟨U, -, hU, hf⟩, hi, -, -, hrim⟩, hno⟩
  have hfc : ContinuousOn f (closedBall 0 1) := hf.continuousOn.mono hU
  let δ : C(Circle, {x // g x = 0}) :=
    ⟨fun u => ⟨f u, hKZ (hrim.subset (mem_image_of_mem f
      (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)))).2⟩,
      (hfc.comp_continuous continuous_subtype_val fun u =>
        mem_closedBall_zero_iff.2 (Circle.norm_coe u).le).subtype_mk _⟩
  obtain ⟨G, hG, hGZ, hGf⟩ := (nullhomotopic_iff_exists_disc (Z := Z) δ).1
    (hin f δ hfc (mapsTo_univ _ _) fun _ => rfl)
  have hGf' : EqOn G f (sphere 0 1) := fun z hz => hGf ⟨z, hz⟩
  obtain ⟨d, hd, hdrim⟩ := CassonGordon.boundsDisk_of_disc hg hreg hG hGZ fun z hz w hw e =>
    hi (sphere_subset_closedBall hz) (sphere_subset_closedBall hw) (by
      rwa [hGf' hz, hGf' hw] at e)
  rw [hGf'.image_eq, hrim] at hdrim
  -- the embedded disc lies in it too
  have hdK : ∀ z, (d z : N) ∈ K := fun z => by
    have hone : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have h1 : (d ⟨1, hone⟩ : N) ∈ D ∩ K := hdrim.subset (mem_image_of_mem d
      (show ‖((⟨1, hone⟩ : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 by simp))
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    rw [show K = connectedComponentIn Z _ from connectedComponentIn_eq h1.2]
    exact (isPreconnected_range (continuous_subtype_val.comp hd.continuous)
      ).subset_connectedComponentIn ⟨_, rfl⟩ (range_subset_iff.2 fun w => (d w).2) ⟨z, rfl⟩
  refine hno ⟨fun z => ⟨d z, hdK z⟩, IsEmbedding.of_comp
    ((hd.continuous.subtype_val).subtype_mk _) (continuous_inclusion hKZ) hd, ?_⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hdrim.subset ⟨z, hz, rfl⟩).1
  · intro hy
    obtain ⟨z, hz, e⟩ := hdrim.superset (show inclusion hKZ y ∈ _ from ⟨hy, y.2⟩)
    exact ⟨z, hz, Subtype.ext (congrArg Subtype.val e :)⟩

/-- **Casson–Gordon, with the surface.**  A weakly reducible splitting is reducible, or some pair
of nonempty disc systems with essential rims has a doubly cut surface each component of which is a
sphere bounding a ball on one of its sides or is closed incompressible, the spheres being exactly
the components lying in one of the original sides, and some component is not a sphere. -/
theorem isReducible_or_exists_compressed (o : Manifold.Orientation (𝓡 3) N) {g : ℕ}
    (hsplit : Manifold3.IsSmoothHeegaardSplitting g {x | 0 ≤ h x} {x | h x ≤ 0})
    (hh : IsFreeSplitting h) (hw : IsWeaklyReducible h) :
    IsReducible h ∨ ∃ (P : SystemPair (fun _ => -1) h) (C : PairCut P),
      0 < P.left.card ∧ 0 < P.right.card ∧
      CassonGordon.EssentialRims P.left ∧ CassonGordon.EssentialRims P.right ∧
      (∀ x, C.g x = 0 →
        (Nonempty (connectedComponentIn {y | C.g y = 0} x ≃ₜ
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
          (BoundsSmoothBallIn {y | 0 ≤ C.g y} (connectedComponentIn {y | C.g y = 0} x) ∨
            BoundsSmoothBallIn {y | C.g y ≤ 0} (connectedComponentIn {y | C.g y = 0} x))) ∨
        (¬ Nonempty (connectedComponentIn {y | C.g y = 0} x ≃ₜ
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
          Manifold3.IsClosedIncompressibleSurface (connectedComponentIn {y | C.g y = 0} x))) ∧
      (∀ x, C.g x = 0 →
        ((connectedComponentIn {y | C.g y = 0} x ⊆ {y | 0 ≤ h y} ∨
            connectedComponentIn {y | C.g y = 0} x ⊆ {y | h y ≤ 0}) ↔
          Nonempty (connectedComponentIn {y | C.g y = 0} x ≃ₜ
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
      ∃ x, C.g x = 0 ∧ ¬ Nonempty (connectedComponentIn {y | C.g y = 0} x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine or_iff_not_imp_left.2 fun hr => ?_
  set f₀ : N → ℝ := fun _ => -1
  have hl : IsLayer f₀ h fun _ => 1 :=
    ⟨contMDiff_const, hh.contMDiff, contMDiff_const, fun x hx => by norm_num [f₀] at hx, hh.regular,
      fun x hx => by norm_num at hx, fun x hx => by norm_num [f₀] at hx, fun _ _ => one_pos⟩
  have hf₀ : ∀ A : Set N, InjectsIn f₀ A := fun A F γ _ _ _ => by
    have h1 : f₀ (γ 1).1 = 0 := (γ 1).2
    norm_num [f₀] at h1
  have hdone : ¬ ReducesIn f₀ h := fun ⟨a, ha, haA, haB⟩ =>
    hr ⟨a, ha, haA.mono fun x hx => hx.2, haB⟩
  -- the minimal pair and its cuts
  obtain ⟨P, hP, hPd, hE₁, hE₂⟩ := CassonGordon.exists_minimal_essential hl
    (SystemPair.nonempty_of_hasPair hl (hasPair_const_iff.2 hw))
  obtain ⟨g₁, hg₁⟩ := P.left.exists_isCut hh.contMDiff hh.regular
  obtain ⟨C, rfl⟩ := P.exists_pairCut hh.contMDiff hh.regular hPd hg₁
  obtain ⟨i₁, -⟩ := P.left.exists_essential_rim hh.contMDiff hh.regular P.left_lt
  obtain ⟨i₂, -⟩ := P.right.exists_essential_rim hh.contMDiff.neg (regular_neg hh.regular)
    (P.right_lt.trans_eq DiscSystem.weight_empty_neg.symm)
  -- the doubly cut surface injects
  obtain ⟨e, he, hen, hec⟩ := P.exists_essential_rimBand hh.contMDiff hh.regular
  rcases C.reducesIn_or_essential hl e he hen hec with hred | ⟨e₁, he₁, he₁n, -⟩
  · exact absurd hred hdone
  obtain ⟨a₁, ha₁, ha₁n⟩ := exists_band_of_free o.toOther C.isCut_left.contMDiff
    C.isCut_left.regular
    (P.left.isFreeGroup_of_isCut hh.contMDiff hh.regular hh.isFreeGroup_nonneg C.isCut_left)
    ⟨e₁.loop, he₁⟩
  obtain ⟨hf, hg⟩ := C.injectsIn_body_cut o hl hP (hf₀ _) a₁ ha₁
    (ha₁n.mono fun x hx => ⟨by norm_num [f₀], hx⟩) e₁ he₁ he₁n
  have habove := C.injectsIn_nonneg hl hf hg (hf₀ _)
  by_cases hbelow : InjectsIn C.g {x | C.g x ≤ 0}
  swap
  · exact absurd (C.reducesIn_of_resolves o hl hP hh.isFreeGroup_nonpos
      (fun f₁ h₁ _ => resolves o f₁ h₁) habove hbelow) hdone
  have hin : InjectsIn C.g univ := injectsIn_of_halves C.isCut_left'.contMDiff C.isCut_left'.regular
    (fun x _ => by simp) (hbelow.mono inter_subset_right) (habove.mono inter_subset_right)
  have hcpos : 0 < h (P.left.chart i₁ (0, 0)) :=
    ((P.left.isMeridianChart i₁).pos_iff _ (P.left.disc_subset_source (by simp))).2 (by simp)
  have hcneg : h (P.right.chart i₂ (0, 0)) < 0 := neg_pos.1
    (((P.right.isMeridianChart i₂).pos_iff _ (P.right.disc_subset_source (by simp))).2 (by simp))
  refine ⟨P, C, (Nat.zero_le _).trans_lt i₁.isLt, (Nat.zero_le _).trans_lt i₂.isLt, hE₁, hE₂,
    fun x hx => ?_, fun x hx => subset_side_iff_sphere C o.toOther hh hr hE₁ hE₂ hin hx, ?_⟩
  · by_cases hsph : Nonempty (connectedComponentIn {y | C.g y = 0} x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    swap
    · exact Or.inr ⟨hsph, isClosedIncompressibleSurface_component o.toOther C.isCut_left'.contMDiff
        C.isCut_left'.regular hin hx hsph⟩
    refine Or.inl ⟨hsph, ?_⟩
    rcases boundsSmoothBallIn_side_or_exists_caps o hsplit hh ⟨_, hcpos⟩ ⟨_, hcneg⟩ C hx hsph with
      hb | ⟨⟨i, b, hi⟩, j, c, hj⟩
    · exact hb
    obtain ⟨φ⟩ := hsph
    obtain ⟨β, hβ, hβA, hβB⟩ := exists_band_of_mixed_sphere hh.contMDiff hh.regular P.left P.right
      C.disjoint_slabs C.isCut_left'.contMDiff C.isCut_left'.regular C.zeros_eq hx φ hi hj
      (hE₁ i) (hE₂ j)
    exact absurd ⟨β, hβ, hβA.mono fun y hy => hy.2, hβB⟩ hr
  · by_contra hall
    push Not at hall
    refine hr (isReducible_of_loops_null hh.contMDiff hh.regular
      hh.isConnected_zeros.isPreconnected P.left P.right (fun _ => rfl) hPd P.left_lt
      (DiscSystem.weight_empty_neg (h := h) ▸ P.right_lt) C.isCut_left'.contMDiff
      C.isCut_left'.regular C.zeros_eq fun γ => ?_)
    -- a loop of a sphere component is null
    set Z := {y | C.g y = 0}
    have : LocallyPathConnectedSpace Circle :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
    have : PreconnectedSpace Circle := inferInstance
    set K := connectedComponentIn Z ((γ 1 : {x // C.g x = 0}) : N)
    have hγK : ∀ u, (γ u : N) ∈ K := fun u =>
      (isPreconnected_range (continuous_subtype_val.comp γ.continuous)).subset_connectedComponentIn
        ⟨1, rfl⟩ (range_subset_iff.2 fun v => (γ v).2) ⟨u, rfl⟩
    let γK : C(Circle, ↥K) :=
      ⟨fun u => ⟨γ u, hγK u⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    obtain ⟨φ⟩ := hall (γ 1) (γ 1).2
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : SimplyConnectedSpace ↥K := φ.toHomotopyEquiv.simplyConnectedSpace
    exact (nullhomotopic_of_simplyConnectedSpace γK).comp_right
      (⟨inclusion (connectedComponentIn_subset _ _), continuous_inclusion _⟩ :
        C(↥K, {x // C.g x = 0}))

end StandardForms.CassonGordon
