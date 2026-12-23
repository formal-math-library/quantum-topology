/-
The upper growth rate does not rise when a band about a torus is put back.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.TuraevViro.CutExterior
import Canon.Bridge.Proofs.TuraevViro.TubesMonotone
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.SmoothTorus
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOfCollar
import Canon.Manifold3.VirtualFibringCriterion.Proofs.EulerCountClosed
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Toral
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Rate

/-!
# Gluing along a torus

A toral manifold with a collared torus is, after smoothing, the exterior of tubes in a closed
manifold, and the manifold less the band is the exterior of two more tubes in the closed manifold
cut along the torus and filled. The state sums differ at most by a polynomial factor, so the upper
growth rate does not rise when the band is put back. The torus may be compressible.

## Main results

* `TuraevViro.upperGrowthRate_le_of_cutTorus`
* `TuraevViro.cutTorusBound`: the same for topological manifolds bounded by tori.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold Real

namespace TuraevViro

/-- A closed oriented 3-manifold has Euler characteristic zero. -/
private theorem eulerCharacteristic_carrier_eq_zero (X : Canon.ClosedOrientedManifold 3) :
    Canon.eulerCharacteristic X.carrier = 0 := by
  have h : Canon.IsFramedLinkTubes X.orientation
      (fun i => i.elim0 : Fin 0 → Circle × ℂ → X.carrier) :=
    ⟨fun i => i.elim0, fun i => i.elim0, inferInstance⟩
  obtain ⟨hE, -, hb⟩ := h.isTopologicalManifoldWithBoundary_exterior
  have := h.exists_oriented_exterior.1
  rw [← h.eulerCharacteristic_exterior, ← AlgebraicTopology.eulerCharacteristic_eq_other]
  refine (Manifold3.eulerCharacteristic_eq_zero_of_closed
    (TopManifold.IsTopologicalManifold.ofOther hE) ?_).2
  rw [(TopManifold.IsTopologicalManifold.ofOther hE).boundary_eq_other, hb]
  exact eq_empty_iff_forall_notMem.2 fun x ⟨i, _⟩ => i.elim0

/-- The SO(3) state sum of the exterior of tubes is the sum of squared values on their cores. -/
private theorem invariantSO3_exterior_eq {k : ℕ} {X : Canon.ClosedOrientedManifold 3}
    {t : Fin k → Circle × ℂ → X.carrier} (h : Canon.IsFramedLinkTubes X.orientation t) {M : Type}
    [TopologicalSpace M] (e : M ≃ₜ ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ) (T : GluedTetrahedra M)
    {m : ℕ} (hm : 1 ≤ m) {a : ℂˣ}
    (ha : (a : ℂ) = Complex.exp (π * Complex.I / (2 * m + 1 : ℕ)))
    {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W))
    {Φ : Canon.SkeinModule X.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : Canon.IsClosedFunctional θ (2 * m + 1) Φ)
    (C : Canon.FramedLink (𝓡 3) X.carrier) (eC : Fin k ≃ Fin C.numComponents)
    (hC : ∀ j u, C.band (eC j) u = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t j ∘ Canon.Link.tubeCover)
      ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩) :
    T.invariantSO3 (2 * m + 1) a = ((∑ c : Fin k → Fin m,
      ‖Φ (Canon.SkeinModule.threadEach X.orientation a C
        fun i => Polynomial.Chebyshev.S ℂ ((c (eC.symm i) : ℕ) : ℤ))‖ ^ 2 : ℝ) : ℂ) := by
  have hq : ((a ^ 2 : ℂˣ) : ℂ) = Complex.exp (2 * π * Complex.I / (2 * m + 1 : ℕ)) := by
    rw [Units.val_pow_eq_pow_val, ha, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine ((T.turaevViroSO3_eq_other_of_homeomorph e
    h.isTopologicalManifoldWithBoundary_exterior.1 (by omega) a).trans
    (h.so3TuraevViroSum_exterior_eq_sum hm hq ha hθ hΦ C eC hC _)).trans ?_
  rw [h.eulerCharacteristic_exterior, eulerCharacteristic_carrier_eq_zero, neg_zero, zpow_zero,
    one_mul]

/-- The level has rate zero. -/
private theorem upperRate_natCast_le_zero : upperRate (fun r : ℕ => (r : ℂ)) ≤ 0 := by
  have := OddLevels.neBot
  refine le_of_eq (Tendsto.limsup_eq ?_)
  have hlog : Tendsto (fun r : ℕ => 2 * π * (Real.log r / r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
      (𝓝 0) := by
    simpa using (((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).mono_left inf_le_left).const_mul (2 * π)
  refine (EReal.tendsto_coe.2 hlog).congr' (OddLevels.eventually_iff.2 ⟨1, fun r h1 _ => ?_⟩)
  rw [levelRate, ← ofReal_norm, Complex.norm_natCast,
    ENNReal.log_ofReal_of_pos (by exact_mod_cast h1), ← EReal.coe_mul,
    show 2 * π / r * Real.log r = 2 * π * (Real.log r / r) by ring]

/-- **The upper growth rate of a manifold glued along a torus.**  If every triangulation of a toral
manifold less a band about a collared torus grows at most at the rate `A`, so does every
triangulation of the manifold.

Route: `Canon.IsFramedLinkTubes.exists_cutExterior` in the smooth model of the manifold, the band
made smooth by `NormalSurfaces.TorusUniqueness.exists_smooth_collar`. -/
theorem upperGrowthRate_le_of_cutTorus {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ} (B : Manifold3.BoundaryTori M k)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
    {c : (Circle × Circle) × ℝ → M} (hc : IsOpenEmbedding c)
    (hci : ∀ p, c p ∉ TopManifold.boundary 3 M) {A : ℝ}
    (hN : ∀ T : GluedTetrahedra ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
      T.upperGrowthRate ≤ (A : EReal)) :
    ∀ T : GluedTetrahedra M, T.upperGrowthRate ≤ (A : EReal) := by
  classical
  intro T
  obtain ⟨X, t, ht, ⟨g⟩⟩ := B.exists_tubesModel μ
  set E : Set X.carrier := (⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ with hE
  obtain ⟨hEman, -, hEbd⟩ := ht.isTopologicalManifoldWithBoundary_exterior
  -- the band lies off the closed unit tubes
  have hball : ∀ i, IsOpenEmbedding (t i) := fun i => (ht.tube i).isOpenEmbedding
  set W : Set X.carrier := (⋃ i, t i '' {p | ‖p.2‖ ≤ 1})ᶜ with hWdef
  have hW : IsOpen W := by
    refine (isClosed_iUnion_of_finite fun i => (IsCompact.image ?_
      (hball i).continuous).isClosed).isOpen_compl
    rw [show {p : Circle × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ Metric.closedBall (0 : ℂ) 1 by ext q; simp]
    exact isCompact_univ.prod (isCompact_closedBall _ _)
  have hWE : W ⊆ E := compl_subset_compl.2 (iUnion_mono fun i =>
    image_mono fun p (hp : ‖p.2‖ < 1) => (show ‖p.2‖ ≤ 1 from hp.le))
  have hgc : ∀ p, (g (c p) : X.carrier) ∈ W := fun p hp => by
    obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hp
    have hq1 : ‖q.2‖ = 1 :=
      le_antisymm hq (not_lt.1 fun hlt => (g (c p)).2 (mem_iUnion.2 ⟨i, q, hlt, e⟩))
    refine hci p ?_
    rw [TopManifold.boundary_eq_other_of_chartedSpace, ← g.injective.mem_set_image,
      Canon.image_manifoldBoundary g, hEbd]
    exact ⟨i, q, hq1, e⟩
  let d : (Circle × Circle) × ℝ → X.carrier := fun p => g (c p)
  have hdo : IsOpenEmbedding d := by
    refine .of_continuous_injective_isOpenMap
      (continuous_subtype_val.comp (g.continuous.comp hc.continuous))
      (Subtype.val_injective.comp (g.injective.comp hc.injective)) fun V hV => ?_
    obtain ⟨V', hV', he⟩ := isOpen_induced_iff.1 (g.isOpenMap _ (hc.isOpenMap V hV))
    rw [show d '' V = V' ∩ W from Subset.antisymm
      (fun y ⟨p, hp, e⟩ => e ▸ ⟨he.symm.subset (mem_image_of_mem _ (mem_image_of_mem _ hp)), hgc p⟩)
      fun y ⟨hy, hyW⟩ => by
        obtain ⟨_, ⟨p, hp, rfl⟩, e⟩ :=
          he.subset (show (⟨y, hWE hyW⟩ : E) ∈ Subtype.val ⁻¹' V' from hy)
        exact ⟨p, hp, congrArg Subtype.val e⟩]
    exact hV'.inter hW
  -- a smooth band
  obtain ⟨Ψ, e, K, hK, hKd, hΨK, he, hed, heK, he0⟩ :=
    NormalSurfaces.TorusUniqueness.exists_smooth_collar hdo
  have hKW : K ⊆ W := hKd.trans (range_subset_iff.2 hgc)
  have hΨE : ∀ y, y ∈ E ↔ Ψ y ∈ E := fun y => by
    by_cases hy : y ∈ K
    · refine iff_of_true (hWE (hKW hy)) (hWE (hKW (by_contra fun hn => ?_)))
      exact hn ((Ψ.injective (hΨK hn)).symm ▸ hy)
    · rw [hΨK hy, id_eq]
  let ψ : E ≃ₜ E := Ψ.subtype hΨE
  -- the two bands in the exterior
  let cE : (Circle × Circle) × ℝ → E := fun p => ψ (g (c p))
  let eE : (Circle × Circle) × ℝ → E := fun p => ⟨e p, hWE (hKW (heK ⟨p, rfl⟩))⟩
  have hcE : IsOpenEmbedding cE := ψ.isOpenEmbedding.comp (g.isOpenEmbedding.comp hc)
  have heE : IsOpenEmbedding eE := by
    refine .of_continuous_injective_isOpenMap (he.continuous.subtype_mk _)
      (fun p q h => he.injective (congrArg Subtype.val h)) fun V hV => ?_
    refine isOpen_induced_iff.2 ⟨e '' V, he.isOpenMap V hV, ?_⟩
    ext z
    exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, Subtype.ext h⟩,
      fun ⟨p, hp, h⟩ => ⟨p, hp, congrArg Subtype.val h⟩⟩
  have h0 : ∀ s, eE (s, 0) = cE (s, 0) := fun s => Subtype.ext (he0 s)
  let mid : Circle × Circle → E := fun s => cE (s, 0)
  have hmid : IsEmbedding mid :=
    (((hcE.continuous.comp (continuous_id.prodMk continuous_const))).isClosedEmbedding
      fun s s' h => (Prod.ext_iff.1 (hcE.injective h)).1).isEmbedding
  let κ : Circle × Circle ≃ₜ range mid := hmid.toHomeomorph
  have hκ : ∀ s : range mid, mid (κ.symm s) = (s : E) := fun s =>
    (congrArg Subtype.val (κ.apply_symm_apply s) :)
  let ρ : ↥(range mid) × ℝ ≃ₜ (Circle × Circle) × ℝ := κ.symm.prodCongr (Homeomorph.refl ℝ)
  obtain ⟨φ, hφ⟩ := NormalSurfaces.TorusUniqueness.exists_homeomorph_collar
    (isCompact_range hmid.continuous) (hcE.comp ρ.isOpenEmbedding) (heE.comp ρ.isOpenEmbedding)
    hκ fun s => (h0 _).trans (hκ s)
  have hρ : ∀ f : (Circle × Circle) × ℝ → E,
      (f ∘ ρ) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = f '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := fun f => by
    rw [image_comp]
    refine congrArg (f '' ·) (Subset.antisymm ?_ fun p hp => ⟨ρ.symm p, hp, ρ.apply_symm_apply p⟩)
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  rw [hρ, hρ] at hφ
  -- tubes off the smooth band, and the cut exterior
  obtain ⟨t', ht', ht'K, himg⟩ := ht.exists_disjoint_compact hK fun i q hq hqK =>
    hKW hqK (mem_iUnion.2 ⟨i, q, hq, rfl⟩)
  obtain ⟨Y, S, hS, ⟨eY⟩, hle⟩ :=
    ht'.exists_cutExterior he hed fun i q hq => ht'K i q (heK hq)
  have hEU : (⋃ i, t' i '' {p | ‖p.2‖ < 1}) = ⋃ i, t i '' {p | ‖p.2‖ < 1} :=
    iUnion_congr himg
  -- the manifold less its band is homeomorphic to the cut exterior
  let e₁ : ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ≃ₜ ↥(cE '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
    (g.trans ψ).subtype fun x => by
      refine not_congr ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, ?_⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, ?_⟩⟩
      · exact congrArg (fun y => ψ (g y)) h
      · exact (g.trans ψ).injective h
  let e₂ : ↥(cE '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ≃ₜ ↥(eE '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
    φ.symm.subtype fun x => by
      rw [← hφ]
      exact ⟨fun ⟨z, hz, h⟩ => h ▸ (φ.symm_apply_apply z).symm ▸ hz,
        fun h => ⟨_, h, φ.apply_symm_apply x⟩⟩
  let e₃ : ↥(eE '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ≃ₜ
      ↥((⋃ i, t' i '' {q | ‖q.2‖ < 1}) ∪ e '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
    { toFun := fun x => ⟨(x : E), by
        rw [hEU]
        rintro (h | ⟨p, hp, h⟩)
        exacts [(x : E).2 h, x.2 ⟨p, hp, Subtype.ext h⟩]⟩
      invFun := fun y => ⟨⟨y, fun h => y.2 (.inl (hEU.symm.subset h))⟩,
        fun ⟨p, hp, h⟩ => y.2 (.inr ⟨p, hp, congrArg Subtype.val h⟩)⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eN := ((e₁.trans e₂).trans e₃).trans eY
  obtain ⟨hc', cs, hE', -⟩ := hS.exists_oriented_exterior
  obtain ⟨G⟩ := Canon.nonempty_gluedTriangulation ↥(⋃ i, S i '' {p | ‖p.2‖ < 1})ᶜ
  obtain ⟨TN⟩ := GluedTetrahedra.nonempty_of_homeomorph _ (G.homeomorph.trans eN.symm)
  have hT' := hN TN
  rw [TN.upperGrowthRate_eq_upperRate_invariantSO3] at hT'
  rw [T.upperGrowthRate_eq_upperRate_invariantSO3]
  refine le_trans (upperRate_le_of_norm_le_mul (v := fun r : ℕ => (r : ℂ)) ?_
    upperRate_natCast_le_zero) hT'
  refine OddLevels.eventually_iff.2 ⟨3, fun r h3 ho => ?_⟩
  obtain ⟨m, rfl⟩ := ho
  have hm : 1 ≤ m := by omega
  set a : ℂˣ := Units.mk0 (Complex.exp (π * Complex.I / (2 * m + 1 : ℕ))) (Complex.exp_ne_zero _)
  have hprim : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)) := by
    rw [show (a : ℂ) = Complex.exp (π * Complex.I / (2 * m + 1 : ℕ)) from rfl,
      show (π : ℂ) * Complex.I / (2 * m + 1 : ℕ) =
        2 * π * Complex.I / (2 * (2 * m + 1) : ℕ) by push_cast; field_simp]
    exact Complex.isPrimitiveRoot_exp _ (by omega)
  obtain ⟨huniq, -⟩ := Canon.exists_bhmv_tqft_proved (2 * m + 1) h3 a hprim
  choose θ hθ using fun W => (huniq W).exists
  obtain ⟨ΦX, hΦX⟩ := Canon.exists_closedFunctional h3 hprim hθ X
  obtain ⟨ΦY, hΦY⟩ := Canon.exists_closedFunctional h3 hprim hθ Y
  obtain ⟨CX, eX, hCX, -⟩ := ht'.exists_straightCores
  obtain ⟨CY, eCY, hCY, -⟩ := hS.exists_straightCores
  let g' : M ≃ₜ ↥(⋃ i, t' i '' {p | ‖p.2‖ < 1})ᶜ :=
    g.trans (Homeomorph.setCongr (congrArg compl hEU.symm))
  rw [invariantSO3_exterior_eq ht' g' T hm rfl hθ hΦX CX eX hCX,
    invariantSO3_exterior_eq hS eN TN hm rfl hθ hΦY CY eCY hCY, Complex.norm_natCast,
    Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine (hle m hm a hprim θ hθ ΦY hΦY ΦX hΦX CY eCY hCY CX eX hCX).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  push_cast
  linarith

/-- The rate of a manifold cut along a torus bounds the rate of the manifold. -/
theorem cutTorusBound : Assembly.CutTorusBound := by
  intro M _ hM c hc A hN
  have := hM.compactSpace
  have := hM.t2Space
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace hM.manifold
  let : ChartedSpace (EuclideanHalfSpace 3) M := cs
  obtain ⟨k, ⟨φ⟩⟩ := hM.tori
  obtain ⟨μ⟩ := hM.oriented
  refine upperGrowthRate_le_of_cutTorus (k := k)
    { torus := fun i x => (φ.symm (i, x) : M)
      isEmbedding := fun i =>
        IsEmbedding.subtypeVal.comp (φ.symm.isEmbedding.comp (isEmbedding_prodMkRight i))
      disjoint := fun i j hij => disjoint_left.2 fun y ⟨a, ha⟩ ⟨b, hb⟩ =>
        hij (congrArg Prod.fst (φ.symm.injective (Subtype.ext (ha.trans hb.symm))))
      iUnion_range := by
        rw [← TopManifold.boundary_eq_modelBoundary]
        ext y
        simp only [mem_iUnion, mem_range]
        exact ⟨fun ⟨i, x, h⟩ => h ▸ (φ.symm (i, x)).2, fun hy =>
          ⟨(φ ⟨y, hy⟩).1, (φ ⟨y, hy⟩).2,
            congrArg Subtype.val (φ.symm_apply_apply ⟨y, hy⟩)⟩⟩ }
    μ hc (fun p => disjoint_left.1 (Manifold3.TorusBoundary.disjoint_range_boundary hc)
      (mem_range_self p)) hN

end TuraevViro

end
